;;;; Come On Lisp — Pure-Lisp Systems-Lisp to ARM64 Native Compiler
;;;; Compiles zero-allocation low-level Lisp (GC, bignums, OS/POSIX, JIT, core I/O, _main)
;;;; directly to native ARM64 machine code for standalone Mach-O executables.
;;;; 100% portable ANSI Common Lisp (runs identically under SBCL and COL!).

(in-package #:col-rt)

;;; ============================================================================
;;; Program State & Global Registries
;;; ============================================================================

(defvar *sys-consts* (make-hash-table :test 'eq))
(defvar *sys-vars* nil)     ; list of (name . byte-size) in declaration order
(defvar *sys-defs* nil)     ; list of (:fun name params body) or (:asm name fn)

(defun sys-reset ()
  (clrhash *sys-consts*)
  (setq *sys-vars* nil)
  (setq *sys-defs* nil))

(defmacro defsysconst (name value)
  `(progn
     (setf (gethash ',name *sys-consts*) ,value)
     ',name))

(defmacro defsysvar (name &optional (size 8))
  `(progn
     (let ((existing (assoc ',name *sys-vars*)))
       (if existing
           (setf (cdr existing) ,size)
           (setq *sys-vars* (append *sys-vars* (list (cons ',name ,size))))))
     ',name))

(defmacro defsysfun (name params &body body)
  `(progn
     (setq *sys-defs*
           (append (remove-if (lambda (d) (eq (second d) ',name)) *sys-defs*)
                   (list (list :fun ',name ',params ',body))))
     ',name))

(defmacro defsysasm (name (buf-var ctx-var) &body body)
  `(progn
     (setq *sys-defs*
           (append (remove-if (lambda (d) (eq (second d) ',name)) *sys-defs*)
                   (list (list :asm ',name (lambda (,buf-var ,ctx-var) ,@body)))))
     ',name))

;;; ============================================================================
;;; Linker / Codegen Context
;;; ============================================================================

(defstruct sys-ctx
  (buf (make-asm-buf))
  (data-bytes (make-array 4096 :element-type '(unsigned-byte 8)
                               :adjustable t :fill-pointer 0))
  (var-offsets (make-hash-table :test 'eq))     ; name -> offset in __data
  (cstr-offsets (make-hash-table :test 'equal)) ; string -> offset in __data
  (got-map (make-hash-table :test 'equal))      ; "_sym" -> got index
  (got-list nil)                                ; reversed list of "_sym"
  (fn-labels (make-hash-table :test 'eq))       ; fn-name -> asm label
  (fn-offsets (make-hash-table :test 'eq))      ; fn-name -> byte offset in __text
  (relocs nil))                                 ; list of (kind pos reg target)

(defun sys-data-align (ctx align)
  (let ((arr (sys-ctx-data-bytes ctx)))
    (loop while (/= (mod (length arr) align) 0)
          do (vector-push-extend 0 arr))))

(defun sys-alloc-data (ctx size &optional (align 8))
  (sys-data-align ctx align)
  (let* ((arr (sys-ctx-data-bytes ctx))
         (off (length arr)))
    (dotimes (i size)
      (vector-push-extend 0 arr))
    off))

(defun sys-intern-cstr (ctx str)
  (or (gethash str (sys-ctx-cstr-offsets ctx))
      (let* ((arr (sys-ctx-data-bytes ctx))
             (off (length arr)))
        (dotimes (i (length str))
          (vector-push-extend (logand (char-code (char str i)) #xFF) arr))
        (vector-push-extend 0 arr)
        (setf (gethash str (sys-ctx-cstr-offsets ctx)) off)
        off)))

(defun sys-intern-got (ctx sym-name)
  (or (gethash sym-name (sys-ctx-got-map ctx))
      (let ((idx (length (sys-ctx-got-list ctx))))
        (setf (gethash sym-name (sys-ctx-got-map ctx)) idx)
        (push sym-name (sys-ctx-got-list ctx))
        idx)))

(defun sys-get-fn-label (ctx name)
  (or (gethash name (sys-ctx-fn-labels ctx))
      (let ((lbl (asm-make-label (sys-ctx-buf ctx))))
        (setf (gethash name (sys-ctx-fn-labels ctx)) lbl)
        lbl)))

(defun sys-emit-reloc-pair (ctx kind reg target)
  "Emit two placeholder NOPs (8 bytes) for ADRP+ADD or ADRP+LDR relocation."
  (let* ((buf (sys-ctx-buf ctx))
         (pos (asm-pos buf)))
    (push (list kind pos reg target) (sys-ctx-relocs ctx))
    (emit-nop buf)
    (emit-nop buf)))

(defun sys-emit-load-data-addr (ctx reg var-name)
  (let ((off (gethash var-name (sys-ctx-var-offsets ctx))))
    (unless off (error "sys-compiler: unknown global variable ~S" var-name))
    (sys-emit-reloc-pair ctx :data reg off)))

(defun sys-emit-load-cstr-addr (ctx reg str)
  (let ((off (sys-intern-cstr ctx str)))
    (sys-emit-reloc-pair ctx :data reg off)))

(defun sys-emit-load-got (ctx reg sym-name)
  (let ((idx (sys-intern-got ctx sym-name)))
    (sys-emit-reloc-pair ctx :got reg idx)))

(defun sys-emit-load-func-addr (ctx reg fn-name)
  (sys-emit-reloc-pair ctx :func reg fn-name))

;;; ============================================================================
;;; Per-Function Compilation State
;;; ============================================================================

;; Callee-saved registers available for locals (10 fast registers!)
(defparameter *local-regs* #(19 20 21 22 23 24 25 26 27 28))

;; Caller-saved scratch registers for expression evaluation:
;; x9..x15 (7 scratch regs). x16, x17 reserved for addressing/calls. x18 NEVER touched!

(defstruct fn-env
  name
  ctx
  (var-locs (make-hash-table :test 'eq)) ; var -> (:reg r) | (:slot off) | (:buf off)
  (slot-vars nil)         ; deterministic list of spilled local var names
  (n-reg-locals 0)
  (n-slot-locals 0)
  (buf-allocs nil)        ; list of (name offset size)
  (frame-size 0)          ; total bytes below x29 (16-byte aligned)
  (ret-label nil)
  (break-stack nil)
  (continue-stack nil))

(defun sys-align16 (n)
  (logand (+ n 15) (lognot 15)))

(defun fn-alloc-local (env name)
  (unless (gethash name (fn-env-var-locs env))
    (let ((nr (fn-env-n-reg-locals env)))
      (if (< nr (length *local-regs*))
          (progn
            (setf (gethash name (fn-env-var-locs env))
                  (cons :reg (aref *local-regs* nr)))
            (incf (fn-env-n-reg-locals env)))
          (let ((idx (fn-env-n-slot-locals env)))
            (setf (gethash name (fn-env-var-locs env))
                  (cons :slot idx))
            (push name (fn-env-slot-vars env))
            (incf (fn-env-n-slot-locals env)))))))

(defun fn-scan-locals (env forms)
  (dolist (f forms)
    (when (consp f)
      (case (car f)
        ((let let*)
         (dolist (b (second f))
           (let ((v (if (consp b) (car b) b)))
             (fn-alloc-local env v))
           (when (consp b)
             (fn-scan-locals env (cdr b))))
         (fn-scan-locals env (cddr f)))
        (stack-buf
         ;; (stack-buf name size &body body)
         (let ((bname (second f))
               (bsize (sys-eval-const (third f))))
           (push (list bname bsize) (fn-env-buf-allocs env))
           (fn-scan-locals env (cdddr f))))
        (t
         (fn-scan-locals env (cdr f)))))))

(defun sys-eval-const (expr)
  (cond
    ((integerp expr) expr)
    ((symbolp expr)
     (multiple-value-bind (v found) (gethash expr *sys-consts*)
       (if found v
           (if (boundp expr)
               (symbol-value expr)
               (error "sys-compiler: unknown constant ~S" expr)))))
    ((and (consp expr) (eq (car expr) '+))
     (apply #'+ (mapcar #'sys-eval-const (cdr expr))))
    ((and (consp expr) (eq (car expr) '*))
     (apply #'* (mapcar #'sys-eval-const (cdr expr))))
    (t (error "sys-compiler: non-constant size expression ~S" expr))))

(defun fn-finalize-frame (env)
  ;; Layout below x29:
  ;;   [x29 - 8 .. x29 - 8*n_reg_locals]   saved callee-saved regs
  ;;   next: spilled scalar slots (8 bytes each, in deterministic declaration order)
  ;;   next: 16-byte aligned stack-bufs
  (let ((off (* 8 (fn-env-n-reg-locals env))))
    (dolist (k (reverse (fn-env-slot-vars env)))
      (incf off 8)
      (setf (gethash k (fn-env-var-locs env)) (cons :slot off)))
    (setq off (sys-align16 off))
    ;; Allocate stack-bufs
    (dolist (ba (reverse (fn-env-buf-allocs env)))
      (let* ((bname (first ba))
             (bsize (sys-align16 (second ba))))
        (incf off bsize)
        (setf (gethash bname (fn-env-var-locs env)) (cons :buf off))))
    (setf (fn-env-frame-size env) (sys-align16 off))))

;;; ============================================================================
;;; Low-Level Frame Addressing Helpers
;;; ============================================================================

(defun emit-sub-sp-const (buf n)
  (when (> n 0)
    (if (<= n 4095)
        (emit-sub-imm buf 31 31 n)
        (progn
          (emit-mov-imm buf 16 n)
          (emit-mov-sp buf 17 31)
          (emit-sub-reg buf 17 17 16)
          (emit-mov-sp buf 31 17)))))

(defun emit-fp-addr (buf dst off)
  "Compute dst = x29 - off."
  (if (<= off 4095)
      (emit-sub-imm buf dst 29 off)
      (progn
        (emit-mov-imm buf 16 off)
        (emit-sub-reg buf dst 29 16))))

(defun emit-fp-load (buf dst off)
  "Load dst = [x29 - off]."
  (if (<= off 255)
      (emit-ldur buf dst 29 (- off))
      (progn
        (emit-fp-addr buf 16 off)
        (emit-ldr-imm buf dst 16 0))))

(defun emit-fp-store (buf src off)
  "Store [x29 - off] = src."
  (if (<= off 255)
      (emit-stur buf src 29 (- off))
      (progn
        (emit-fp-addr buf 16 off)
        (emit-str-imm buf src 16 0))))

(defun emit-load-var (buf dst loc)
  (ecase (car loc)
    (:reg  (emit-mov-reg buf dst (cdr loc)))
    (:slot (emit-fp-load buf dst (cdr loc)))
    (:buf  (emit-fp-addr buf dst (cdr loc)))))

(defun emit-store-var (env src name)
  (let* ((buf (sys-ctx-buf (fn-env-ctx env)))
         (loc (gethash name (fn-env-var-locs env))))
    (unless loc
      (error "sys-compiler in ~S: unbound variable ~S" (fn-env-name env) name))
    (ecase (car loc)
      (:reg  (emit-mov-reg buf (cdr loc) src))
      (:slot (emit-fp-store buf src (cdr loc)))
      (:buf  (error "sys-compiler: cannot assign to stack-buf ~S" name)))))

(defun emit-load-mem-off (buf dst base off-expr env tmp-reg kind)
  "Compute addr = base + off and load u64/u32/s32/u16/u8 into dst."
  (cond
    ((and (integerp off-expr) (= off-expr 0))
     (ecase kind
       (:u64 (emit-ldr-imm buf dst base 0))
       (:u32 (emit-ldr-w-imm buf dst base 0))
       (:s32 (emit-ldrsw-imm buf dst base 0))
       (:u16 (col-asm::emit-ldrh-imm buf dst base 0))
       (:u8  (emit-ldrb-imm buf dst base 0))))
    ((and (integerp off-expr) (> off-expr 0)
          (or (and (eq kind :u64) (zerop (mod off-expr 8)) (<= off-expr 32760))
              (and (member kind '(:u32 :s32)) (zerop (mod off-expr 4)) (<= off-expr 16380))
              (and (eq kind :u16) (evenp off-expr) (<= off-expr 8190))
              (and (eq kind :u8) (<= off-expr 4095))))
     (ecase kind
       (:u64 (emit-ldr-imm buf dst base off-expr))
       (:u32 (emit-ldr-w-imm buf dst base off-expr))
       (:s32 (emit-ldrsw-imm buf dst base off-expr))
       (:u16 (col-asm::emit-ldrh-imm buf dst base off-expr))
       (:u8  (emit-ldrb-imm buf dst base off-expr))))
    ((and (integerp off-expr) (>= off-expr -256) (<= off-expr 255))
     (ecase kind
       (:u64 (emit-ldur buf dst base off-expr))
       (:u32 (emit-ldur-w buf dst base off-expr))
       (:s32 (emit-ldursw buf dst base off-expr))
       (:u16 (col-asm::emit-ldurh buf dst base off-expr))
       (:u8  (emit-ldurb buf dst base off-expr))))
    (t
     (sys-emit-expr env off-expr tmp-reg)
     (emit-add-reg buf 16 base tmp-reg)
     (ecase kind
       (:u64 (emit-ldr-imm buf dst 16 0))
       (:u32 (emit-ldr-w-imm buf dst 16 0))
       (:s32 (emit-ldrsw-imm buf dst 16 0))
       (:u16 (col-asm::emit-ldrh-imm buf dst 16 0))
       (:u8  (emit-ldrb-imm buf dst 16 0))))))

;;; ============================================================================
;;; Expression & Statement Code Generator
;;; ============================================================================

;; To make arbitrary expression nesting 100% safe with zero register conflicts,
;; we keep a simple invariant:
;;   sys-emit-expr(env, expr, dst) evaluates expr into `dst` (which may be x9..x15 or x0).
;;   When evaluating sub-expressions that might clobber caller-saved regs (especially calls!),
;;   we save left-hand intermediate values on the hardware stack (16-byte aligned SP push/pop!).
;;   Simple leaf expressions (constants, local vars) don't even touch the stack!

(defun emit-push1 (buf reg)
  (emit-sub-imm buf 31 31 16)
  (emit-str-imm buf reg 31 0))

(defun emit-pop1 (buf reg)
  (emit-ldr-imm buf reg 31 0)
  (emit-add-imm buf 31 31 16))

(defun sys-emit-pair (env e1 e2 r1 r2)
  "Evaluate e1 into r1 and e2 into r2 without clobbering r1."
  (let ((buf (sys-ctx-buf (fn-env-ctx env))))
    (sys-emit-expr env e1 r1)
    (if (atom e2)
        (sys-emit-expr env e2 r2)
        (progn (emit-push1 buf r1)
               (sys-emit-expr env e2 r2)
               (emit-pop1 buf r1)))))

(defun sys-call-free-value-p (expr)
  ;; These forms use x9..x17 for temporaries and write only their destination
  ;; among the argument registers. Nested calls need the stack save path.
  (or (atom expr)
      (and (member (car expr) '(+ - * logand logior logxor lognot shl lsr asr
                                u64 u32 s32 u16 u8 gref addr cstr func-addr))
           (every #'sys-call-free-value-p (cdr expr)))))

(defun sys-emit-args (env args)
  "Evaluate up to 8 call arguments into x0..x7 safely."
  (let ((buf (sys-ctx-buf (fn-env-ctx env)))
        (save-count 0))
    ;; Preserve earlier arguments across nested calls.
    (loop for arg in args for i from 0 do
      (when (= i 8)
        (error "sys-compiler: >8 arguments not supported in ~S" args))
      (unless (sys-call-free-value-p arg) (setf save-count i)))
    (loop for arg in args for i from 0 do
      (if (< i save-count)
          (progn (sys-emit-expr env arg 9)
                 (emit-push1 buf 9))
          (sys-emit-expr env arg i)))
    (loop for i from (1- save-count) downto 0 do
      (emit-pop1 buf i))))

(defun sys-emit-cond-branch (env test target-label branch-if-true)
  "Emit comparison + conditional branch for TEST."
  (let ((buf (sys-ctx-buf (fn-env-ctx env))))
    (cond
      ((and (consp test) (eq (car test) 'not))
       (sys-emit-cond-branch env (second test) target-label (not branch-if-true)))
      ((and (consp test)
            (member (car test) '(= /= < <= > >= u< u<= u> u>=)))
       (let* ((op (car test))
              (cc (ecase op
                    (=   (if branch-if-true +cc-eq+ +cc-ne+))
                    (/=  (if branch-if-true +cc-ne+ +cc-eq+))
                    (<   (if branch-if-true +cc-lt+ +cc-ge+))
                    (<=  (if branch-if-true +cc-le+ +cc-gt+))
                    (>   (if branch-if-true +cc-gt+ +cc-le+))
                    (>=  (if branch-if-true +cc-ge+ +cc-lt+))
                    (u<  (if branch-if-true +cc-lo+ +cc-hs+))
                    (u<= (if branch-if-true +cc-ls+ +cc-hi+))
                    (u>  (if branch-if-true +cc-hi+ +cc-ls+))
                    (u>= (if branch-if-true +cc-hs+ +cc-lo+)))))
         (sys-emit-pair env (second test) (third test) 9 10)
         (emit-cmp-reg buf 9 10)
         (emit-b-cond buf cc target-label)))
      ((and (consp test) (member (car test) '(f64< f64<= f64=)))
       (let* ((op (car test))
              (cc (ecase op
                    (f64<  (if branch-if-true +cc-mi+ +cc-pl+))
                    (f64<= (if branch-if-true +cc-ls+ +cc-hi+))
                    (f64=  (if branch-if-true +cc-eq+ +cc-ne+)))))
         (sys-emit-pair env (second test) (third test) 9 10)
         (emit-fmov-x-to-d buf 0 9)
         (emit-fmov-x-to-d buf 1 10)
         (emit-fcmp-d buf 0 1)
         (emit-b-cond buf cc target-label)))
      (t
       (sys-emit-expr env test 9)
       (if branch-if-true
           (emit-cbnz buf 9 target-label)
           (emit-cbz buf 9 target-label))))))

(defun sys-emit-expr (env expr dst)
  (let* ((ctx (fn-env-ctx env))
         (buf (sys-ctx-buf ctx)))
    (cond
      ((null expr)
       (emit-mov-imm buf dst 0))
      ((eq expr t)
       (emit-mov-imm buf dst 1))
      ((symbolp expr)
       (multiple-value-bind (cval cfound) (gethash expr *sys-consts*)
         (if cfound
             (emit-mov-imm buf dst cval)
             (let ((loc (gethash expr (fn-env-var-locs env))))
               (cond (loc (emit-load-var buf dst loc))
                     ((boundp expr)
                      (let ((v (symbol-value expr)))
                        (if (integerp v)
                            (emit-mov-imm buf dst v)
                            (error "sys-compiler: non-integer symbol ~S = ~S" expr v))))
                     (t (error "sys-compiler in ~S: unknown symbol ~S" (fn-env-name env) expr)))))))
      ((not (consp expr))
       (if (integerp expr)
           (emit-mov-imm buf dst expr)
           (error "sys-compiler: unsupported expr ~S" expr)))
      (t
       (let ((op (car expr))
             (args (cdr expr)))
         (case op
           (progn
            (if (null args)
                (emit-mov-imm buf dst 0)
                (loop for tail on args do
                  (sys-emit-expr env (car tail) (if (cdr tail) 9 dst)))))

           ((let let*)
            (dolist (b (first args))
              (if (consp b)
                  (progn
                    (sys-emit-expr env (second b) 9)
                    (emit-store-var env 9 (first b)))
                  (progn
                    (emit-mov-imm buf 9 0)
                    (emit-store-var env 9 b))))
            (sys-emit-expr env (cons 'progn (cdr args)) dst))

           (stack-buf
            ;; (stack-buf name size &body body)
            (sys-emit-expr env (cons 'progn (cddr args)) dst))

           (setq
            (loop for (v val) on args by #'cddr do
                  (sys-emit-expr env val dst)
                  (emit-store-var env dst v)))

           (incf
            (let ((v (first args))
                  (d (or (second args) 1)))
              (sys-emit-expr env `(setq ,v (+ ,v ,d)) dst)))

           (decf
            (let ((v (first args))
                  (d (or (second args) 1)))
              (sys-emit-expr env `(setq ,v (- ,v ,d)) dst)))

           (addr
            (sys-emit-load-data-addr ctx dst (first args)))

           (gref
            (sys-emit-load-data-addr ctx 16 (first args))
            (emit-ldr-imm buf dst 16 0))

           (gset
            (sys-emit-expr env (second args) dst)
            (sys-emit-load-data-addr ctx 16 (first args))
            (emit-str-imm buf dst 16 0))

           (cstr
            (sys-emit-load-cstr-addr ctx dst (first args)))

           (func-addr
            (sys-emit-load-func-addr ctx dst (first args)))

           (got-addr
            (sys-emit-load-got ctx dst (first args)))

           (if
            (let ((l-else (asm-make-label buf))
                  (l-end  (asm-make-label buf)))
              (sys-emit-cond-branch env (first args) l-else nil)
              (sys-emit-expr env (second args) dst)
              (emit-b buf l-end)
              (asm-bind-label buf l-else)
              (if (cddr args)
                  (sys-emit-expr env (third args) dst)
                  (emit-mov-imm buf dst 0))
              (asm-bind-label buf l-end)))

           (when
            (let ((l-end (asm-make-label buf)))
              (sys-emit-cond-branch env (first args) l-end nil)
              (sys-emit-expr env (cons 'progn (cdr args)) dst)
              (asm-bind-label buf l-end)))

           (unless
            (let ((l-end (asm-make-label buf)))
              (sys-emit-cond-branch env (first args) l-end t)
              (sys-emit-expr env (cons 'progn (cdr args)) dst)
              (asm-bind-label buf l-end)))

           (cond
            (let ((l-end (asm-make-label buf)))
              (dolist (clause args)
                (if (eq (first clause) t)
                    (progn
                      (sys-emit-expr env (cons 'progn (cdr clause)) dst)
                      (emit-b buf l-end))
                    (let ((l-next (asm-make-label buf)))
                      (sys-emit-cond-branch env (first clause) l-next nil)
                      (sys-emit-expr env (cons 'progn (cdr clause)) dst)
                      (emit-b buf l-end)
                      (asm-bind-label buf l-next))))
              (emit-mov-imm buf dst 0)
              (asm-bind-label buf l-end)))

           (while
            (let ((l-top (asm-make-label buf))
                  (l-end (asm-make-label buf)))
              (push l-end (fn-env-break-stack env))
              (push l-top (fn-env-continue-stack env))
              (asm-bind-label buf l-top)
              (sys-emit-cond-branch env (first args) l-end nil)
              (sys-emit-expr env (cons 'progn (cdr args)) 9)
              (emit-b buf l-top)
              (asm-bind-label buf l-end)
              (pop (fn-env-break-stack env))
              (pop (fn-env-continue-stack env))
              (emit-mov-imm buf dst 0)))

           (break
            (emit-b buf (car (fn-env-break-stack env))))

           (continue
            (emit-b buf (car (fn-env-continue-stack env))))

           (return
            (if args
                (sys-emit-expr env (first args) 0)
                (emit-mov-imm buf 0 0))
            (emit-b buf (fn-env-ret-label env)))

           (and
            (let ((l-false (asm-make-label buf))
                  (l-end   (asm-make-label buf)))
              (dolist (a args)
                (sys-emit-cond-branch env a l-false nil))
              (emit-mov-imm buf dst 1)
              (emit-b buf l-end)
              (asm-bind-label buf l-false)
              (emit-mov-imm buf dst 0)
              (asm-bind-label buf l-end)))

           (or
            (let ((l-true (asm-make-label buf))
                  (l-end  (asm-make-label buf)))
              (dolist (a args)
                (sys-emit-cond-branch env a l-true t))
              (emit-mov-imm buf dst 0)
              (emit-b buf l-end)
              (asm-bind-label buf l-true)
              (emit-mov-imm buf dst 1)
              (asm-bind-label buf l-end)))

           (not
            (sys-emit-expr env (first args) dst)
            (emit-cmp-imm buf dst 0)
            (emit-cset buf dst +cc-eq+))

           ;; Arithmetic & bitwise (n-ary +, logior, logand supported for convenience)
           (+
            (cond
              ((null args) (emit-mov-imm buf dst 0))
              ((= (length args) 1) (sys-emit-expr env (first args) dst))
              ((> (length args) 2)
               (sys-emit-expr env `(+ (+ ,(first args) ,(second args)) ,@(cddr args)) dst))
              (t
               (sys-emit-pair env (first args) (second args) 9 10)
               (emit-add-reg buf dst 9 10))))

           (-
            (if (= (length args) 1)
                (progn
                  (sys-emit-expr env (first args) 9)
                  (emit-neg buf dst 9))
                (progn
                  (sys-emit-pair env (first args) (second args) 9 10)
                  (emit-sub-reg buf dst 9 10))))

           (*
            (cond
              ((null args) (emit-mov-imm buf dst 1))
              ((= (length args) 1) (sys-emit-expr env (first args) dst))
              ((> (length args) 2)
               (sys-emit-expr env `(* (* ,(first args) ,(second args)) ,@(cddr args)) dst))
              (t
               (sys-emit-pair env (first args) (second args) 9 10)
               (emit-mul buf dst 9 10))))

           (umulh
            (sys-emit-pair env (first args) (second args) 9 10)
            (emit-umulh buf dst 9 10))

           (sdiv
            (sys-emit-pair env (first args) (second args) 9 10)
            (emit-sdiv buf dst 9 10))

           (udiv
            (sys-emit-pair env (first args) (second args) 9 10)
            (emit-udiv buf dst 9 10))

           (srem
            (sys-emit-pair env (first args) (second args) 9 10)
            (emit-sdiv buf 11 9 10)
            (emit-msub buf dst 11 10 9))

           (urem
            (sys-emit-pair env (first args) (second args) 9 10)
            (emit-udiv buf 11 9 10)
            (emit-msub buf dst 11 10 9))

           (logand
            (if (> (length args) 2)
                (sys-emit-expr env `(logand (logand ,(first args) ,(second args)) ,@(cddr args)) dst)
                (progn
                  (sys-emit-pair env (first args) (second args) 9 10)
                  (emit-and-reg buf dst 9 10))))

           (logior
            (if (> (length args) 2)
                (sys-emit-expr env `(logior (logior ,(first args) ,(second args)) ,@(cddr args)) dst)
                (progn
                  (sys-emit-pair env (first args) (second args) 9 10)
                  (emit-orr-reg buf dst 9 10))))

           (logxor
            (sys-emit-pair env (first args) (second args) 9 10)
            (emit-eor-reg buf dst 9 10))

           (lognot
            (sys-emit-expr env (first args) 9)
            (emit-mvn buf dst 9))

           (shl
            (if (integerp (second args))
                (progn
                  (sys-emit-expr env (first args) 9)
                  (emit-lsl-imm buf dst 9 (logand (second args) 63)))
                (progn
                  (sys-emit-pair env (first args) (second args) 9 10)
                  (emit-lsl-reg buf dst 9 10))))

           (lsr
            (if (integerp (second args))
                (progn
                  (sys-emit-expr env (first args) 9)
                  (emit-lsr-imm buf dst 9 (logand (second args) 63)))
                (progn
                  (sys-emit-pair env (first args) (second args) 9 10)
                  (emit-lsr-reg buf dst 9 10))))

           (asr
            (if (integerp (second args))
                (progn
                  (sys-emit-expr env (first args) 9)
                  (emit-asr-imm buf dst 9 (logand (second args) 63)))
                (progn
                  (sys-emit-pair env (first args) (second args) 9 10)
                  (emit-asr-reg buf dst 9 10))))

           (clz
            (sys-emit-expr env (first args) 9)
            (emit-clz buf dst 9))

           ;; Comparisons producing 0/1
           ((= /= < <= > >= u< u<= u> u>=)
            (let ((cc (ecase op
                        (= +cc-eq+) (/= +cc-ne+)
                        (< +cc-lt+) (<= +cc-le+) (> +cc-gt+) (>= +cc-ge+)
                        (u< +cc-lo+) (u<= +cc-ls+) (u> +cc-hi+) (u>= +cc-hs+))))
              (sys-emit-pair env (first args) (second args) 9 10)
              (emit-cmp-reg buf 9 10)
              (emit-cset buf dst cc)))

           ;; Memory reads
           ((u64 u32 s32 u16 u8)
            (let ((kind (ecase op (u64 :u64) (u32 :u32) (s32 :s32) (u16 :u16) (u8 :u8)))
                  (off (or (second args) 0)))
              (sys-emit-expr env (first args) 9)
              (if (integerp off)
                  (emit-load-mem-off buf dst 9 off env 10 kind)
                  (progn
                    (emit-push1 buf 9)
                    (sys-emit-expr env off 10)
                    (emit-pop1 buf 9)
                    (emit-add-reg buf 16 9 10)
                    (emit-load-mem-off buf dst 16 0 env 10 kind)))))

           ;; Memory writes: (set-u64 base off val)
           ((set-u64 set-u32 set-u8)
            (let* ((base-e (first args))
                   (off-e (second args))
                   (val-e (third args))
                   (loc (and (integerp off-e) (sys-call-free-value-p val-e)
                             (gethash base-e (fn-env-var-locs env))))
                   (base-reg (and (eq (car loc) :reg) (cdr loc))))
              (unless base-reg
                (sys-emit-expr env base-e 9)
                (emit-push1 buf 9))
              (if (integerp off-e)
                  (progn
                    (sys-emit-expr env val-e dst)
                    (if base-reg
                        (emit-mov-reg buf 17 base-reg)
                        (emit-pop1 buf 17))
                    (cond
                      ((= off-e 0)
                       (ecase op
                         (set-u64 (emit-str-imm buf dst 17 0))
                         (set-u32 (emit-str-w-imm buf dst 17 0))
                         (set-u8  (emit-strb-imm buf dst 17 0))))
                      ((and (>= off-e -256) (<= off-e 255))
                       (ecase op
                         (set-u64 (emit-stur buf dst 17 off-e))
                         (set-u32 (emit-stur-w buf dst 17 off-e))
                         (set-u8  (emit-sturb buf dst 17 off-e))))
                      (t
                       (emit-mov-imm buf 16 off-e)
                       (emit-add-reg buf 16 17 16)
                       (ecase op
                         (set-u64 (emit-str-imm buf dst 16 0))
                         (set-u32 (emit-str-w-imm buf dst 16 0))
                         (set-u8  (emit-strb-imm buf dst 16 0))))))
                  (progn
                    (sys-emit-expr env off-e 10)
                    (emit-push1 buf 10)
                    (sys-emit-expr env val-e dst)
                    (emit-pop1 buf 16)
                    (emit-pop1 buf 17)
                    (emit-add-reg buf 16 17 16)
                    (ecase op
                      (set-u64 (emit-str-imm buf dst 16 0))
                      (set-u32 (emit-str-w-imm buf dst 16 0))
                      (set-u8  (emit-strb-imm buf dst 16 0)))))))

           ;; Floating-point (IEEE-754 f64 bits in GP registers)
           (u64->f64bits
            (sys-emit-expr env (first args) 9)
            (emit-ucvtf-d buf 0 9)
            (emit-fmov-d-to-x buf dst 0))

           (s64->f64bits
            (sys-emit-expr env (first args) 9)
            (emit-scvtf-d buf 0 9)
            (emit-fmov-d-to-x buf dst 0))

           (f64bits->s64
            (sys-emit-expr env (first args) 9)
            (emit-fmov-x-to-d buf 0 9)
            (emit-fcvtzs-d buf dst 0))

           (f64bits->u64
            (sys-emit-expr env (first args) 9)
            (emit-fmov-x-to-d buf 0 9)
            (emit-fcvtzu-d buf dst 0))

           (f32bits->f64bits
            (sys-emit-expr env (first args) 9)
            (emit-fmov-w-to-s buf 0 9)
            (emit-fcvt-s-to-d buf 0 0)
            (emit-fmov-d-to-x buf dst 0))

           ((f64-add f64-sub f64-mul f64-div)
            (sys-emit-pair env (first args) (second args) 9 10)
            (emit-fmov-x-to-d buf 0 9)
            (emit-fmov-x-to-d buf 1 10)
            (ecase op
              (f64-add (emit-fadd-d buf 0 0 1))
              (f64-sub (emit-fsub-d buf 0 0 1))
              (f64-mul (emit-fmul-d buf 0 0 1))
              (f64-div (emit-fdiv-d buf 0 0 1)))
            (emit-fmov-d-to-x buf dst 0))

           ((f64-neg f64-abs f64-trunc)
            (sys-emit-expr env (first args) 9)
            (emit-fmov-x-to-d buf 0 9)
            (ecase op
              (f64-neg   (emit-fneg-d buf 0 0))
              (f64-abs   (emit-fabs-d buf 0 0))
              (f64-trunc (emit-frintz-d buf 0 0)))
            (emit-fmov-d-to-x buf dst 0))

           ;; Internal function call
           (call
            (let ((fn-name (first args))
                  (call-args (cdr args)))
              (sys-emit-args env call-args)
              (emit-bl buf (sys-get-fn-label ctx fn-name))
              (emit-mov-reg buf dst 0)))

           ;; Dynamic library (libSystem) call via GOT
           (got-call
            (let ((sym-name (first args))
                  (call-args (cdr args)))
              (sys-emit-args env call-args)
              (sys-emit-load-got ctx 16 sym-name)
              (emit-blr buf 16)
              (emit-mov-reg buf dst 0)))

           ;; Darwin ARM64 variadic call with 2 fixed args + 1 stack vararg (e.g. _open)
           (got-call-var1
            (let ((sym-name (first args))
                  (a0 (second args))
                  (a1 (third args))
                  (v0 (fourth args)))
              (sys-emit-args env (list a0 a1 v0))
              (emit-sub-imm buf 31 31 16)
              (emit-str-imm buf 2 31 0)
              (sys-emit-load-got ctx 16 sym-name)
              (emit-blr buf 16)
              (emit-add-imm buf 31 31 16)
              (emit-mov-reg buf dst 0)))

           ;; Indirect call through function pointer
           (indirect-call
            (sys-emit-expr env (first args) 9)
            (emit-push1 buf 9)
            (sys-emit-args env (cdr args))
            (emit-pop1 buf 16)
            (emit-blr buf 16)
            (emit-mov-reg buf dst 0))

           (t
            (error "sys-compiler in ~S: unknown form ~S" (fn-env-name env) expr))))))))

;;; ============================================================================
;;; Function Compiler & Whole-Program Linker
;;; ============================================================================

(defun sys-compile-fun (ctx name params body)
  (let* ((buf (sys-ctx-buf ctx))
         (env (make-fn-env :name name :ctx ctx
                           :ret-label (asm-make-label buf))))
    ;; Bind parameters as first locals
    (dolist (p params)
      (fn-alloc-local env p))
    (fn-scan-locals env body)
    (fn-finalize-frame env)

    (asm-align buf 16)
    (setf (gethash name (sys-ctx-fn-offsets ctx)) (asm-pos buf))
    (asm-bind-label buf (sys-get-fn-label ctx name))

    ;; Prologue
    (emit-stp-pre buf 29 30 31 -16)
    (emit-mov-sp buf 29 31)
    (emit-sub-sp-const buf (fn-env-frame-size env))
    ;; Save used callee-saved regs x19..x28
    (loop for i from 0 below (fn-env-n-reg-locals env) by 2
          for reg = (aref *local-regs* i)
          if (< (1+ i) (fn-env-n-reg-locals env))
            do (emit-stp buf (aref *local-regs* (1+ i)) reg 29 (- (* 8 (+ i 2))))
          else do (emit-stur buf reg 29 (- (* 8 (1+ i)))))
    ;; Copy incoming args x0..x7 into their local slots/regs
    (loop for p in params
          for idx from 0 do
          (emit-store-var env idx p))

    ;; Body
    (sys-emit-expr env (cons 'progn body) 0)

    ;; Epilogue
    (asm-bind-label buf (fn-env-ret-label env))
    (loop for i from 0 below (fn-env-n-reg-locals env) by 2
          for reg = (aref *local-regs* i)
          if (< (1+ i) (fn-env-n-reg-locals env))
            do (emit-ldp buf (aref *local-regs* (1+ i)) reg 29 (- (* 8 (+ i 2))))
          else do (emit-ldur buf reg 29 (- (* 8 (1+ i)))))
    (emit-mov-sp buf 31 29)
    (emit-ldp-post buf 29 30 31 16)
    (emit-ret buf)))

(defun sys-patch-u32 (bytes pos word)
  (setf (aref bytes (+ pos 0)) (logand word #xFF))
  (setf (aref bytes (+ pos 1)) (logand (ash word -8) #xFF))
  (setf (aref bytes (+ pos 2)) (logand (ash word -16) #xFF))
  (setf (aref bytes (+ pos 3)) (logand (ash word -24) #xFF)))

(defun sys-encode-adrp (rd page-delta)
  (let ((immlo (logand page-delta 3))
        (immhi (logand (ash page-delta -2) #x7FFFF)))
    (logior #x90000000 (ash immlo 29) (ash immhi 5) (logand rd 31))))

(defun sys-encode-add-imm12 (rd rn imm12)
  (logior #x91000000 (ash (logand imm12 #xFFF) 10) (ash (logand rn 31) 5) (logand rd 31)))

(defun sys-encode-ldr-imm12-u64 (rt rn byte-off)
  (let ((imm12 (ash byte-off -3)))
    (logior #xF9400000 (ash (logand imm12 #xFFF) 10) (ash (logand rn 31) 5) (logand rt 31))))

(defun sys-link-and-write-macho (output-path entry-fn-name &key (ident "col"))
  "Compile all registered defsysvar/defsysasm/defsysfun into a signed Mach-O executable."
  (let ((ctx (make-sys-ctx)))
    ;; 1. Allocate all global __DATA variables (16-byte aligned)
    (dolist (v *sys-vars*)
      (let* ((name (car v))
             (size (cdr v))
             (align (if (>= size 16) 16 8))
             (off (sys-alloc-data ctx size align)))
        (setf (gethash name (sys-ctx-var-offsets ctx)) off)))

    ;; 2. Emit all functions & raw assembly stubs into __TEXT
    (dolist (def *sys-defs*)
      (ecase (first def)
        (:asm
         (let ((name (second def))
               (fn   (third def))
               (buf  (sys-ctx-buf ctx)))
           (asm-align buf 16)
           (setf (gethash name (sys-ctx-fn-offsets ctx)) (asm-pos buf))
           (asm-bind-label buf (sys-get-fn-label ctx name))
           (funcall fn buf ctx)))
        (:fun
         (sys-compile-fun ctx (second def) (third def) (fourth def)))))

    ;; 3. Finalize internal ARM64 branches
    (let* ((text-bytes (asm-finalize (sys-ctx-buf ctx)))
           (data-vec (sys-ctx-data-bytes ctx))
           (data-bytes (make-array (length data-vec) :element-type '(unsigned-byte 8)))
           (imports (nreverse (copy-list (sys-ctx-got-list ctx))))
           (entry-off (gethash entry-fn-name (sys-ctx-fn-offsets ctx))))
      (unless entry-off
        (error "sys-compiler: entry function ~S not defined" entry-fn-name))
      (dotimes (i (length data-vec))
        (setf (aref data-bytes i) (aref data-vec i)))

      ;; 4. Compute exact Mach-O segment addresses & patch all ADRP relocations
      (let* ((lay (col-comp:macho-layout text-bytes data-bytes imports))
             (text-vm (getf lay :text-vm))
             (got-vm  (getf lay :got-vm))
             (data-vm (getf lay :data-vm)))
        (dolist (rel (sys-ctx-relocs ctx))
          (let* ((kind (first rel))
                 (pos  (second rel))
                 (reg  (third rel))
                 (tgt  (fourth rel))
                 (pc-page (logand (+ text-vm pos) (lognot #xFFF)))
                 (target-va
                  (ecase kind
                    (:got  (+ got-vm (* 8 tgt)))
                    (:data (+ data-vm tgt))
                    (:func (let ((foff (gethash tgt (sys-ctx-fn-offsets ctx))))
                             (unless foff
                               (error "sys-compiler: unknown func-addr target ~S" tgt))
                             (+ text-vm foff)))))
                 (tgt-page (logand target-va (lognot #xFFF)))
                 (page-delta (ash (- tgt-page pc-page) -12))
                 (page-off (logand target-va #xFFF)))
            (sys-patch-u32 text-bytes pos (sys-encode-adrp reg page-delta))
            (ecase kind
              (:got  (sys-patch-u32 text-bytes (+ pos 4)
                                    (sys-encode-ldr-imm12-u64 reg reg page-off)))
              ((:data :func)
               (sys-patch-u32 text-bytes (+ pos 4)
                              (sys-encode-add-imm12 reg reg page-off))))))

        ;; 5. Emit signed Mach-O executable!
        (col-comp:write-macho-executable output-path text-bytes data-bytes imports entry-off
                                         :ident ident)
        (values lay (length text-bytes) (length data-bytes) (length imports))))))
