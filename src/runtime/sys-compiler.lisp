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
(defvar *sys-inlines* (make-hash-table :test 'eq)) ; name -> (params . body)

(defun sys-reset ()
  (clrhash *sys-consts*)
  (clrhash *sys-inlines*)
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

(defmacro defsysinline (name params &body body)
  "Define a function that each CALL expands in place. BODY must not use RETURN."
  `(progn
     (setf (gethash ',name *sys-inlines*) '(,params ,@body))
     (defsysfun ,name ,params ,@body)))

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

(defun sys-emit-access-data (ctx kind reg var-name)
  "Load REG from a global word, or store it there. Clobbers x16."
  (let ((off (gethash var-name (sys-ctx-var-offsets ctx))))
    (unless off (error "sys-compiler: unknown global variable ~S" var-name))
    (sys-emit-reloc-pair ctx kind reg off)))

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
;; x0 holds the expression result. Incoming x1..x7 already occupy their slots.
(defparameter *leaf-local-regs* #(8 1 2 3 4 5 6 7 12 13 14 15))

;; Caller-saved scratch registers for expression evaluation:
;; x9..x11 for intermediates, x16 and x17 for addressing and calls. x18 is reserved.

(defstruct fn-env
  name
  ctx
  (var-locs (make-hash-table :test 'eq)) ; var -> (:reg r) | (:slot off) | (:buf off)
  (body nil)
  (locals nil)            ; reversed list of all local var names
  (slot-vars nil)         ; deterministic list of spilled local var names
  (local-regs *local-regs*)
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
      (if (< nr (length (fn-env-local-regs env)))
          (progn
            (setf (gethash name (fn-env-var-locs env))
                  (cons :reg (aref (fn-env-local-regs env) nr)))
            (incf (fn-env-n-reg-locals env)))
          (let ((idx (fn-env-n-slot-locals env)))
            (setf (gethash name (fn-env-var-locs env))
                  (cons :slot idx))
            (push name (fn-env-slot-vars env))
            (incf (fn-env-n-slot-locals env)))))))

(defun fn-alloc-locals (env params)
  "Give registers to the locals used most, counting a loop's uses ten times.
   A leaf function's parameters stay where they arrive."
  (let ((uses (make-hash-table :test 'eq)) (names (reverse (fn-env-locals env))))
    (labels ((walk (form weight)
               (cond ((consp form)
                      (let ((weight (if (eq (car form) 'while) (min (* weight 10) 100000) weight)))
                        (loop for tail = form then (cdr tail) while (consp tail)
                              do (walk (car tail) weight))))
                     ((and form (symbolp form)) (incf (gethash form uses 0) weight)))))
      (walk (fn-env-body env) 1))
    (when (eq (fn-env-local-regs env) *leaf-local-regs*)
      (dolist (p params) (fn-alloc-local env p))
      (setf names (remove-if (lambda (v) (member v params)) names)))
    (dolist (v (stable-sort names #'> :key (lambda (v) (gethash v uses 0))))
      (fn-alloc-local env v))))

(defun fn-scan-locals (env forms)
  (dolist (f forms)
    (when (consp f)
      (case (car f)
        ((let let*)
         (dolist (b (second f))
           (let ((v (if (consp b) (car b) b)))
             (pushnew v (fn-env-locals env)))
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
  (let ((off (if (eq (fn-env-local-regs env) *local-regs*) (* 8 (fn-env-n-reg-locals env)) 0)))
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
;;; Constant Folding & Inlining
;;; ============================================================================

(defun sys-simplify-names (form)
  "Replace constants in FORM, inline calls, fold constant arithmetic, and put constant operands last."
  (cond
    ((symbolp form)
     (multiple-value-bind (v found) (gethash form *sys-consts*)
       (cond (found v)
             ((and (constantp form) (integerp (symbol-value form))) (symbol-value form))
             (t form))))
    ((atom form) form)
    (t
     (flet ((all (forms) (mapcar #'sys-simplify-names forms)))
       (case (car form)
         (cstr form)
         (call
          (let ((inline (gethash (second form) *sys-inlines*)))
            (if inline
                (sys-simplify-names (sys-inline-call inline (cddr form)))
                (list* 'call (second form) (all (cddr form))))))
         ((gref gset addr func-addr got-addr got-call got-call-var1 call-noreturn incf decf)
          (list* (car form) (second form) (all (cddr form))))
         (stack-buf (list* 'stack-buf (second form) (third form) (all (cdddr form))))
         (setq (cons 'setq (loop for (v val) on (cdr form) by #'cddr
                                 collect v collect (sys-simplify-names val))))
         ((let let*)
          (list* (car form)
                 (mapcar (lambda (b) (if (consp b) (list (first b) (sys-simplify-names (second b))) b)) (second form))
                 (all (cddr form))))
         (cond (cons 'cond (mapcar #'all (cdr form))))
         (t (sys-fold (car form) (all (cdr form)))))))))

(defun sys-inline-call (inline args)
  (let ((renames nil))
    (labels ((rename (v) (push (cons v (make-symbol (symbol-name v))) renames))
             (bindings (form)
               (when (consp form)
                 (when (member (car form) '(let let*))
                   (dolist (b (second form)) (rename (if (consp b) (car b) b))))
                 (loop for tail = form then (cdr tail) while (consp tail) do (bindings (car tail))))))
      (mapc #'rename (first inline))
      (bindings (rest inline))
      `(let ,(mapcar (lambda (p a) (list (cdr (assoc p renames)) a)) (first inline) args)
         ,@(sublis renames (rest inline))))))

(defun sys-fold (op args)
  (flet ((foldable (v) (and (integerp v) (<= (abs v) #x3FFFFFFFFFFFFFFF))))
    (when (member op '(+ * logand logior logxor))
      (let ((constants (remove-if-not #'integerp args)))
        (when (and (cdr constants) (every #'foldable constants))
          (let ((v (apply (ecase op (+ #'+) (* #'*) (logand #'logand) (logior #'logior) (logxor #'logxor))
                          constants)))
            (when (foldable v) (setf constants (list v)))))
        (when (and constants (or (cdr args) (cdr constants)))
          (setf args (append (remove-if #'integerp args) constants)))
        (when (and (null (cdr args)) (integerp (car args)))
          (return-from sys-fold (car args)))))
    (let ((a (first args)) (b (second args)))
      (cond
        ((and (eq op '-) (= (length args) 2) (foldable a) (foldable b) (foldable (- a b))) (- a b))
        ((and (eq op 'shl) (foldable a) (<= 0 a) (typep b '(integer 0 62)) (foldable (ash a b))) (ash a b))
        ((and (eq op '*) (= (length args) 2) (typep b '(integer 1 #.(ash 1 62))) (= (logcount b) 1))
         (list 'shl a (1- (integer-length b))))
        ((and (eq op 'lsr) (foldable a) (<= 0 a) (typep b '(integer 0 62))) (ash a (- b)))
        ((and (eq op '+) (= (length args) 2) (typep b '(integer -4095 -1))) (list '- a (- b)))
        (t (cons op args))))))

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
    (cond ((atom e2)
           (sys-emit-expr env e1 r1)
           (sys-emit-expr env e2 r2))
          ((and (atom e1) (sys-call-free-value-p e2))
           (sys-emit-expr env e2 r2)
           (sys-emit-expr env e1 r1))
          (t (sys-emit-expr env e1 r1)
             (emit-push1 buf r1)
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

(defun sys-local-reg (env expr)
  (let ((loc (and (symbolp expr) (not (nth-value 1 (gethash expr *sys-consts*)))
                  (gethash expr (fn-env-var-locs env)))))
    (when (eq (car loc) :reg) (cdr loc))))

(defun sys-read-reg (env expr scratch)
  (or (sys-local-reg env expr)
      (progn (sys-emit-expr env expr scratch) scratch)))

(defun sys-binary-regs (env a b)
  (let ((r (sys-local-reg env a)))
    (cond ((atom b) (values (sys-read-reg env a 9) (sys-read-reg env b 10)))
          ((and r (sys-call-free-value-p b)) (values r (sys-read-reg env b 10)))
          (t (sys-emit-pair env a b 9 10) (values 9 10)))))

(defun sys-compare (env a b)
  (let ((buf (sys-ctx-buf (fn-env-ctx env))))
    (if (typep b '(unsigned-byte 12))
        (emit-cmp-imm buf (sys-read-reg env a 9) b)
        (multiple-value-bind (ra rb) (sys-binary-regs env a b)
          (emit-cmp-reg buf ra rb)))))

(defun sys-assign (env name value)
  (let ((r (and (sys-call-free-value-p value) (sys-local-reg env name))))
    (sys-emit-expr env value (or r 9))
    (unless r (emit-store-var env 9 name))))

(defun sys-discard (env form)
  (case (and (consp form) (car form))
    (setq (loop for (name value) on (cdr form) by #'cddr do (sys-assign env name value)))
    ((incf decf)
     (let ((name (second form)))
       (sys-assign env name (list (if (eq (car form) 'incf) '+ '-) name (or (third form) 1)))))
    ((set-u64 set-u32 set-u8) (sys-emit-expr env form nil))
    (t (sys-emit-expr env form 9))))

(defun sys-emit-cond-branch (env test target-label branch-if-true)
  "Emit comparison + conditional branch for TEST."
  (let ((buf (sys-ctx-buf (fn-env-ctx env))))
    (cond
      ((and (consp test) (member (car test) '(= /=)) (eql (third test) 0))
       (sys-emit-cond-branch env (second test) target-label (if (eq (car test) '=) (not branch-if-true) branch-if-true)))
      ((and (consp test) (eq (car test) 'logand) (= (length test) 3)
            (integerp (third test)) (col-asm::encode-logical-imm64 (third test)))
       (let ((r (sys-read-reg env (second test) 9)) (mask (third test)))
         (if (and (plusp mask) (= (logcount mask) 1))
             (funcall (if branch-if-true #'emit-tbnz #'emit-tbz) buf r (1- (integer-length mask)) target-label)
             (progn (emit-tst-imm buf r mask)
                    (emit-b-cond buf (if branch-if-true +cc-ne+ +cc-eq+) target-label)))))
      ((and (consp test) (member (car test) '(and or)))
       (let* ((short-true (eq (car test) 'or))
              (fall (unless (eq short-true branch-if-true) (asm-make-label buf))))
         (loop for (arg . rest) on (cdr test)
               do (sys-emit-cond-branch env arg (if rest (or fall target-label) target-label)
                                        (if rest short-true branch-if-true)))
         (when (and (null (cdr test)) (eq branch-if-true (eq (car test) 'and)))
           (emit-b buf target-label))
         (when fall (asm-bind-label buf fall))))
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
         (sys-compare env (second test) (third test))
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
       (let ((r (sys-read-reg env test 9)))
         (if branch-if-true (emit-cbnz buf r target-label) (emit-cbz buf r target-label)))))))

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
                  (if (cdr tail) (sys-discard env (car tail)) (sys-emit-expr env (car tail) dst)))))

           ((let let*)
            (dolist (b (first args))
              (if (consp b) (sys-assign env (first b) (second b)) (sys-assign env b 0)))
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
            (sys-emit-access-data ctx :load dst (first args)))

           (gset
            (sys-emit-expr env (second args) dst)
            (sys-emit-access-data ctx :store dst (first args)))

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
                  (l-test (asm-make-label buf))
                  (l-end (asm-make-label buf))
                  (forever (and (integerp (first args)) (/= (first args) 0))))
              (push l-end (fn-env-break-stack env))
              (push l-test (fn-env-continue-stack env))
              (unless forever (emit-b buf l-test))
              (asm-bind-label buf l-top)
              (dolist (form (cdr args)) (sys-discard env form))
              (asm-bind-label buf l-test)
              (if forever
                  (emit-b buf l-top)
                  (sys-emit-cond-branch env (first args) l-top t))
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
           ((+ - * logand logior logxor umulh sdiv udiv)
            (let ((a (first args)) (b (second args)))
              (cond ((and (null args) (member op '(+ *)))
                     (emit-mov-imm buf dst (if (eq op '*) 1 0)))
                    ((and (null (cdr args)) (member op '(+ - *)))
                     (if (eq op '-)
                         (emit-neg buf dst (sys-read-reg env a 9))
                         (sys-emit-expr env a dst)))
                    ((and (cddr args) (member op '(+ * logand logior)))
                     (sys-emit-expr env `(,op (,op ,a ,b) ,@(cddr args)) dst))
                    ((and (member op '(+ -)) (typep b '(unsigned-byte 12)))
                     (funcall (if (eq op '+) #'emit-add-imm #'emit-sub-imm)
                              buf dst (sys-read-reg env a 9) b))
                    ((and (member op '(logand logior logxor)) (integerp b)
                          (col-asm::encode-logical-imm64 b))
                     (funcall (ecase op (logand #'emit-and-imm) (logior #'emit-orr-imm) (logxor #'emit-eor-imm))
                              buf dst (sys-read-reg env a 9) b))
                    (t
                     (multiple-value-bind (ra rb) (sys-binary-regs env a b)
                       (funcall (ecase op (+ #'emit-add-reg) (- #'emit-sub-reg) (* #'emit-mul)
                                    (logand #'emit-and-reg) (logior #'emit-orr-reg) (logxor #'emit-eor-reg)
                                    (umulh #'emit-umulh) (sdiv #'emit-sdiv) (udiv #'emit-udiv))
                                buf dst ra rb))))))

           (srem
            (sys-emit-pair env (first args) (second args) 9 10)
            (emit-sdiv buf 11 9 10)
            (emit-msub buf dst 11 10 9))

           (urem
            (sys-emit-pair env (first args) (second args) 9 10)
            (emit-udiv buf 11 9 10)
            (emit-msub buf dst 11 10 9))

           (lognot (emit-mvn buf dst (sys-read-reg env (first args) 9)))
           (clz (emit-clz buf dst (sys-read-reg env (first args) 9)))

           ((shl lsr asr)
            (if (integerp (second args))
                (funcall (ecase op (shl #'emit-lsl-imm) (lsr #'emit-lsr-imm) (asr #'emit-asr-imm))
                         buf dst (sys-read-reg env (first args) 9) (logand (second args) 63))
                (multiple-value-bind (ra rb) (sys-binary-regs env (first args) (second args))
                  (funcall (ecase op (shl #'emit-lsl-reg) (lsr #'emit-lsr-reg) (asr #'emit-asr-reg))
                           buf dst ra rb))))

           ;; Comparisons producing 0/1
           ((= /= < <= > >= u< u<= u> u>=)
            (let ((cc (ecase op
                        (= +cc-eq+) (/= +cc-ne+)
                        (< +cc-lt+) (<= +cc-le+) (> +cc-gt+) (>= +cc-ge+)
                        (u< +cc-lo+) (u<= +cc-ls+) (u> +cc-hi+) (u>= +cc-hs+))))
              (sys-compare env (first args) (second args))
              (emit-cset buf dst cc)))

           ;; Memory reads
           ((u64 u32 s32 u16 u8)
            (let* ((base (first args)) (off (or (second args) 0))
                   (kind (ecase op (u64 :u64) (u32 :u32) (s32 :s32) (u16 :u16) (u8 :u8)))
                   (reg (sys-local-reg env base)))
              (cond ((integerp off) (emit-load-mem-off buf dst (sys-read-reg env base 9) off env 10 kind))
                    ((and reg (eq op 'u64) (consp off) (eq (car off) 'shl) (eql (third off) 3)
                          (sys-call-free-value-p (second off)))
                     (emit-ldr-reg-lsl3 buf dst reg (sys-read-reg env (second off) 10)))
                    ((and reg (sys-call-free-value-p off))
                     (emit-load-mem-off buf dst reg off env 10 kind))
                    (t
                     (sys-emit-pair env base off 9 10)
                     (emit-add-reg buf 16 9 10)
                     (emit-load-mem-off buf dst 16 0 env 10 kind)))))

           ;; Memory writes: (set-u64 base off val)
           ((set-u64 set-u32 set-u8)
            (let* ((base (first args)) (off (second args)) (val (third args))
                   (simple (and (sys-call-free-value-p off) (sys-call-free-value-p val)))
                   (base-reg (and simple (sys-local-reg env base)))
                   (val-reg (and simple (sys-local-reg env val))))
              (flet ((store (rb n)
                       (if (and (> n 255) (zerop (mod n 8)) (<= n 4095))
                           (ecase op
                             (set-u64 (emit-str-imm buf val-reg rb n))
                             (set-u32 (emit-str-w-imm buf val-reg rb n))
                             (set-u8  (emit-strb-imm buf val-reg rb n)))
                           (ecase op
                             (set-u64 (emit-stur buf val-reg rb n))
                             (set-u32 (emit-stur-w buf val-reg rb n))
                             (set-u8  (emit-sturb buf val-reg rb n)))))
                     (near-p (n) (and (integerp n) (or (<= -256 n 255) (and (zerop (mod n 8)) (<= 0 n 4095))))))
                (cond
                  (simple
                   ;; Expressions without calls leave x11 alone.
                   (unless val-reg
                     (sys-emit-expr env val 11)
                     (setf val-reg 11))
                   (cond ((and base-reg (near-p off)) (store base-reg off))
                         ((and (near-p off) (sys-call-free-value-p base))
                          (sys-emit-expr env base 9)
                          (store 9 off))
                         ((sys-call-free-value-p base)
                          (multiple-value-bind (rb ro) (sys-binary-regs env base off)
                            (emit-add-reg buf 16 rb ro)
                            (store 16 0)))
                         (t (emit-push1 buf val-reg)
                            (sys-emit-pair env base off 9 10)
                            (emit-add-reg buf 16 9 10)
                            (emit-pop1 buf 11)
                            (setf val-reg 11)
                            (store 16 0))))
                  (t
                   (sys-emit-pair env base off 9 10)
                   (emit-add-reg buf 9 9 10)
                   (emit-push1 buf 9)
                   (sys-emit-expr env val 11)
                   (emit-pop1 buf 16)
                   (setf val-reg 11)
                   (store 16 0))))
              (when dst (emit-mov-reg buf dst val-reg))))

           ;; Copy 16 bytes.
           (copy16
            (multiple-value-bind (to from) (sys-binary-regs env (first args) (second args))
              (emit-ldp buf 16 17 from 0)
              (emit-stp buf 16 17 to 0)))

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

           ;; A call that a leaf function may make because it never returns
           (call-noreturn
            (sys-emit-args env (cdr args))
            (emit-bl buf (sys-get-fn-label ctx (first args))))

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

(defun sys-contains-call-p (form)
  (and (consp form)
       (or (member (car form) '(call got-call indirect-call got-call-var1))
           (sys-contains-call-p (car form))
           (sys-contains-call-p (cdr form)))))

(defun sys-compile-fun (ctx name params body)
  (let* ((buf (sys-ctx-buf ctx))
         (body (mapcar #'sys-simplify-names body))
         (leaf (not (sys-contains-call-p body)))
         (env (make-fn-env :name name :ctx ctx :body body :locals (reverse params)
                           :local-regs (if leaf *leaf-local-regs* *local-regs*)
                           :ret-label (asm-make-label buf))))
    (fn-scan-locals env body)
    (fn-alloc-locals env params)
    (fn-finalize-frame env)

    (asm-align buf 16)
    (setf (gethash name (sys-ctx-fn-offsets ctx)) (asm-pos buf))
    (asm-bind-label buf (sys-get-fn-label ctx name))

    ;; Prologue
    (emit-stp-pre buf 29 30 31 -16)
    (emit-mov-sp buf 29 31)
    (emit-sub-sp-const buf (fn-env-frame-size env))
    ;; Save used callee-saved regs x19..x28
    (loop for i from 0 below (if leaf 0 (fn-env-n-reg-locals env)) by 2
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
    (loop for i from 0 below (if leaf 0 (fn-env-n-reg-locals env)) by 2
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

(defun sys-link-and-write-macho (output-path entry-fn-name &key (ident "col") far-branches)
  "Compile all registered defsysvar/defsysasm/defsysfun into a signed Mach-O executable."
  (let ((ctx (make-sys-ctx)))
    (setf (asm-buf-far-tbz-p (sys-ctx-buf ctx)) far-branches)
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
    (let* ((text-bytes (asm-finalize (sys-ctx-buf ctx) (not far-branches)))
           (data-vec (sys-ctx-data-bytes ctx))
           (data-bytes (make-array (length data-vec) :element-type '(unsigned-byte 8)))
           (imports (nreverse (copy-list (sys-ctx-got-list ctx))))
           (entry-off (gethash entry-fn-name (sys-ctx-fn-offsets ctx))))
      (unless text-bytes
        (return-from sys-link-and-write-macho
          (sys-link-and-write-macho output-path entry-fn-name :ident ident :far-branches t)))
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
                    ((:data :load :store) (+ data-vm tgt))
                    (:func (let ((foff (gethash tgt (sys-ctx-fn-offsets ctx))))
                             (unless foff
                               (error "sys-compiler: unknown func-addr target ~S" tgt))
                             (+ text-vm foff)))))
                 (tgt-page (logand target-va (lognot #xFFF)))
                 (page-delta (ash (- tgt-page pc-page) -12))
                 (page-off (logand target-va #xFFF)))
            (sys-patch-u32 text-bytes pos (sys-encode-adrp (if (member kind '(:load :store)) 16 reg) page-delta))
            (ecase kind
              (:got  (sys-patch-u32 text-bytes (+ pos 4)
                                    (sys-encode-ldr-imm12-u64 reg reg page-off)))
              (:load (sys-patch-u32 text-bytes (+ pos 4)
                                    (sys-encode-ldr-imm12-u64 reg 16 page-off)))
              (:store (sys-patch-u32 text-bytes (+ pos 4)
                                     (logxor #x00400000 (sys-encode-ldr-imm12-u64 reg 16 page-off))))
              ((:data :func)
               (sys-patch-u32 text-bytes (+ pos 4)
                              (sys-encode-add-imm12 reg reg page-off))))))

        ;; 5. Emit signed Mach-O executable!
        (col-comp:write-macho-executable output-path text-bytes data-bytes imports entry-off
                                         :ident ident)
        (values lay (length text-bytes) (length data-bytes) (length imports))))))
