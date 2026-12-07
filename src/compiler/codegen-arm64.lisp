;;;; Come On Lisp — Native ARM64 Code Generator
;;;; Emits optimized, 100% GC-exact ARM64 machine code from register-allocated SSA IR.

(in-package #:col-comp)

;;; ============================================================================
;;; Compiled Function Output Artifact
;;; ============================================================================

(defstruct compiled-unit
  name
  debug-info
  bytes        ; (simple-array (unsigned-byte 8) (*))
  consts       ; simple-vector of host literal objects (and nested compiled-unit for closures!)
  env-count)

;;; ============================================================================
;;; Codegen Context & Frame Offset Helpers
;;; ============================================================================

(defstruct cg-ctx
  fn
  buf
  leaf-p
  frame-size
  n-tagged-words
  callee-tagged-offs    ; alist (reg . fp-off)
  callee-unboxed-offs   ; alist (reg . fp-off)
  callee-fp-offs        ; alist (reg . fp-off)
  tagged-spill-base     ; fp-off of spill-tagged 0 (grows downward!)
  unboxed-spill-base    ; fp-off of spill-unboxed 0 (grows downward!)
  arg-save-base         ; fp-off of varargs saved x0..x5 (in tagged area!)
  nargs-save-off        ; fp-off of saved x6 (in unboxed area!)
  cold-stubs            ; list of thunks emitting out-of-line slow paths at end of fn
  sub-unit-map          ; hash-table: sub ir-func -> const-pool index of its compiled-unit
  epilogue-label
  next-bb
  mv-phis
  mv-edge-mat)

(defun ir-func-uses-consts-p (fn)
  "Does FN actually reference the constant pool via x24?"
  (declare (optimize (speed 3) (safety 0)))
  (loop for bb across (ir-func-blocks fn) do
    (loop for insn across (ir-block-insns bb) do
      (unless (ir-insn-dead-p insn)
        (case (ir-insn-op insn)
          ((:const-pool :struct-layout :tail-call-sym :tail-call-self :tail-call-local)
           (return-from ir-func-uses-consts-p t))))))
  nil)

(defun compute-frame-layout (fn &optional shared-buf)
  "Compute exact GC-aware stack frame layout for FN."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((buf (or shared-buf (make-asm-buf)))
         (ct (sort (copy-list (ir-func-used-callee-tagged fn)) #'<))
         (cu (sort (copy-list (ir-func-used-callee-unboxed fn)) #'<))
         (cf (sort (copy-list (ir-func-used-callee-fp fn)) #'<))
         (n-tsp (ir-func-n-tagged-spills fn))
         (n-usp (ir-func-n-unboxed-spills fn))
         (varargs (ir-func-needs-arg-save-p fn))
         (uses-consts (if (ir-func-is-local-p fn)
                          (ir-func-uses-consts-p fn)
                          (> (length (ir-func-consts fn)) 0)))
         (needs-frame (or (ir-func-has-calls-p fn)
                          (ir-func-has-allocs-p fn)
                          (ir-func-has-cold-stubs-p fn)
                          (> n-tsp 0) (> n-usp 0)
                          (> (ir-func-min-args fn) 6)
                          ct cu cf varargs
                          uses-consts
                          (ir-func-sub-funcs fn)
                          (ir-func-local-funcs fn)
                          (> (ir-func-env-count fn) 0)))
         (cur-off -16) ; [fp - 16] = saved x24 (slot 0 of tagged area)
         (n-tagged 1)
         (ct-offs nil)
         (cu-offs nil)
         (cf-offs nil)
         (arg-save-base nil)
         (tsp-base nil)
         (usp-base nil)
         (nargs-off nil))
    (unless needs-frame
      (return-from compute-frame-layout
        (make-cg-ctx :fn fn :buf buf :leaf-p t :frame-size 0 :n-tagged-words 0
                     :sub-unit-map nil)))
    ;; Tagged area: saved x24 (-16), then callee-saved tagged regs, then varargs save, then tagged spills
    (decf cur-off 8)
    (dolist (r ct)
      (push (cons r cur-off) ct-offs)
      (decf cur-off 8)
      (incf n-tagged))
    (when varargs
      (setf arg-save-base cur-off)
      (decf cur-off (* 6 8))
      (incf n-tagged 6))
    (setf tsp-base cur-off)
    (decf cur-off (* n-tsp 8))
    (incf n-tagged n-tsp)
    ;; Unboxed area: callee-saved unboxed GP, callee-saved FP, saved nargs, unboxed spills
    (dolist (r cu)
      (push (cons r cur-off) cu-offs)
      (decf cur-off 8))
    (dolist (r cf)
      (push (cons r cur-off) cf-offs)
      (decf cur-off 8))
    (when varargs
      (setf nargs-off cur-off)
      (decf cur-off 8))
    (setf usp-base cur-off)
    (decf cur-off (* n-usp 8))
    ;; Total bytes below fp + 16 bytes for [fp+0]=prev_fp, [fp+8]=lr
    ;; Note: cur-off is the next free negative offset, so lowest used byte is (+ cur-off 8)
    (let* ((below-fp (- (+ cur-off 8))) ; positive bytes needed below fp
           (total (align16 (+ 16 below-fp))))
      (make-cg-ctx :fn fn
                   :buf buf
                   :leaf-p nil
                   :frame-size total
                   :n-tagged-words n-tagged
                   :callee-tagged-offs (nreverse ct-offs)
                   :callee-unboxed-offs (nreverse cu-offs)
                   :callee-fp-offs (nreverse cf-offs)
                   :tagged-spill-base tsp-base
                   :unboxed-spill-base usp-base
                   :arg-save-base arg-save-base
                   :nargs-save-off nargs-off
                   :sub-unit-map (when (ir-func-sub-funcs fn)
                                   (make-hash-table :test 'eq))))))

(defun fn-phi-moves (fn pred-bb succ-bb)
  (declare (optimize (speed 3) (safety 0)))
  (let ((ht (ir-func-phi-moves fn)))
    (and ht (gethash (phi-edge-key pred-bb succ-bb) ht))))

(defun fn-live-tagged-mask (fn insn)
  (declare (optimize (speed 3) (safety 0)))
  (let ((ht (ir-func-live-tagged-at-insn fn)))
    (if ht (or (gethash insn ht) 0) 0)))

(defun fn-cold-live (fn insn)
  (declare (optimize (speed 3) (safety 0)))
  (let ((ht (ir-func-cold-live-regs fn)))
    (and ht (gethash insn ht))))

(defun spill-fp-offset (ctx loc)
  (declare (optimize (speed 3) (safety 0)))
  (if (eq (car loc) :spill-tagged)
      (- (the fixnum (cg-ctx-tagged-spill-base ctx))
         (the fixnum (ash (the fixnum (cadr loc)) 3)))
      (- (the fixnum (cg-ctx-unboxed-spill-base ctx))
         (the fixnum (ash (the fixnum (cadr loc)) 3)))))

(defun emit-ld-fp (buf reg fp-off &optional fp-p)
  (declare (optimize (speed 3) (safety 0)) (type fixnum reg fp-off))
  (cond
    ((and (>= fp-off -256) (<= fp-off 255))
     (if fp-p (emit-ldur-d buf reg +reg-fp+ fp-off)
              (emit-ldur buf reg +reg-fp+ fp-off)))
    ((and (< fp-off 0) (<= (- fp-off) 4095))
     (emit-sub-imm buf 15 +reg-fp+ (- fp-off))
     (if fp-p (emit-ldr-d-imm buf reg 15 0)
              (emit-ldr-imm buf reg 15 0)))
    (t
     (emit-mov-imm buf 15 fp-off)
     (emit-add-reg buf 15 +reg-fp+ 15)
     (if fp-p (emit-ldr-d-imm buf reg 15 0)
              (emit-ldr-imm buf reg 15 0)))))

(defun emit-st-fp (buf reg fp-off &optional fp-p)
  (declare (optimize (speed 3) (safety 0)) (type fixnum reg fp-off))
  (cond
    ((and (>= fp-off -256) (<= fp-off 255))
     (if fp-p (emit-stur-d buf reg +reg-fp+ fp-off)
              (emit-stur buf reg +reg-fp+ fp-off)))
    ((and (< fp-off 0) (<= (- fp-off) 4095))
     (emit-sub-imm buf 15 +reg-fp+ (- fp-off))
     (if fp-p (emit-str-d-imm buf reg 15 0)
              (emit-str-imm buf reg 15 0)))
    (t
     (emit-mov-imm buf 15 fp-off)
     (emit-add-reg buf 15 +reg-fp+ 15)
     (if fp-p (emit-str-d-imm buf reg 15 0)
              (emit-str-imm buf reg 15 0)))))

(defun emit-sub-sp (buf n)
  (declare (optimize (speed 3) (safety 0)) (type fixnum n))
  (cond
    ((= n 0) nil)
    ((<= n 4095) (emit-sub-imm buf +reg-sp+ +reg-sp+ n))
    (t (emit-mov-imm buf +reg-tmp0+ n)
       (emit-mov-sp buf +reg-tmp1+ +reg-sp+)
       (emit-sub-reg buf +reg-tmp1+ +reg-tmp1+ +reg-tmp0+)
       (emit-mov-sp buf +reg-sp+ +reg-tmp1+))))

(defun emit-add-sp (buf n)
  (declare (optimize (speed 3) (safety 0)) (type fixnum n))
  (cond
    ((= n 0) nil)
    ((<= n 4095) (emit-add-imm buf +reg-sp+ +reg-sp+ n))
    (t (emit-mov-imm buf +reg-tmp0+ n)
       (emit-mov-sp buf +reg-tmp1+ +reg-sp+)
       (emit-add-reg buf +reg-tmp1+ +reg-tmp1+ +reg-tmp0+)
       (emit-mov-sp buf +reg-sp+ +reg-tmp1+))))

(defun emit-remat (ctx reg def)
  "Materialize a rematerializable constant DEF directly into GP register REG without clobbering any other GP reg."
  (declare (optimize (speed 3) (safety 0)))
  (let ((buf (cg-ctx-buf ctx))
        (op (ir-insn-op def))
        (aux (ir-insn-aux def)))
    (ecase op
      (:const-nil    (emit-mov-reg buf reg +reg-nil+))
      (:const-t      (emit-ldr-imm buf reg +reg-thread+ +th-t+))
      (:const-tagged (emit-mov-imm buf reg aux))
      (:const-i64    (emit-mov-imm buf reg aux))
      (:const-pool   (emit-load-const ctx reg aux)))))

(defun emit-st-fp-list (buf pairs &optional fp-p)
  "Save list of (reg . fp-off) pairs (descending by 8) using paired STP when in range."
  (let ((cur pairs))
    (loop while cur do
      (let* ((p1 (car cur))
             (p2 (cadr cur))
             (off1 (cdr p1))
             (off2 (and p2 (cdr p2))))
        (if (and p2 (= off2 (- off1 8)) (<= -512 off2 504) (= (logand off2 7) 0))
            (progn
              (if fp-p
                  (emit-stp-d buf (car p2) (car p1) +reg-fp+ off2)
                  (emit-stp buf (car p2) (car p1) +reg-fp+ off2))
              (setf cur (cddr cur)))
            (progn
              (emit-st-fp buf (car p1) off1 fp-p)
              (setf cur (cdr cur))))))))

(defun emit-ld-fp-list (buf pairs &optional fp-p)
  "Restore list of (reg . fp-off) pairs (descending by 8) using paired LDP when in range."
  (let ((cur pairs))
    (loop while cur do
      (let* ((p1 (car cur))
             (p2 (cadr cur))
             (off1 (cdr p1))
             (off2 (and p2 (cdr p2))))
        (if (and p2 (= off2 (- off1 8)) (<= -512 off2 504) (= (logand off2 7) 0))
            (progn
              (if fp-p
                  (emit-ldp-d buf (car p2) (car p1) +reg-fp+ off2)
                  (emit-ldp buf (car p2) (car p1) +reg-fp+ off2))
              (setf cur (cddr cur)))
            (progn
              (emit-ld-fp buf (car p1) off1 fp-p)
              (setf cur (cdr cur))))))))

(defun val-gp-reg (ctx val scratch)
  "Return GP reg holding VAL; if spilled or rematerialized, load into SCRATCH and return SCRATCH."
  (declare (optimize (speed 3) (safety 0)))
  (let ((loc (ir-val-loc val)))
    (cond
      ((null loc)
       (emit-mov-reg (cg-ctx-buf ctx) scratch +reg-nil+)
       scratch)
      ((eq (car loc) :gp) (cadr loc))
      ((eq (car loc) :remat)
       (if (eq (ir-insn-op (cadr loc)) :const-nil)
           +reg-nil+
           (progn
             (emit-remat ctx scratch (cadr loc))
             scratch)))
      (t
       (emit-ld-fp (cg-ctx-buf ctx) scratch (spill-fp-offset ctx loc))
       scratch))))

(defun val-fp-reg (ctx val scratch)
  "Return FP reg holding VAL; if spilled, load into SCRATCH and return SCRATCH."
  (declare (optimize (speed 3) (safety 0)))
  (let ((loc (ir-val-loc val)))
    (cond
      ((null loc) scratch)
      ((eq (car loc) :fp) (cadr loc))
      (t
       (emit-ld-fp (cg-ctx-buf ctx) scratch (spill-fp-offset ctx loc) t)
       scratch))))

(defun dst-gp-reg (val scratch)
  (declare (optimize (speed 3) (safety 0)))
  (let ((loc (ir-val-loc val)))
    (if (and loc (eq (car loc) :gp)) (cadr loc) scratch)))

(defun dst-fp-reg (val scratch)
  (declare (optimize (speed 3) (safety 0)))
  (let ((loc (ir-val-loc val)))
    (if (and loc (eq (car loc) :fp)) (cadr loc) scratch)))

(defun store-gp-dst (ctx val reg)
  (declare (optimize (speed 3) (safety 0)))
  (let ((loc (ir-val-loc val)))
    (when loc
      (let ((k (car loc)))
        (cond
          ((eq k :gp)
           (let ((r (the fixnum (cadr loc))))
             (unless (= r (the fixnum reg))
               (emit-mov-reg (cg-ctx-buf ctx) r reg))))
          ((eq k :remat) nil)
          (t
           (emit-st-fp (cg-ctx-buf ctx) reg (spill-fp-offset ctx loc))))))))

(defun store-fp-dst (ctx val reg)
  (declare (optimize (speed 3) (safety 0)))
  (let ((loc (ir-val-loc val)))
    (when loc
      (cond
        ((eq (car loc) :fp)
         (let ((r (the fixnum (cadr loc))))
           (unless (= r (the fixnum reg))
             (emit-fmov-d (cg-ctx-buf ctx) r reg))))
        (t
         (emit-st-fp (cg-ctx-buf ctx) reg (spill-fp-offset ctx loc) t))))))

;;; ============================================================================
;;; Constant Pool Load Helper (GC-Safe via x24 -> code_obj -> consts[idx])
;;; ============================================================================

(defun emit-load-const (ctx reg idx)
  "Load const-pool entry IDX into REG without clobbering any other register (for idx <= 4091)."
  (let ((buf (cg-ctx-buf ctx))
        ;; x24 is tagged TAG_FUNC (+5): code_obj is at untagged +16 => [x24, #11]
        ;; code_obj is tagged TAG_OTHER (+11): consts[0] is at untagged +32 => [code, #21 + 8*idx]
        (off (+ 21 (* 8 idx))))
    (emit-ldur buf reg +reg-cur-fn+ 11)
    (if (<= off 255)
        (emit-ldur buf reg reg off)
        (progn
          (emit-and-imm buf reg reg (lognot 15))
          (let ((uoff (+ 32 (* 8 idx))))
            (if (<= uoff 32760)
                (emit-ldr-imm buf reg reg uoff)
                (let ((tmp (if (= reg +reg-tmp1+) +reg-tmp0+ +reg-tmp1+)))
                  (emit-mov-imm buf tmp uoff)
                  (emit-ldr-reg buf reg reg tmp))))))))

;;; ============================================================================
;;; Inline Bump-Pointer Allocation Helper (6-insn Fast Path + Cold GC Stub!)
;;; ============================================================================

(defun emit-inline-alloc (ctx raw-bytes reg-mask body-fn)
  "Emit 16-byte aligned bump-pointer allocation of RAW-BYTES.
   Calls BODY-FN with (raw-ptr-reg) where raw-ptr-reg holds the allocated address
   and x28 has ALREADY been advanced!"
  (let* ((buf (cg-ctx-buf ctx))
         (sz (align16 raw-bytes))
         (slow-lbl (asm-make-label buf))
         (done-lbl (asm-make-label buf)))
    ;; Fast path:
    ;;   add x16, x28, #sz
    ;;   cmp x16, x25
    ;;   b.hi slow_lbl
    ;;   mov x17, x28
    ;;   mov x28, x16
    ;;   ; body uses x17!
    (if (<= sz 4095)
        (emit-add-imm buf +reg-tmp0+ +reg-alloc+ sz)
        (progn
          (emit-mov-imm buf +reg-tmp0+ sz)
          (emit-add-reg buf +reg-tmp0+ +reg-alloc+ +reg-tmp0+)))
    (emit-cmp-reg buf +reg-tmp0+ +reg-alloc-end+)
    (emit-b-cond buf +cc-hi+ slow-lbl)
    (emit-mov-reg buf +reg-tmp1+ +reg-alloc+)
    (emit-mov-reg buf +reg-alloc+ +reg-tmp0+)
    (asm-bind-label buf done-lbl)
    ;; Body uses +reg-tmp1+ (x17) as the raw allocated address!
    (funcall body-fn +reg-tmp1+)
    ;; Out-of-line cold stub
    (push (lambda ()
            (asm-bind-label buf slow-lbl)
            (emit-mov-imm buf +reg-tmp1+ (logior (ash (logand reg-mask #xFFFFFFFF) 32) sz))
            (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-gc-tramp+)
            (emit-blr buf +reg-tmp0+)
            ;; _col_gc_alloc_trampoline returns raw ptr in x16; move to x17 and jump back!
            (emit-mov-reg buf +reg-tmp1+ +reg-tmp0+)
            (emit-b buf done-lbl))
          (cg-ctx-cold-stubs ctx))))

;;; ============================================================================
;;; Parallel Move Resolution for SSA Phi Edges (Handles Register Cycles!)
;;; ============================================================================

(defun emit-loc-move (ctx dst-loc src-loc is-fp)
  (let ((buf (cg-ctx-buf ctx)))
    (when (equal dst-loc src-loc) (return-from emit-loc-move))
    (cond
      (is-fp
       (cond
         ((and (eq (first dst-loc) :fp) (eq (first src-loc) :fp))
          (emit-fmov-d buf (second dst-loc) (second src-loc)))
         ((and (eq (first dst-loc) :fp) (not (eq (first src-loc) :fp)))
          (emit-ld-fp buf (second dst-loc) (spill-fp-offset ctx src-loc) t))
         ((and (not (eq (first dst-loc) :fp)) (eq (first src-loc) :fp))
          (emit-st-fp buf (second src-loc) (spill-fp-offset ctx dst-loc) t))
         (t
          (emit-ld-fp buf +fp-tmp0+ (spill-fp-offset ctx src-loc) t)
          (emit-st-fp buf +fp-tmp0+ (spill-fp-offset ctx dst-loc) t))))
      (t
       (cond
         ((and (eq (first dst-loc) :gp) (eq (first src-loc) :gp))
          (emit-mov-reg buf (second dst-loc) (second src-loc)))
         ((and (eq (first dst-loc) :gp) (eq (first src-loc) :remat))
          (emit-remat ctx (second dst-loc) (second src-loc)))
         ((and (not (eq (first dst-loc) :gp)) (eq (first src-loc) :remat))
          (if (eq (ir-insn-op (second src-loc)) :const-nil)
              (emit-st-fp buf +reg-nil+ (spill-fp-offset ctx dst-loc))
              (progn
                (emit-remat ctx +reg-tmp0+ (second src-loc))
                (emit-st-fp buf +reg-tmp0+ (spill-fp-offset ctx dst-loc)))))
         ((and (eq (first dst-loc) :gp) (not (eq (first src-loc) :gp)))
          (emit-ld-fp buf (second dst-loc) (spill-fp-offset ctx src-loc)))
         ((and (not (eq (first dst-loc) :gp)) (eq (first src-loc) :gp))
          (emit-st-fp buf (second src-loc) (spill-fp-offset ctx dst-loc)))
         (t
          (emit-ld-fp buf +reg-tmp0+ (spill-fp-offset ctx src-loc))
          (emit-st-fp buf +reg-tmp0+ (spill-fp-offset ctx dst-loc))))))))

(defun loc-equal-p (a b)
  (declare (optimize (speed 3) (safety 0)))
  (or (eq a b)
      (and (consp a) (consp b)
           (eq (car a) (car b))
           (eq (cadr a) (cadr b)))))

(defun emit-parallel-moves (ctx pairs is-fp)
  "Emit parallel register/spill copies for PAIRS = ((dst-loc . src-loc) ...)."
  (declare (optimize (speed 3) (safety 0)))
  (let ((pending nil))
    (dolist (p pairs)
      (unless (loc-equal-p (car p) (cdr p))
        (push p pending)))
    (when pending
      (let ((scratch (if is-fp (list :fp +fp-tmp1+) (list :gp +reg-tmp1+))))
        (loop while pending do
          ;; Find a move whose dst is NOT a src of any other pending move
          (let ((ready nil)
                (ready-prev nil)
                (prev nil)
                (cur pending))
            (loop while cur do
              (let* ((m (car cur))
                     (dst (car m))
                     (blocked nil))
                (dolist (other pending)
                  (when (loc-equal-p dst (cdr other))
                    (setf blocked t)
                    (return)))
                (unless blocked
                  (setf ready m ready-prev prev)
                  (return)))
              (setf prev cur cur (cdr cur)))
            (if ready
                (progn
                  (emit-loc-move ctx (car ready) (cdr ready) is-fp)
                  (if ready-prev
                      (rplacd ready-prev (cddr ready-prev))
                      (setf pending (cdr pending))))
                ;; Cycle detected! Break cycle by saving first move's dst to scratch!
                (let* ((m (car pending))
                       (saved-loc (car m)))
                  (emit-loc-move ctx scratch saved-loc is-fp)
                  ;; Replace all pending uses of saved-loc as src with scratch
                  (dolist (p pending)
                    (when (loc-equal-p (cdr p) saved-loc)
                      (setf (cdr p) scratch)))))))))))

(defun emit-phi-moves-for-edge (ctx pred-bb succ-bb)
  (declare (optimize (speed 3) (safety 0)))
  (let ((moves (fn-phi-moves (cg-ctx-fn ctx) pred-bb succ-bb)))
    (when moves
      (let ((gp-pairs nil) (fp-pairs nil))
        (dolist (m moves)
          (let* ((dv (car m)) (sv (cdr m))
                 (dl (ir-val-loc dv)) (sl (ir-val-loc sv)))
            (when (and dl sl (not (loc-equal-p dl sl)))
              (let ((rep (ir-val-rep dv)))
                (if (or (eq rep :f64) (eq rep :f32))
                    (push (cons dl sl) fp-pairs)
                    (push (cons dl sl) gp-pairs))))))
        (when gp-pairs (emit-parallel-moves ctx gp-pairs nil))
        (when fp-pairs (emit-parallel-moves ctx fp-pairs t))))))

;;; ============================================================================
;;; Comparison Condition Code Mapping
;;; ============================================================================

(defun cmp-op-to-arm64-cc (op &optional float-p)
  (ecase op
    (:=  +cc-eq+)
    (:/= +cc-ne+)
    (:<  (if float-p +cc-mi+ +cc-lt+))
    (:<= (if float-p +cc-ls+ +cc-le+))
    (:>  +cc-gt+)
    (:>= +cc-ge+)))

;;; ============================================================================
;;; Call Argument Setup Helper (x0..x5 + outgoing stack args)
;;; ============================================================================

(defun emit-coerce-fn-reg (ctx)
  "Ensure +reg-fn+ holds a function (+tag-func+). Fast path is 3 instructions.
   If +reg-fn+ is a non-NIL symbol (+tag-symbol+), dereference sym->function;
   if unbound or non-callable, redirect call to (%coerce-fn-error obj)."
  (let* ((buf (cg-ctx-buf ctx))
         (fn (cg-ctx-fn ctx))
         (ok-lbl (asm-make-label buf))
         (err-lbl (asm-make-label buf))
         (err-idx (ir-add-const fn 'cl-user::%coerce-fn-error)))
    (emit-and-imm buf +reg-tmp0+ +reg-fn+ #xF)
    (emit-cmp-imm buf +reg-tmp0+ +tag-func+)
    (emit-b-cond buf +cc-eq+ ok-lbl)
    ;; Check if non-NIL symbol (+tag-symbol+ = 7)
    (emit-cmp-imm buf +reg-tmp0+ +tag-symbol+)
    (emit-b-cond buf +cc-ne+ err-lbl)
    (emit-cmp-reg buf +reg-fn+ +reg-nil+)
    (emit-b-cond buf +cc-eq+ err-lbl)
    (emit-ldur buf +reg-tmp0+ +reg-fn+ 9) ; sym->function (+sym-function+ - +tag-symbol+ = 16 - 7 = 9)
    (emit-cmp-imm buf +reg-tmp0+ +unbound+)
    (emit-b-cond buf +cc-eq+ err-lbl)
    (emit-mov-reg buf +reg-fn+ +reg-tmp0+)
    (emit-b buf ok-lbl)
    ;; Error path: redirect call to (%coerce-fn-error bad-fn)
    (asm-bind-label buf err-lbl)
    (emit-mov-reg buf 0 +reg-fn+)
    (emit-mov-imm buf +reg-nargs+ 1)
    (emit-load-const ctx +reg-fn+ err-idx)
    (emit-ldur buf +reg-fn+ +reg-fn+ 9)
    (asm-bind-label buf ok-lbl)))

(defun emit-setup-call-args (ctx arg-vals)
  "Move ARG-VALS into x0..x5 (parallel-safe!) and push args 6+ onto stack.
   Returns stack bytes pushed (0 if <= 6 args)."
  (let* ((buf (cg-ctx-buf ctx))
         (n (length arg-vals))
         (stack-bytes 0))
    (when (> n 6)
      (let* ((n-extra (- n 6))
             (aligned (align16 (* 8 n-extra))))
        (setf stack-bytes aligned)
        (emit-sub-sp buf aligned)
        (loop for i from 6 below n
              for v in (nthcdr 6 arg-vals) do
                (let ((r (val-gp-reg ctx v +reg-tmp1+)))
                  (emit-str-imm buf r +reg-sp+ (* 8 (- i 6)))))))
    ;; Move first min(n, 6) args into x0..x5 safely via parallel moves!
    (let ((pairs nil))
      (loop for i from 0 below (min n 6)
            for v in arg-vals do
              (let ((sl (ir-val-loc v)))
                (when sl
                  (push (cons (list :gp i) sl) pairs))))
      (when pairs (emit-parallel-moves ctx pairs nil)))
    stack-bytes))

;;; ============================================================================
;;; Prologue & Epilogue Generation
;;; ============================================================================

(defun emit-prologue (ctx)
  (let* ((fn (cg-ctx-fn ctx))
         (buf (cg-ctx-buf ctx))
         (entry-lbl (or (ir-func-asm-entry-label fn) (asm-make-label buf)))
         (fast-lbl  (or (ir-func-asm-fast-entry-label fn) (asm-make-label buf))))
    (setf (ir-func-asm-entry-label fn) entry-lbl
          (ir-func-asm-fast-entry-label fn) fast-lbl)
    (asm-bind-label buf entry-lbl)
    ;; Arity check for non-local functions when safety > 0
    (when (and (not (ir-func-is-local-p fn))
               (> (ir-func-safety fn) 0)
               (not (eq (ir-func-name fn) 'cl-user::%arity-error)))
      (let* ((min-a (ir-func-min-args fn))
             (max-a (ir-func-max-args fn))
             (fixed-p (not (ir-func-has-varargs-p fn)))
             (need-check (or fixed-p (> min-a 0) max-a)))
        (when need-check
          (let ((err-lbl (asm-make-label buf))
                (err-idx (ir-add-const fn 'cl-user::%arity-error)))
            (cond
              (fixed-p
               (emit-cmp-imm buf +reg-nargs+ min-a)
               (emit-b-cond buf +cc-ne+ err-lbl))
              (t
               (when (> min-a 0)
                 (emit-cmp-imm buf +reg-nargs+ min-a)
                 (emit-b-cond buf +cc-lo+ err-lbl))
               (when max-a
                 (emit-cmp-imm buf +reg-nargs+ max-a)
                 (emit-b-cond buf +cc-hi+ err-lbl))))
            (push
             (lambda ()
               (asm-bind-label buf err-lbl)
               ;; Tail-call (%arity-error callee-fn expected-fixnum got-fixnum)
               (emit-mov-reg buf 0 +reg-fn+)
               (emit-mov-imm buf 1 (box-fixnum min-a))
               (emit-lsl-imm buf 2 +reg-nargs+ 1)
               (emit-mov-imm buf +reg-nargs+ 3)
               ;; Load const err-idx from +reg-fn+ (caller's fn is still in +reg-cur-fn+)
               (let ((off (+ 21 (* 8 err-idx))))
                 (emit-ldur buf +reg-fn+ +reg-fn+ 11)
                 (if (<= off 255)
                     (emit-ldur buf +reg-fn+ +reg-fn+ off)
                     (progn
                       (emit-and-imm buf +reg-fn+ +reg-fn+ (lognot 15))
                       (let ((uoff (+ 32 (* 8 err-idx))))
                         (if (<= uoff 32760)
                             (emit-ldr-imm buf +reg-fn+ +reg-fn+ uoff)
                             (progn
                               (emit-mov-imm buf +reg-tmp0+ uoff)
                               (emit-ldr-reg buf +reg-fn+ +reg-fn+ +reg-tmp0+)))))))
               (emit-ldur buf +reg-fn+ +reg-fn+ 9)
               (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)
               (emit-br buf +reg-tmp0+))
             (cg-ctx-cold-stubs ctx))))))
    (asm-bind-label buf fast-lbl)
    (unless (cg-ctx-leaf-p ctx)
      (let ((fs (cg-ctx-frame-size ctx))
            (fp-slot (- (cg-ctx-frame-size ctx) 16)))
        (emit-sub-sp buf fs)
        (if (<= fp-slot 504)
            (emit-stp buf +reg-fp+ +reg-lr+ +reg-sp+ fp-slot)
            (progn
              (emit-mov-imm buf +reg-tmp0+ fp-slot)
              (emit-mov-sp buf +reg-tmp1+ +reg-sp+)
              (emit-add-reg buf +reg-tmp0+ +reg-tmp1+ +reg-tmp0+)
              (emit-stp buf +reg-fp+ +reg-lr+ +reg-tmp0+ 0)))
        (if (<= fp-slot 4095)
            (emit-add-imm buf +reg-fp+ +reg-sp+ fp-slot)
            (progn
              (emit-mov-imm buf +reg-tmp0+ fp-slot)
              (emit-mov-sp buf +reg-tmp1+ +reg-sp+)
              (emit-add-reg buf +reg-fp+ +reg-tmp1+ +reg-tmp0+)))
        ;; Store GC frame descriptor at [fp - 8] and caller's x24 at [fp - 16] via single STP!
        ;;   bits 48..63 = magic, bits 16..31 = n_stack_args (max(0, nargs-6)), bits 0..15 = n_tagged_words
        (let ((base-desc (logior +frame-magic-lisp+ (cg-ctx-n-tagged-words ctx))))
          (cond
            ((ir-func-needs-arg-save-p fn)
             (emit-mov-imm buf +reg-tmp0+ base-desc)
             (emit-subs-imm buf +reg-tmp1+ +reg-nargs+ 6)
             (emit-csel buf +reg-tmp1+ +reg-tmp1+ 31 +cc-gt+)
             (emit-lsl-imm buf +reg-tmp1+ +reg-tmp1+ 16)
             (emit-orr-reg buf +reg-tmp0+ +reg-tmp0+ +reg-tmp1+))
            ((> (ir-func-min-args fn) 6)
             (emit-mov-imm buf +reg-tmp0+
                           (logior base-desc (ash (- (ir-func-min-args fn) 6) 16))))
            (t
             (emit-mov-imm buf +reg-tmp0+ base-desc)))
          (emit-stp buf +reg-cur-fn+ +reg-tmp0+ +reg-fp+ -16))
        (emit-mov-reg buf +reg-cur-fn+ +reg-fn+)
        ;; Save callee-saved tagged GP regs (x19..x21)
        (emit-st-fp-list buf (cg-ctx-callee-tagged-offs ctx))
        ;; Initialize tagged spill slots to NIL so GC never sees garbage!
        (let ((ntsp (ir-func-n-tagged-spills fn))
              (base (cg-ctx-tagged-spill-base ctx))
              (i 0))
          (loop while (< i ntsp) do
            (let ((off (- base (* 8 i))))
              (if (and (< (1+ i) ntsp) (<= -512 (- off 8) 504) (= (logand (- off 8) 7) 0))
                  (progn
                    (emit-stp buf +reg-nil+ +reg-nil+ +reg-fp+ (- off 8))
                    (incf i 2))
                  (progn
                    (emit-st-fp buf +reg-nil+ off)
                    (incf i 1))))))
        ;; Save varargs x0..x5 (branchlessly storing NIL for unused slots i >= nargs!) and x6 (nargs)
        (when (ir-func-needs-arg-save-p fn)
          (dotimes (i 6)
            (emit-cmp-imm buf +reg-nargs+ i)
            (emit-csel buf +reg-tmp0+ i +reg-nil+ +cc-hi+)
            (emit-st-fp buf +reg-tmp0+ (- (cg-ctx-arg-save-base ctx) (* 8 i))))
          (emit-st-fp buf +reg-nargs+ (cg-ctx-nargs-save-off ctx)))
        ;; Save callee-saved unboxed GP (x22..x23) and FP (d8..d15)
        (emit-st-fp-list buf (cg-ctx-callee-unboxed-offs ctx))
        (emit-st-fp-list buf (cg-ctx-callee-fp-offs ctx) t)))))

(defun mv-producer-op-p (op)
  (member op '(:call :call-sym :call-self :call-local
               :apply-vec :mv-call :values :mv-restore-all :catch-val)))

(defun mv-preserving-op-p (op)
  (member op '(:unwind-pop :unbind-special :restore-bind-sp :nop)))

(defun block-live-phi-count (bb)
  (let ((count 0)
        (insns (ir-block-insns bb)))
    (declare (type fixnum count))
    (dotimes (k (length insns) count)
      (let ((in (aref insns k)))
        (when (and (not (ir-insn-dead-p in)) (eq (ir-insn-op in) :phi))
          (incf count))))))

(defun mv-live-at-pos-p (v0 bb start-idx visited mv-phis)
  (let ((def0 (and v0 (ir-val-def v0))))
    (when (and def0 (not (member bb visited :test #'eq)))
      (let ((insns (ir-block-insns bb)))
        (loop for k fixnum from start-idx downto 0
              for prev = (aref insns k)
              do (cond
                   ((eq prev def0)
                    (let ((dop (ir-insn-op prev)))
                      (return-from mv-live-at-pos-p
                        (or (mv-producer-op-p dop)
                            (and (eq dop :phi)
                                 mv-phis
                                 (gethash prev mv-phis))))))
                   ((or (ir-insn-dead-p prev)
                        (mv-preserving-op-p (ir-insn-op prev))))
                   (t (return-from mv-live-at-pos-p nil))))
        ;; Reached start of BB without clobbering MVs; trace across single-pred unconditional :br
        (let ((preds (ir-block-preds bb)))
          (when (and (= (length preds) 1)
                     (= (block-live-phi-count bb) 0))
            (let ((pbb (first preds)))
              (when (block-ends-with-br-to-p pbb bb)
                (mv-live-at-pos-p v0 pbb (- (length (ir-block-insns pbb)) 2)
                                  (cons bb visited) mv-phis)))))))))

(defun compute-mv-phis (ctx)
  "Find :phi instructions feeding MV consumers (:ret, :mv-save-all, :mv-ref)
that merge at least one MV-producing edge, and record single-value edges that
must materialize (x0=val, x6=1) before branching."
  (let* ((fn (cg-ctx-fn ctx))
         (has-any-phi nil))
    (loop for bb across (ir-func-blocks fn) do
      (when (> (block-live-phi-count bb) 0)
        (setf has-any-phi t)
        (return)))
    (unless has-any-phi
      (return-from compute-mv-phis nil))
    (let ((cand-list nil)
          (cand-ht nil))
      (labels ((collect-from (v0 bb start-idx visited)
                 (let ((def0 (and v0 (ir-val-def v0))))
                   (when (and def0 (not (member bb visited :test #'eq)))
                     (let ((insns (ir-block-insns bb)))
                       (loop for k fixnum from start-idx downto 0
                             for prev = (aref insns k)
                             do (cond
                                  ((eq prev def0)
                                   (when (eq (ir-insn-op prev) :phi)
                                     (unless cand-ht (setf cand-ht (make-hash-table :test 'eq)))
                                     (unless (gethash prev cand-ht)
                                       (setf (gethash prev cand-ht) t)
                                       (push prev cand-list)
                                       (let ((nv (cons bb visited)))
                                         (dolist (pair (ir-insn-aux prev))
                                           (let ((pbb (car pair)))
                                             (when (block-ends-with-br-to-p pbb bb)
                                               (collect-from (cdr pair) pbb
                                                             (- (length (ir-block-insns pbb)) 2)
                                                             nv)))))))
                                   (return-from collect-from nil))
                                  ((or (ir-insn-dead-p prev)
                                       (mv-preserving-op-p (ir-insn-op prev))))
                                  (t (return-from collect-from nil))))
                       (let ((preds (ir-block-preds bb)))
                         (when (and (= (length preds) 1)
                                    (= (block-live-phi-count bb) 0))
                           (let ((pbb (first preds)))
                             (when (block-ends-with-br-to-p pbb bb)
                               (collect-from v0 pbb (- (length (ir-block-insns pbb)) 2)
                                             (cons bb visited)))))))))))
        (loop for bb across (ir-func-blocks fn) do
          (let* ((insns (ir-block-insns bb))
                 (len (length insns)))
            (declare (type fixnum len))
            (dotimes (i len)
              (let ((in (aref insns i)))
                (unless (ir-insn-dead-p in)
                  (let ((op (ir-insn-op in)))
                    (cond
                      ((or (eq op :ret) (eq op :mv-save-all))
                       (when (ir-insn-args in)
                         (collect-from (first (ir-insn-args in)) bb (1- i) nil)))
                      ((eq op :throw)
                       (when (second (ir-insn-args in))
                         (collect-from (second (ir-insn-args in)) bb (1- i) nil)))
                      ((eq op :mv-ref)
                       (loop for k fixnum from (1- i) downto 0
                             for prev = (aref insns k)
                             do (unless (or (ir-insn-dead-p prev)
                                            (eq (ir-insn-op prev) :mv-ref)
                                            (mv-preserving-op-p (ir-insn-op prev)))
                                  (when (ir-insn-dst prev)
                                    (collect-from (ir-insn-dst prev) bb k nil))
                                  (return))))))))))))
      (when cand-list
        (let ((mv-phis (make-hash-table :test 'eq))
              (changed t))
          (loop while changed do
            (setf changed nil)
            (dolist (p cand-list)
              (unless (gethash p mv-phis)
                (let ((bb (ir-insn-block p))
                      (pairs (ir-insn-aux p)))
                  (when (and pairs
                             (= (block-live-phi-count bb) 1)
                             (every (lambda (pair)
                                      (block-ends-with-br-to-p (car pair) bb))
                                    pairs)
                             (some (lambda (pair)
                                     (let ((pbb (car pair)))
                                       (mv-live-at-pos-p (cdr pair) pbb
                                                         (- (length (ir-block-insns pbb)) 2)
                                                         (list bb) mv-phis)))
                                   pairs))
                    (setf (gethash p mv-phis) t
                          changed t))))))
          (when (> (hash-table-count mv-phis) 0)
            (let ((mat (make-hash-table :test 'eq)))
              (maphash (lambda (p v)
                         (declare (ignore v))
                         (let ((bb (ir-insn-block p)))
                           (dolist (pair (ir-insn-aux p))
                             (let ((pbb (car pair))
                                   (pval (cdr pair)))
                               (unless (mv-live-at-pos-p pval pbb
                                                         (- (length (ir-block-insns pbb)) 2)
                                                         (list bb) mv-phis)
                                 (setf (gethash pbb mat) pval))))))
                       mv-phis)
              (setf (cg-ctx-mv-phis ctx) mv-phis
                    (cg-ctx-mv-edge-mat ctx) mat))))))))

(defun mv-live-from-prev-p (ctx v0 insn)
  "Return T if V0's multiple values are live in x0..x3/x6/mv_buf at INSN."
  (let* ((bb (ir-insn-block insn))
         (insns (ir-block-insns bb))
         (pos (position insn insns :test #'eq)))
    (and pos (mv-live-at-pos-p v0 bb (1- pos) nil (cg-ctx-mv-phis ctx)))))

(defun emit-epilogue (ctx &optional (set-single-val t))
  (let ((buf (cg-ctx-buf ctx)))
    (when set-single-val
      (emit-mov-imm buf +reg-nargs+ 1))
    (unless (cg-ctx-leaf-p ctx)
      ;; Restore callee-saved FP, unboxed GP, tagged GP, and x24 via paired LDP!
      (emit-ld-fp-list buf (cg-ctx-callee-fp-offs ctx) t)
      (emit-ld-fp-list buf (cg-ctx-callee-unboxed-offs ctx))
      (emit-ld-fp-list buf (cons (cons +reg-cur-fn+ -16) (cg-ctx-callee-tagged-offs ctx)))
      ;; 2-insn signal-safe teardown: sp = fp (= old_sp - 16), then ldp fp, lr, [sp], #16!
      (emit-mov-sp buf +reg-sp+ +reg-fp+)
      (emit-ldp-post buf +reg-fp+ +reg-lr+ +reg-sp+ 16))
    (emit-ret buf)))

;;; ============================================================================
;;; Helper: Emit Global Symbol Call (for slow paths & :call-sym)
;;; ============================================================================

(defun emit-call-global-sym (ctx sym)
  "Emit call to global symbol SYM assuming args are already in x0..x5 and nargs in x6!"
  (let* ((buf (cg-ctx-buf ctx))
         (idx (ir-add-const (cg-ctx-fn ctx) sym)))
    (emit-load-const ctx +reg-fn+ idx)
    ;; sym is tagged +7 -> function slot at untagged +16 => [sym, #9]
    (emit-ldur buf +reg-fn+ +reg-fn+ 9)
    ;; fn is tagged +5 -> entry slot at untagged +8 => [fn, #3]
    (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)
    (emit-blr buf +reg-tmp0+)))

(defun emit-cold-stub-call (ctx insn setup-args-fn nargs sym &optional dst-reg)
  "Emit a GC-exact slow-path call to global SYM inside a cold stub, preserving and GC-updating
   all caller-saved registers strictly live across INSN via a temporary Lisp mini-frame."
  (let* ((fn (cg-ctx-fn ctx))
         (buf (cg-ctx-buf ctx))
         (live (fn-cold-live fn insn))
         (lt (first live))
         (lu (second live))
         (lf (third live)))
    (cond
      ((and (null lt) (null lu) (null lf))
       (funcall setup-args-fn)
       (emit-mov-imm buf +reg-nargs+ nargs)
       (emit-call-global-sym ctx sym)
       (when (and dst-reg (/= dst-reg 0))
         (emit-mov-reg buf dst-reg 0)))
      (t
       (let* ((n-tagged (1+ (length lt)))
              (n-unboxed (+ (length lu) (length lf)))
              (mini-size (align16 (+ 16 (* 8 (+ 1 n-tagged n-unboxed)))))
              (fp-slot (- mini-size 16)))
         ;; 1. Allocate mini-frame and save outer fp, lr, x24 and all live caller-saved regs
         ;;    while fp still points to outer frame and all x0..x13 are intact!
         (emit-sub-sp buf mini-size)
         (emit-stp buf +reg-fp+ +reg-lr+ +reg-sp+ fp-slot)
         (emit-str-imm buf +reg-cur-fn+ +reg-sp+ (- fp-slot 16))
         (let ((off (- fp-slot 24)))
           (dolist (r lt)
             (emit-str-imm buf r +reg-sp+ off)
             (decf off 8))
           (dolist (r lu)
             (emit-str-imm buf r +reg-sp+ off)
             (decf off 8))
           (dolist (r lf)
             (emit-str-d-imm buf r +reg-sp+ off)
             (decf off 8)))
         ;; 2. Setup call args while fp == outer_fp (reads outer spills & live x0..x13 cleanly!)
         (funcall setup-args-fn)
         ;; 3. Activate GC-exact mini-frame: fp = sp + fp-slot, [fp - 8] = magic | n-tagged
         (emit-add-imm buf +reg-fp+ +reg-sp+ fp-slot)
         (emit-mov-imm buf +reg-tmp0+ (logior +frame-magic-lisp+ n-tagged))
         (emit-stur buf +reg-tmp0+ +reg-fp+ -8)
         ;; 4. Perform slow-path call (x24 is intact!)
         (emit-mov-imm buf +reg-nargs+ nargs)
         (emit-call-global-sym ctx sym)
         ;; 5. Stash return value in x16 (+reg-tmp0+, never allocated!)
         (when dst-reg
           (emit-mov-reg buf +reg-tmp0+ 0))
         ;; 6. Restore GC-updated tagged regs, unboxed GP/FP regs, x24, outer fp/lr, and sp!
         (let ((fp-off -24))
           (dolist (r lt)
             (emit-ld-fp buf r fp-off)
             (decf fp-off 8))
           (dolist (r lu)
             (emit-ld-fp buf r fp-off)
             (decf fp-off 8))
           (dolist (r lf)
             (emit-ld-fp buf r fp-off t)
             (decf fp-off 8)))
         (emit-ldur buf +reg-cur-fn+ +reg-fp+ -16)
         (emit-ldp buf +reg-fp+ +reg-lr+ +reg-fp+ 0)
         (emit-add-sp buf mini-size)
         ;; 7. Move return value from x16 into dst-reg (if different)
         (when (and dst-reg (/= dst-reg +reg-tmp0+))
           (emit-mov-reg buf dst-reg +reg-tmp0+)))))))

;;; ============================================================================
;;; Per-Instruction ARM64 Code Emission
;;; ============================================================================

(defun emit-insn (ctx bb insn)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((fn (cg-ctx-fn ctx))
         (buf (cg-ctx-buf ctx))
         (op (ir-insn-op insn))
         (dst (ir-insn-dst insn))
         (args (ir-insn-args insn))
         (aux (ir-insn-aux insn)))
    (case op
      ;; Phi nodes are lowered on incoming edges!
      (:phi nil)

      ;; ---- Constants & Parameters ----
      (:const-nil
       (when (and dst (ir-val-loc dst) (not (eq (first (ir-val-loc dst)) :remat)))
         (let ((rd (dst-gp-reg dst +reg-tmp0+)))
           (emit-mov-reg buf rd +reg-nil+)
           (store-gp-dst ctx dst rd))))
      (:const-t
       (when (and dst (ir-val-loc dst) (not (eq (first (ir-val-loc dst)) :remat)))
         (let ((rd (dst-gp-reg dst +reg-tmp0+)))
           (emit-ldr-imm buf rd +reg-thread+ +th-t+)
           (store-gp-dst ctx dst rd))))
      (:const-tagged
       (when (and dst (ir-val-loc dst) (not (eq (first (ir-val-loc dst)) :remat)))
         (let ((rd (dst-gp-reg dst +reg-tmp0+)))
           (emit-mov-imm buf rd aux)
           (store-gp-dst ctx dst rd))))
      (:const-i64
       (when (and dst (ir-val-loc dst) (not (eq (first (ir-val-loc dst)) :remat)))
         (let ((rd (dst-gp-reg dst +reg-tmp0+)))
           (emit-mov-imm buf rd aux)
           (store-gp-dst ctx dst rd))))
      (:const-f64
       (let ((dd (dst-fp-reg dst +fp-tmp0+))
             (bits (double-to-ieee64 aux)))
         (emit-mov-imm buf +reg-tmp0+ bits)
         (emit-fmov-x-to-d buf dd +reg-tmp0+)
         (store-fp-dst ctx dst dd)))
      (:const-pool
       (when (and dst (ir-val-loc dst) (not (eq (first (ir-val-loc dst)) :remat)))
         (let ((rd (dst-gp-reg dst +reg-tmp0+)))
           (emit-load-const ctx rd aux)
           (store-gp-dst ctx dst rd))))

      (:arg
       (let ((idx aux)
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (cond
           ((ir-func-needs-arg-save-p fn)
            (if (< idx 6)
                (emit-ld-fp buf rd (- (cg-ctx-arg-save-base ctx) (* 8 idx)))
                (emit-ld-fp buf rd (+ 16 (* 8 (- idx 6))))))
           ((< idx 6)
            (emit-mov-reg buf rd idx))
           (t
            (emit-ld-fp buf rd (+ 16 (* 8 (- idx 6))))))
         (store-gp-dst ctx dst rd)))

      (:opt-arg
       (let ((idx aux)
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-cmp-imm buf +reg-nargs+ idx)
         (emit-csel buf rd idx +reg-nil+ +cc-hi+)
         (store-gp-dst ctx dst rd)))

      (:nargs
       (let ((rd (dst-gp-reg dst +reg-tmp0+)))
         (if (ir-func-needs-arg-save-p fn)
             (emit-ld-fp buf rd (cg-ctx-nargs-save-off ctx))
             (emit-mov-reg buf rd +reg-nargs+))
         (store-gp-dst ctx dst rd)))

      (:arg-dyn
       (let ((idx aux)
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (if (< idx 6)
             (emit-ld-fp buf rd (- (cg-ctx-arg-save-base ctx) (* 8 idx)))
             (emit-ld-fp buf rd (+ 16 (* 8 (- idx 6)))))
         (store-gp-dst ctx dst rd)))

      (:arg-dyn-idx
       ;; Load dynamic arg[idx] where idx = (first args) is unboxed :i64 (clobbers only tmp0/tmp1/rd)
       (let* ((ri (val-gp-reg ctx (first args) +reg-tmp1+))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (sl (asm-make-label buf))
              (gl (asm-make-label buf)))
         (emit-cmp-imm buf ri 6)
         (emit-b-cond buf +cc-ge+ sl)
         (emit-mov-imm buf +reg-tmp0+ (cg-ctx-arg-save-base ctx))
         (emit-add-reg buf +reg-tmp0+ +reg-fp+ +reg-tmp0+)
         (emit-sub-shifted buf +reg-tmp0+ +reg-tmp0+ ri 0 3)
         (emit-ldr-imm buf rd +reg-tmp0+ 0)
         (emit-b buf gl)
         (asm-bind-label buf sl)
         (emit-sub-imm buf +reg-tmp0+ ri 6)
         (emit-add-imm buf +reg-tmp1+ +reg-fp+ 16)
         (emit-ldr-reg-lsl3 buf rd +reg-tmp1+ +reg-tmp0+)
         (asm-bind-label buf gl)
         (store-gp-dst ctx dst rd)))

      (:rest-list
       ;; Build list from runtime args[aux .. nargs-1]
       (let* ((start-idx aux)
              (rd (dst-gp-reg dst +reg-tmp0+))
              (loop-lbl (asm-make-label buf))
              (done-lbl (asm-make-label buf))
              (reg-mask (fn-live-tagged-mask fn insn)))
         ;; Use x8 = list acc (init NIL), x9 = idx (init nargs)
         (emit-mov-reg buf 8 +reg-nil+)
         (emit-ld-fp buf 9 (cg-ctx-nargs-save-off ctx))
         (asm-bind-label buf loop-lbl)
         (emit-cmp-imm buf 9 start-idx)
         (emit-b-cond buf +cc-le+ done-lbl)
         (emit-sub-imm buf 9 9 1)
         ;; Load arg[x9] into x10
         (let ((stack-lbl (asm-make-label buf))
               (got-lbl (asm-make-label buf)))
           (emit-cmp-imm buf 9 6)
           (emit-b-cond buf +cc-ge+ stack-lbl)
           ;; Saved reg arg: [fp + arg-save-base - 8*x9]
           (emit-mov-imm buf +reg-tmp0+ (cg-ctx-arg-save-base ctx))
           (emit-add-reg buf +reg-tmp0+ +reg-fp+ +reg-tmp0+)
           (emit-sub-shifted buf +reg-tmp0+ +reg-tmp0+ 9 0 3) ; tmp0 = addr - 8*x9
           (emit-ldr-imm buf 10 +reg-tmp0+ 0)
           (emit-b buf got-lbl)
           (asm-bind-label buf stack-lbl)
           (emit-sub-imm buf +reg-tmp0+ 9 6)
           (emit-add-imm buf +reg-tmp1+ +reg-fp+ 16)
           (emit-ldr-reg-lsl3 buf 10 +reg-tmp1+ +reg-tmp0+)
           (asm-bind-label buf got-lbl))
         ;; Allocate cons(x10, x8) -> x8! Live tagged regs: callee-saved x19..x22 U x8 (bit 8) U x10 (bit 10)
         (emit-inline-alloc ctx 16 (logior (logand reg-mask #x00780000) (ash 1 8) (ash 1 10))
           (lambda (ptr)
             (emit-stp buf 10 8 ptr 0)
             (emit-add-imm buf 8 ptr +tag-cons+)))
         (emit-b buf loop-lbl)
         (asm-bind-label buf done-lbl)
         (emit-mov-reg buf rd 8)
         (store-gp-dst ctx dst rd)))

      (:key-lookup
       ;; Search args[aux .. nargs-1] in steps of 2 for keyword (first args); return val or UNBOUND
       (let* ((start-idx aux)
              (kw-r (val-gp-reg ctx (first args) 11))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (loop-lbl (asm-make-label buf))
              (found-lbl (asm-make-label buf))
              (not-found-lbl (asm-make-label buf)))
         (emit-mov-reg buf 11 kw-r)
         (emit-mov-imm buf 9 start-idx)
         (emit-ld-fp buf 12 (cg-ctx-nargs-save-off ctx))
         (asm-bind-label buf loop-lbl)
         (emit-add-imm buf +reg-tmp0+ 9 1)
         (emit-cmp-reg buf +reg-tmp0+ 12)
         (emit-b-cond buf +cc-ge+ not-found-lbl)
         ;; Load arg[x9] into x10
         (flet ((emit-load-dyn-arg (idx-reg dst-reg)
                  (let ((sl (asm-make-label buf)) (gl (asm-make-label buf)))
                    (emit-cmp-imm buf idx-reg 6)
                    (emit-b-cond buf +cc-ge+ sl)
                    (emit-mov-imm buf +reg-tmp0+ (cg-ctx-arg-save-base ctx))
                    (emit-add-reg buf +reg-tmp0+ +reg-fp+ +reg-tmp0+)
                    (emit-sub-shifted buf +reg-tmp0+ +reg-tmp0+ idx-reg 0 3)
                    (emit-ldr-imm buf dst-reg +reg-tmp0+ 0)
                    (emit-b buf gl)
                    (asm-bind-label buf sl)
                    (emit-sub-imm buf +reg-tmp0+ idx-reg 6)
                    (emit-add-imm buf +reg-tmp1+ +reg-fp+ 16)
                    (emit-ldr-reg-lsl3 buf dst-reg +reg-tmp1+ +reg-tmp0+)
                    (asm-bind-label buf gl))))
           (emit-load-dyn-arg 9 10)
           (emit-cmp-reg buf 10 11)
           (emit-b-cond buf +cc-eq+ found-lbl)
           (emit-add-imm buf 9 9 2)
           (emit-b buf loop-lbl)
           (asm-bind-label buf found-lbl)
           (emit-add-imm buf 9 9 1)
           (emit-load-dyn-arg 9 rd)
           (let ((end-lbl (asm-make-label buf)))
             (emit-b buf end-lbl)
             (asm-bind-label buf not-found-lbl)
             (emit-mov-imm buf rd +unbound+)
             (asm-bind-label buf end-lbl)))
         (store-gp-dst ctx dst rd)))

      ;; ---- Boxing / Unboxing & Conversions ----
      (:box-fixnum
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-lsl-imm buf rd ra 1)
         (store-gp-dst ctx dst rd)))
      (:unbox-fixnum
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-asr-imm buf rd ra 1)
         (store-gp-dst ctx dst rd)))
      (:box-f64
       (let ((da (val-fp-reg ctx (first args) +fp-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (mask (fn-live-tagged-mask fn insn)))
         (emit-inline-alloc ctx 16 mask
           (lambda (ptr)
             (emit-mov-imm buf +reg-tmp0+ (make-hdr +wt-double-float+ 0))
             (emit-str-imm buf +reg-tmp0+ ptr 0)
             (emit-str-d-imm buf da ptr 8)
             (emit-add-imm buf rd ptr +tag-other+)))
         (store-gp-dst ctx dst rd)))
      (:unbox-f64
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (dd (dst-fp-reg dst +fp-tmp0+)))
         ;; double-float is TAG_OTHER (+11), val at untagged +8 => [ra, #-3]
         (emit-ldur-d buf dd ra -3)
         (store-fp-dst ctx dst dd)))
      (:i64->f64
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (dd (dst-fp-reg dst +fp-tmp0+)))
         (emit-scvtf-d buf dd ra)
         (store-fp-dst ctx dst dd)))
      (:f64->i64
       (let ((da (val-fp-reg ctx (first args) +fp-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-fcvtzs-d buf rd da)
         (store-gp-dst ctx dst rd)))
      (:sfloat->dfloat
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (mask (fn-live-tagged-mask fn insn)))
         (emit-lsr-imm buf +reg-tmp0+ ra 32)
         (emit-fmov-w-to-s buf +fp-tmp0+ +reg-tmp0+)
         (emit-fcvt-s-to-d buf +fp-tmp0+ +fp-tmp0+)
         (emit-inline-alloc ctx 16 mask
           (lambda (ptr)
             (emit-mov-imm buf +reg-tmp0+ (make-hdr +wt-double-float+ 0))
             (emit-str-imm buf +reg-tmp0+ ptr 0)
             (emit-str-d-imm buf +fp-tmp0+ ptr 8)
             (emit-add-imm buf rd ptr +tag-other+)))
         (store-gp-dst ctx dst rd)))
      (:dfloat->sfloat
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldur-d buf +fp-tmp0+ ra -3)
         (emit-fcvt-d-to-s buf +fp-tmp0+ +fp-tmp0+)
         (emit-fmov-s-to-w buf rd +fp-tmp0+)
         (emit-lsl-imm buf rd rd 32)
         (emit-add-imm buf rd rd +subtag-sfloat+)
         (store-gp-dst ctx dst rd)))
      (:dfloat-bits
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldur buf rd ra -3)
         (emit-lsl-imm buf rd rd 1) ; note: low 63 bits as fixnum, or use raw-u64-ref
         (store-gp-dst ctx dst rd)))

      ;; ---- Unboxed i64 Arithmetic & Bitwise ----
      ((:iadd :isub :imul :idiv :iand :ior :ixor)
       (let* ((a (first args))
              (b (second args))
              (ra (val-gp-reg ctx a +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (b-imm (and (member op '(:iadd :isub))
                          (ir-val-const-p b) (integerp (ir-val-const-val b))
                          (<= 0 (ir-val-const-val b) 4095)
                          (ir-val-const-val b))))
         (if b-imm
             (ecase op
               (:iadd (emit-add-imm buf rd ra b-imm))
               (:isub (emit-sub-imm buf rd ra b-imm)))
             (let ((rb (val-gp-reg ctx b +reg-tmp1+)))
               (ecase op
                 (:iadd (emit-add-reg buf rd ra rb))
                 (:isub (emit-sub-reg buf rd ra rb))
                 (:imul (emit-mul buf rd ra rb))
                 (:idiv (emit-sdiv buf rd ra rb))
                 (:iand (emit-and-reg buf rd ra rb))
                 (:ior  (emit-orr-reg buf rd ra rb))
                 (:ixor (emit-eor-reg buf rd ra rb)))))
         (store-gp-dst ctx dst rd)))
      (:copy
       (let ((src (first args)))
         (if (member (ir-val-rep dst) '(:f64 :f32))
             (let ((da (val-fp-reg ctx src +fp-tmp0+))
                   (dd (dst-fp-reg dst +fp-tmp0+)))
               (emit-fmov-d buf dd da)
               (store-fp-dst ctx dst dd))
             (let ((ra (val-gp-reg ctx src +reg-tmp0+))
                   (rd (dst-gp-reg dst +reg-tmp0+)))
               (unless (= rd ra) (emit-mov-reg buf rd ra))
               (store-gp-dst ctx dst rd)))))
      (:irem
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         ;; rem = a - (a / b) * b
         (emit-sdiv buf +reg-tmp0+ ra rb)
         (emit-msub buf rd +reg-tmp0+ rb ra)
         (store-gp-dst ctx dst rd)))
      (:imod
       (let ((ra (val-gp-reg ctx (first args) 14))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (done-lbl (asm-make-label buf)))
         (when (= rb +reg-tmp0+)
           (emit-mov-reg buf +reg-tmp1+ rb)
           (setf rb +reg-tmp1+))
         (emit-sdiv buf +reg-tmp0+ ra rb)
         (emit-msub buf +reg-tmp0+ +reg-tmp0+ rb ra)
         (emit-cbz buf +reg-tmp0+ done-lbl)
         (emit-eor-reg buf 14 +reg-tmp0+ rb)
         (emit-tbz buf 14 63 done-lbl)
         (emit-add-reg buf +reg-tmp0+ +reg-tmp0+ rb)
         (asm-bind-label buf done-lbl)
         (unless (= rd +reg-tmp0+) (emit-mov-reg buf rd +reg-tmp0+))
         (store-gp-dst ctx dst rd)))
      (:iash
       (let ((ra (val-gp-reg ctx (first args) 14))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (neg-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-cmp-imm buf rb 0)
         (emit-b-cond buf +cc-lt+ neg-lbl)
         (emit-lsl-reg buf rd ra rb)
         (emit-b buf done-lbl)
         (asm-bind-label buf neg-lbl)
         (emit-neg buf +reg-tmp1+ rb)
         (emit-cmp-imm buf +reg-tmp1+ 63)
         (emit-mov-imm buf +reg-tmp0+ 63)
         (emit-csel buf +reg-tmp1+ +reg-tmp0+ +reg-tmp1+ +cc-gt+)
         (emit-asr-reg buf rd ra +reg-tmp1+)
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)))
      (:ineg
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-neg buf rd ra)
         (store-gp-dst ctx dst rd)))
      (:inot
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-mvn buf rd ra)
         (store-gp-dst ctx dst rd)))
      (:ishl-imm
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-lsl-imm buf rd ra aux)
         (store-gp-dst ctx dst rd)))
      (:ishr-imm
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-asr-imm buf rd ra aux)
         (store-gp-dst ctx dst rd)))
      (:fx-ash
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (neg-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-asr-imm buf +reg-tmp0+ ra 1)
         (emit-asr-imm buf +reg-tmp1+ rb 1)
         (emit-cmp-imm buf +reg-tmp1+ 0)
         (emit-b-cond buf +cc-lt+ neg-lbl)
         (emit-lsl-reg buf rd +reg-tmp0+ +reg-tmp1+)
         (emit-b buf done-lbl)
         (asm-bind-label buf neg-lbl)
         (emit-neg buf +reg-tmp1+ +reg-tmp1+)
         (emit-asr-reg buf rd +reg-tmp0+ +reg-tmp1+)
         (asm-bind-label buf done-lbl)
         (emit-lsl-imm buf rd rd 1)
         (store-gp-dst ctx dst rd)))

      (:icmp
       (let* ((a (first args)) (b (second args))
              (ra (val-gp-reg ctx a +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (b-imm (and (ir-val-const-p b) (integerp (ir-val-const-val b))
                          (<= 0 (ir-val-const-val b) 4095)
                          (ir-val-const-val b))))
         (if b-imm
             (emit-cmp-imm buf ra b-imm)
             (emit-cmp-reg buf ra (val-gp-reg ctx b +reg-tmp1+)))
         (emit-cset buf rd (cmp-op-to-arm64-cc aux))
         (store-gp-dst ctx dst rd)))
      (:icmp-bool
       (let* ((a (first args)) (b (second args))
              (ra (val-gp-reg ctx a +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (b-imm (and (ir-val-const-p b) (integerp (ir-val-const-val b))
                          (<= 0 (ir-val-const-val b) 4095)
                          (ir-val-const-val b))))
         (if b-imm
             (emit-cmp-imm buf ra b-imm)
             (emit-cmp-reg buf ra (val-gp-reg ctx b +reg-tmp1+)))
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ (cmp-op-to-arm64-cc aux))
         (store-gp-dst ctx dst rd)))

      ;; ---- Unboxed f64 Floating-Point Ops ----
      ((:fadd :fsub :fmul :fdiv)
       (let ((da (val-fp-reg ctx (first args) +fp-tmp0+))
             (db (val-fp-reg ctx (second args) +fp-tmp1+))
             (dd (dst-fp-reg dst +fp-tmp0+)))
         (ecase op
           (:fadd (emit-fadd-d buf dd da db))
           (:fsub (emit-fsub-d buf dd da db))
           (:fmul (emit-fmul-d buf dd da db))
           (:fdiv (emit-fdiv-d buf dd da db)))
         (store-fp-dst ctx dst dd)))
      ((:fmadd :fmsub)
       (let* ((va (first args)) (vb (second args)) (vc (third args))
              (a-fp (and (ir-val-loc va) (eq (first (ir-val-loc va)) :fp)))
              (b-fp (and (ir-val-loc vb) (eq (first (ir-val-loc vb)) :fp)))
              (c-fp (and (ir-val-loc vc) (eq (first (ir-val-loc vc)) :fp)))
              (dd (dst-fp-reg dst +fp-tmp0+))
              (da nil) (db nil) (dc nil) (saved-d0 nil))
         (cond
           ((and (not a-fp) (not b-fp) (not c-fp))
            ;; All 3 spilled: temporarily save d0 on stack
            (emit-sub-sp buf 16)
            (emit-str-d-imm buf 0 +reg-sp+ 0)
            (setf saved-d0 t)
            (setf da (val-fp-reg ctx va +fp-tmp0+)
                  db (val-fp-reg ctx vb +fp-tmp1+)
                  dc (val-fp-reg ctx vc 0)))
           ((not a-fp)
            (setf da (val-fp-reg ctx va +fp-tmp0+)
                  db (val-fp-reg ctx vb +fp-tmp1+)
                  dc (val-fp-reg ctx vc +fp-tmp1+)))
           ((not b-fp)
            (setf da (val-fp-reg ctx va +fp-tmp0+)
                  db (val-fp-reg ctx vb +fp-tmp0+)
                  dc (val-fp-reg ctx vc +fp-tmp1+)))
           (t
            (setf da (val-fp-reg ctx va +fp-tmp0+)
                  db (val-fp-reg ctx vb +fp-tmp1+)
                  dc (val-fp-reg ctx vc +fp-tmp0+))))
         (if (eq op :fmadd)
             (emit-fmadd-d buf dd da db dc)
             (emit-fmsub-d buf dd da db dc))
         (when saved-d0
           (when (= dd 0) (emit-fmov-d buf +fp-tmp0+ 0) (setf dd +fp-tmp0+))
           (emit-ldr-d-imm buf 0 +reg-sp+ 0)
           (emit-add-sp buf 16))
         (store-fp-dst ctx dst dd)))
      ((:fneg :fabs :fsqrt)
       (let ((da (val-fp-reg ctx (first args) +fp-tmp0+))
             (dd (dst-fp-reg dst +fp-tmp0+)))
         (ecase op
           (:fneg  (emit-fneg-d buf dd da))
           (:fabs  (emit-fabs-d buf dd da))
           (:fsqrt (emit-fsqrt-d buf dd da)))
         (store-fp-dst ctx dst dd)))
      ((:fsin :fcos)
       (let ((da (val-fp-reg ctx (first args) 0))
             (rt-idx (if (eq op :fsin) +rt-math-sin+ +rt-math-cos+)))
         (emit-fmov-d buf 0 da)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-rt-table+)
         (emit-ldr-imm buf +reg-tmp0+ +reg-tmp0+ (* 8 rt-idx))
         (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-call-c-tramp+)
         (emit-blr buf +reg-tmp1+)
         (store-fp-dst ctx dst 0)))
      (:fcmp-bool
       (let ((da (val-fp-reg ctx (first args) +fp-tmp0+))
             (db (val-fp-reg ctx (second args) +fp-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-fcmp-d buf da db)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ (cmp-op-to-arm64-cc aux t))
         (store-gp-dst ctx dst rd)))
      (:df-cmp
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (lt-lbl (asm-make-label buf))
             (gt-lbl (asm-make-label buf))
             (eq-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-ldur-d buf +fp-tmp0+ ra -3)
         (emit-ldur-d buf +fp-tmp1+ rb -3)
         (emit-fcmp-d buf +fp-tmp0+ +fp-tmp1+)
         (emit-b-cond buf +cc-mi+ lt-lbl)
         (emit-b-cond buf +cc-gt+ gt-lbl)
         (emit-b-cond buf +cc-eq+ eq-lbl)
         (emit-mov-imm buf rd (box-fixnum 2)) ; NaN
         (emit-b buf done-lbl)
         (asm-bind-label buf lt-lbl)
         (emit-mov-imm buf rd (box-fixnum -1))
         (emit-b buf done-lbl)
         (asm-bind-label buf gt-lbl)
         (emit-mov-imm buf rd (box-fixnum 1))
         (emit-b buf done-lbl)
         (asm-bind-label buf eq-lbl)
         (emit-mov-imm buf rd (box-fixnum 0))
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)))

      ;; ---- Fast-Path Generic Arithmetic (Inline Fixnum Fast Path + Cold CL Slow Path!) ----
      ((:add-generic :sub-generic)
       (let* ((a (first args)) (b (second args))
              (ra (val-gp-reg ctx a 14))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (slow-lbl (asm-make-label buf))
              (done-lbl (asm-make-label buf))
              (sym (if (eq op :add-generic) 'cl:+ 'cl:-))
              (b-const (and (ir-val-const-p b) (integerp (ir-val-const-val b))
                            (<= 0 (* 2 (ir-val-const-val b)) 4095)
                            (* 2 (ir-val-const-val b)))))
          (let ((big-fn (> (length (ir-func-blocks fn)) 64)))
            (if b-const
                ;; Immediate fixnum fast path: only test ra bit 0, then ADDS/SUBS imm!
                (let ((out (if (= rd ra) +reg-tmp0+ rd)))
                  (if big-fn
                      (progn (emit-tst-imm buf ra 1) (emit-b-cond buf +cc-ne+ slow-lbl))
                      (emit-tbnz buf ra 0 slow-lbl))
                  (if (eq op :add-generic)
                      (emit-adds-imm buf out ra b-const)
                      (emit-subs-imm buf out ra b-const))
                  (emit-b-cond buf +cc-vs+ slow-lbl)
                  (unless (= out rd) (emit-mov-reg buf rd out)))
                ;; General two-register fast path (preserve ra & rb on overflow!)
                (let* ((rb (val-gp-reg ctx b +reg-tmp1+))
                       (out (if (or (= rd ra) (= rd rb)) +reg-tmp0+ rd)))
                  (emit-orr-reg buf +reg-tmp0+ ra rb)
                  (if big-fn
                      (progn (emit-tst-imm buf +reg-tmp0+ 1) (emit-b-cond buf +cc-ne+ slow-lbl))
                      (emit-tbnz buf +reg-tmp0+ 0 slow-lbl))
                  (if (eq op :add-generic)
                      (emit-adds-reg buf out ra rb)
                      (emit-subs-reg buf out ra rb))
                  (emit-b-cond buf +cc-vs+ slow-lbl)
                  (unless (= out rd) (emit-mov-reg buf rd out)))))
          (asm-bind-label buf done-lbl)
          (store-gp-dst ctx dst rd)
          (push (lambda ()
                  (asm-bind-label buf slow-lbl)
                  (emit-cold-stub-call ctx insn
                                       (lambda ()
                                         (if b-const
                                             (progn
                                               (emit-setup-call-args ctx (list a))
                                               (emit-mov-imm buf 1 b-const))
                                             (emit-setup-call-args ctx (list a b))))
                                       2 sym rd)
                  (emit-b buf done-lbl))
                (cg-ctx-cold-stubs ctx))))

       (:mul-generic
        (let* ((a (first args)) (b (second args))
               (ra (val-gp-reg ctx a 14))
               (rb (val-gp-reg ctx b +reg-tmp1+))
               (rd (dst-gp-reg dst +reg-tmp0+))
               (slow-lbl (asm-make-label buf))
               (done-lbl (asm-make-label buf)))
          ;; Fixnum fast path: unbox b (asr 1), multiply tagged a * unboxed b!
          ;; Overflow check: smulh == (prod >> 63)!
          (emit-orr-reg buf +reg-tmp0+ ra rb)
          (if (> (length (ir-func-blocks fn)) 64)
              (progn (emit-tst-imm buf +reg-tmp0+ 1) (emit-b-cond buf +cc-ne+ slow-lbl))
              (emit-tbnz buf +reg-tmp0+ 0 slow-lbl))
          (emit-asr-imm buf +reg-tmp1+ rb 1)
          (emit-mul buf +reg-tmp0+ ra +reg-tmp1+)
          (emit-smulh buf 14 ra +reg-tmp1+)
          (emit-asr-imm buf 15 +reg-tmp0+ 63)
          (emit-cmp-reg buf 14 15)
          (emit-b-cond buf +cc-ne+ slow-lbl)
          (unless (= rd +reg-tmp0+)
            (emit-mov-reg buf rd +reg-tmp0+))
          (asm-bind-label buf done-lbl)
          (store-gp-dst ctx dst rd)
          (push (lambda ()
                  (asm-bind-label buf slow-lbl)
                  (emit-cold-stub-call ctx insn
                                       (lambda () (emit-setup-call-args ctx (list a b)))
                                       2 'cl:* rd)
                  (emit-b buf done-lbl))
                (cg-ctx-cold-stubs ctx))))

       (:div-generic
        (emit-setup-call-args ctx args)
        (emit-mov-imm buf +reg-nargs+ 2)
        (emit-call-global-sym ctx 'cl:/)
        (store-gp-dst ctx dst 0))

       (:sqrt-generic
        (emit-setup-call-args ctx args)
        (emit-mov-imm buf +reg-nargs+ 1)
        (emit-call-global-sym ctx 'cl:sqrt)
        (store-gp-dst ctx dst 0))

       (:float-df-generic
        (let* ((a (first args))
               (ra (val-gp-reg ctx a 14))
               (dd (dst-fp-reg dst +fp-tmp0+))
               (slow-lbl (asm-make-label buf))
               (done-lbl (asm-make-label buf)))
          (if (> (length (ir-func-blocks fn)) 64)
              (progn (emit-tst-imm buf ra 1) (emit-b-cond buf +cc-ne+ slow-lbl))
              (emit-tbnz buf ra 0 slow-lbl))
          (emit-asr-imm buf +reg-tmp0+ ra 1)
          (emit-scvtf-d buf dd +reg-tmp0+)
          (asm-bind-label buf done-lbl)
          (store-fp-dst ctx dst dd)
          (push (lambda ()
                  (asm-bind-label buf slow-lbl)
                  (emit-setup-call-args ctx (list a))
                  (emit-load-const ctx 1 (ir-add-const fn 1.0d0))
                  (emit-mov-imm buf +reg-nargs+ 2)
                  (emit-call-global-sym ctx 'cl:float)
                  (emit-ldur-d buf dd 0 -3)
                  (emit-b buf done-lbl))
                (cg-ctx-cold-stubs ctx))))

       (:ash-imm-generic
        (let* ((a (first args))
               (sh aux)
               (ra (val-gp-reg ctx a 14))
               (rd (dst-gp-reg dst +reg-tmp0+))
               (slow-lbl (asm-make-label buf))
               (done-lbl (asm-make-label buf)))
          (if (> (length (ir-func-blocks fn)) 64)
              (progn (emit-tst-imm buf ra 1) (emit-b-cond buf +cc-ne+ slow-lbl))
              (emit-tbnz buf ra 0 slow-lbl))
          (if (< sh 0)
              (progn
                (emit-asr-imm buf +reg-tmp0+ ra (- sh))
                (emit-and-imm buf rd +reg-tmp0+ (lognot 1)))
              (progn
                (emit-lsl-imm buf +reg-tmp0+ ra sh)
                (emit-asr-imm buf +reg-tmp1+ +reg-tmp0+ sh)
                (emit-cmp-reg buf +reg-tmp1+ ra)
                (emit-b-cond buf +cc-ne+ slow-lbl)
                (unless (= rd +reg-tmp0+)
                  (emit-mov-reg buf rd +reg-tmp0+))))
          (asm-bind-label buf done-lbl)
          (store-gp-dst ctx dst rd)
          (push (lambda ()
                  (asm-bind-label buf slow-lbl)
                  (emit-cold-stub-call ctx insn
                                       (lambda ()
                                         (emit-setup-call-args ctx (list a))
                                         (emit-mov-imm buf 1 (box-fixnum sh)))
                                       2 'cl:ash rd)
                  (emit-b buf done-lbl))
                (cg-ctx-cold-stubs ctx))))

       (:ash-generic
        (let* ((a (first args)) (b (second args))
               (ra (val-gp-reg ctx a 14))
               (rb (val-gp-reg ctx b 15))
               (rd (dst-gp-reg dst +reg-tmp0+))
               (neg-lbl (asm-make-label buf))
               (slow-lbl (asm-make-label buf))
               (done-lbl (asm-make-label buf)))
          (emit-orr-reg buf +reg-tmp0+ ra rb)
          (emit-tst-imm buf +reg-tmp0+ 1)
          (emit-b-cond buf +cc-ne+ slow-lbl)
          ;; Unbox shift count into +reg-tmp1+; x15 is now free scratch!
          (emit-asr-imm buf +reg-tmp1+ rb 1)
          (emit-cmp-imm buf +reg-tmp1+ 0)
          (emit-b-cond buf +cc-lt+ neg-lbl)
          (emit-cmp-imm buf +reg-tmp1+ 62)
          (emit-b-cond buf +cc-gt+ slow-lbl)
          (emit-lsl-reg buf +reg-tmp0+ ra +reg-tmp1+)
          (emit-asr-reg buf 15 +reg-tmp0+ +reg-tmp1+)
          (emit-cmp-reg buf 15 ra)
          (emit-b-cond buf +cc-ne+ slow-lbl)
          (unless (= rd +reg-tmp0+)
            (emit-mov-reg buf rd +reg-tmp0+))
          (emit-b buf done-lbl)
          (asm-bind-label buf neg-lbl)
          (emit-neg buf +reg-tmp1+ +reg-tmp1+)
          (emit-cmp-imm buf +reg-tmp1+ 62)
          (emit-b-cond buf +cc-gt+ slow-lbl)
          (emit-asr-reg buf +reg-tmp0+ ra +reg-tmp1+)
          (emit-and-imm buf rd +reg-tmp0+ (lognot 1))
          (asm-bind-label buf done-lbl)
          (store-gp-dst ctx dst rd)
          (push (lambda ()
                  (asm-bind-label buf slow-lbl)
                  (emit-cold-stub-call ctx insn
                                       (lambda () (emit-setup-call-args ctx (list a b)))
                                       2 'cl:ash rd)
                  (emit-b buf done-lbl))
                (cg-ctx-cold-stubs ctx))))

       ((:logand-generic :logior-generic :logxor-generic)
        (let* ((a (first args)) (b (second args))
               (ra (val-gp-reg ctx a 14))
               (rb (val-gp-reg ctx b +reg-tmp1+))
               (rd (dst-gp-reg dst +reg-tmp0+))
               (slow-lbl (asm-make-label buf))
               (done-lbl (asm-make-label buf))
               (sym (ecase op
                      (:logand-generic 'cl-user::%logand2)
                      (:logior-generic 'cl-user::%logior2)
                      (:logxor-generic 'cl-user::%logxor2))))
          (emit-orr-reg buf +reg-tmp0+ ra rb)
          (if (> (length (ir-func-blocks fn)) 64)
              (progn (emit-tst-imm buf +reg-tmp0+ 1) (emit-b-cond buf +cc-ne+ slow-lbl))
              (emit-tbnz buf +reg-tmp0+ 0 slow-lbl))
          (ecase op
            (:logand-generic (emit-and-reg buf rd ra rb))
            (:logior-generic (emit-orr-reg buf rd ra rb))
            (:logxor-generic (emit-eor-reg buf rd ra rb)))
          (asm-bind-label buf done-lbl)
          (store-gp-dst ctx dst rd)
          (push (lambda ()
                  (asm-bind-label buf slow-lbl)
                  (emit-cold-stub-call ctx insn
                                       (lambda () (emit-setup-call-args ctx (list a b)))
                                       2 sym rd)
                  (emit-b buf done-lbl))
                (cg-ctx-cold-stubs ctx))))

       (:rem-generic
        (let* ((a (first args)) (b (second args))
               (ra (val-gp-reg ctx a 14))
               (rb (val-gp-reg ctx b +reg-tmp1+))
               (rd (dst-gp-reg dst +reg-tmp0+))
               (slow-lbl (asm-make-label buf))
               (done-lbl (asm-make-label buf)))
          (emit-orr-reg buf +reg-tmp0+ ra rb)
          (if (> (length (ir-func-blocks fn)) 64)
              (progn (emit-tst-imm buf +reg-tmp0+ 1) (emit-b-cond buf +cc-ne+ slow-lbl)
                     (emit-cmp-imm buf rb 0) (emit-b-cond buf +cc-eq+ slow-lbl))
              (progn (emit-tbnz buf +reg-tmp0+ 0 slow-lbl)
                     (emit-cbz buf rb slow-lbl)))
          (emit-asr-imm buf +reg-tmp0+ ra 1)
          (emit-asr-imm buf +reg-tmp1+ rb 1)
          (emit-sdiv buf 14 +reg-tmp0+ +reg-tmp1+)
          (emit-msub buf +reg-tmp0+ 14 +reg-tmp1+ +reg-tmp0+)
          (emit-lsl-imm buf rd +reg-tmp0+ 1)
          (asm-bind-label buf done-lbl)
          (store-gp-dst ctx dst rd)
          (push (lambda ()
                  (asm-bind-label buf slow-lbl)
                  (emit-setup-call-args ctx (list a b))
                  (emit-mov-imm buf +reg-nargs+ 2)
                  (emit-call-global-sym ctx 'cl:rem)
                  (emit-mov-reg buf rd 0)
                  (emit-b buf done-lbl))
                (cg-ctx-cold-stubs ctx))))

       (:gc-count
        (let ((rd (dst-gp-reg dst +reg-tmp0+)))
          (emit-ldr-imm buf rd +reg-thread+ +th-gc-count+)
          (emit-lsl-imm buf rd rd 1)
          (store-gp-dst ctx dst rd)))

       (:obj-bits
        (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
          (emit-lsr-imm buf +reg-tmp1+ ra 3)
          (emit-eor-reg buf rd ra +reg-tmp1+)
          (emit-and-imm buf rd rd (lognot 1))
          (store-gp-dst ctx dst rd)))

       (:cmp-generic
        (let* ((a (first args)) (b (second args))
               (ra (val-gp-reg ctx a 14))
               (rb (val-gp-reg ctx b +reg-tmp1+))
               (rd (dst-gp-reg dst +reg-tmp0+))
               (slow-lbl (asm-make-label buf))
               (done-lbl (asm-make-label buf))
               (sym (ecase aux
                      (:< 'cl:<) (:<= 'cl:<=) (:> 'cl:>) (:>= 'cl:>=) (:= 'cl:=) (:/= 'cl:/=))))
          (emit-orr-reg buf +reg-tmp0+ ra rb)
          (if (> (length (ir-func-blocks fn)) 64)
              (progn (emit-tst-imm buf +reg-tmp0+ 1) (emit-b-cond buf +cc-ne+ slow-lbl))
              (emit-tbnz buf +reg-tmp0+ 0 slow-lbl))
         (emit-cmp-reg buf ra rb)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ (cmp-op-to-arm64-cc aux))
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)
         (push (lambda ()
                 (asm-bind-label buf slow-lbl)
                 (emit-cold-stub-call ctx insn
                                      (lambda () (emit-setup-call-args ctx (list a b)))
                                      2 sym rd)
                 (emit-b buf done-lbl))
               (cg-ctx-cold-stubs ctx))))

      ;; ---- Predicates & Tags ----
      (:eq
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-cmp-reg buf ra rb)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ +cc-eq+)
         (store-gp-dst ctx dst rd)))
      (:eq-imm
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-cmp-imm buf ra aux)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ +cc-eq+)
         (store-gp-dst ctx dst rd)))
      (:nullp
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-cmp-reg buf ra +reg-nil+)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ +cc-eq+)
         (store-gp-dst ctx dst rd)))
      (:tag-of
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf rd ra 15)
         (emit-lsl-imm buf rd rd 1)
         (store-gp-dst ctx dst rd)))
      (:fixnump
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf +reg-tmp0+ ra 1)
         (emit-cmp-imm buf +reg-tmp0+ 0)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ +cc-eq+)
         (store-gp-dst ctx dst rd)))
      (:listp
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf +reg-tmp0+ ra 15)
         (emit-cmp-imm buf +reg-tmp0+ +tag-cons+)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ +cc-eq+)
         (store-gp-dst ctx dst rd)))
      (:consp
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (no-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-cmp-reg buf ra +reg-nil+)
         (emit-b-cond buf +cc-eq+ no-lbl)
         (emit-and-imm buf +reg-tmp0+ ra 15)
         (emit-cmp-imm buf +reg-tmp0+ +tag-cons+)
         (emit-b-cond buf +cc-ne+ no-lbl)
         (emit-ldr-imm buf rd +reg-thread+ +th-t+)
         (emit-b buf done-lbl)
         (asm-bind-label buf no-lbl)
         (emit-mov-reg buf rd +reg-nil+)
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)))
      (:symbolp
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (yes-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-cmp-reg buf ra +reg-nil+)
         (emit-b-cond buf +cc-eq+ yes-lbl)
         (emit-and-imm buf +reg-tmp0+ ra 15)
         (emit-cmp-imm buf +reg-tmp0+ +tag-symbol+)
         (emit-b-cond buf +cc-eq+ yes-lbl)
         (emit-mov-reg buf rd +reg-nil+)
         (emit-b buf done-lbl)
         (asm-bind-label buf yes-lbl)
         (emit-ldr-imm buf rd +reg-thread+ +th-t+)
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)))
      ((:funcp :instancep :otherp)
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (tag (ecase op (:funcp +tag-func+) (:instancep +tag-instance+) (:otherp +tag-other+))))
         (emit-and-imm buf +reg-tmp0+ ra 15)
         (emit-cmp-imm buf +reg-tmp0+ tag)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ +cc-eq+)
         (store-gp-dst ctx dst rd)))
      (:subtag-eq
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf +reg-tmp0+ ra #xFF)
         (emit-cmp-imm buf +reg-tmp0+ aux)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-t+)
         (emit-csel buf rd +reg-tmp0+ +reg-nil+ +cc-eq+)
         (store-gp-dst ctx dst rd)))
      (:widetag-of
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-ldr-imm buf +reg-tmp0+ +reg-tmp0+ 0)
         (emit-lsr-imm buf +reg-tmp0+ +reg-tmp0+ 4)
         (emit-and-imm buf rd +reg-tmp0+ #xFF)
         (emit-lsl-imm buf rd rd 1)
         (store-gp-dst ctx dst rd)))
      (:hdr-data
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-ldr-imm buf +reg-tmp0+ +reg-tmp0+ 0)
         (emit-lsr-imm buf rd +reg-tmp0+ 12)
         (emit-lsl-imm buf rd rd 1)
         (store-gp-dst ctx dst rd)))

      ;; ---- Conses ----
      (:cons
       (let ((ra (val-gp-reg ctx (first args) 14))
             (rb (val-gp-reg ctx (second args) 15))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (mask (fn-live-tagged-mask fn insn))
             (slow-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         ;; Make sure ra/rb are included in mask if in scratch 14/15!
         (when (< ra 24) (setf mask (logior mask (ash 1 ra))))
         (when (< rb 24) (setf mask (logior mask (ash 1 rb))))
         ;; 4-instruction inline cons: since x28 & x25 are 16-byte aligned, x28+16 > x25 <=> x28 >= x25!
         (emit-cmp-reg buf +reg-alloc+ +reg-alloc-end+)
         (emit-b-cond buf +cc-hs+ slow-lbl)
         (asm-bind-label buf done-lbl)
         (emit-stp-post buf ra rb +reg-alloc+ 16)
         (emit-sub-imm buf rd +reg-alloc+ (- 16 +tag-cons+))
         (push (lambda ()
                 (asm-bind-label buf slow-lbl)
                 (emit-mov-imm buf +reg-tmp1+ (logior (ash (logand mask #xFFFFFFFF) 32) 16))
                 (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-gc-tramp+)
                 (emit-blr buf +reg-tmp0+)
                 ;; Trampoline returns raw ptr in x16 (already bumped x28); rewind x28=x16 for stp-post
                 (emit-mov-reg buf +reg-alloc+ +reg-tmp0+)
                 (emit-b buf done-lbl))
               (cg-ctx-cold-stubs ctx))
         (store-gp-dst ctx dst rd)))
      (:car
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldur buf rd ra -3) ; Works for BOTH cons AND NIL with zero branch!
         (store-gp-dst ctx dst rd)))
      (:cdr
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldur buf rd ra 5)  ; Works for BOTH cons AND NIL with zero branch!
         (store-gp-dst ctx dst rd)))
      (:rplaca
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+)))
         (emit-stur buf rb ra -3)))
      (:rplacd
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+)))
         (emit-stur buf rb ra 5)))

      ;; ---- Characters ----
      (:box-char
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-asr-imm buf rd ra 1)
         (emit-lsl-imm buf rd rd 8)
         (emit-add-imm buf rd rd +subtag-char+)
         (store-gp-dst ctx dst rd)))
      (:unbox-char
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-lsr-imm buf rd ra 8)
         (emit-lsl-imm buf rd rd 1)
         (store-gp-dst ctx dst rd)))

      ;; ---- Fast Specialized & Low-Level Array / Object Access ----
      (:vlen
       ;; Simple 1D vector is TAG_OTHER (+11); header is at [ra, #-11]; length = hdr >> 12 (unboxed :i64)
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldur buf rd ra -11)
         (emit-lsr-imm buf rd rd 12)
         (store-gp-dst ctx dst rd)))
      (:svref
       ;; (svref vec tagged-idx) -> untag vec, shift idx by 2 (since tagged idx = i*2, i*8 = tagged<<2!)
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 32))
             (emit-ldur buf rd ra (+ -3 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 2)
               (emit-ldur buf rd +reg-tmp0+ -3)))
         (store-gp-dst ctx dst rd)))
      (:svset
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rc (val-gp-reg ctx (third args) 14)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 32))
             (emit-stur buf rc ra (+ -3 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 2)
               (emit-stur buf rc +reg-tmp0+ -3)))))
      (:svref-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 32))
             (emit-ldur buf rd ra (+ -3 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 3)
               (emit-ldur buf rd +reg-tmp0+ -3)))
         (store-gp-dst ctx dst rd)))
      (:svset-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rc (val-gp-reg ctx (third args) 14)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 32))
             (emit-stur buf rc ra (+ -3 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 3)
               (emit-stur buf rc +reg-tmp0+ -3)))))
      (:aref-f64-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (dd (dst-fp-reg dst +fp-tmp0+)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 32))
             (emit-ldur-d buf dd ra (+ -3 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 3)
               (emit-ldur-d buf dd +reg-tmp0+ -3)))
         (store-fp-dst ctx dst dd)))
      (:aset-f64-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (dc (val-fp-reg ctx (third args) +fp-tmp0+)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 32))
             (emit-stur-d buf dc ra (+ -3 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 3)
               (emit-stur-d buf dc +reg-tmp0+ -3)))))
      (:aref-i64-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 32))
             (emit-ldur buf rd ra (+ -3 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 3)
               (emit-ldur buf rd +reg-tmp0+ -3)))
         (store-gp-dst ctx dst rd)))
      (:aset-i64-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rc (val-gp-reg ctx (third args) 14)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 32))
             (emit-stur buf rc ra (+ -3 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 3)
               (emit-stur buf rc +reg-tmp0+ -3)))))
      (:aref-u8-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 258))
             (emit-ldurb buf rd ra (+ -3 (ir-val-const-val idx-v)))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-reg buf +reg-tmp0+ ra rb)
               (emit-ldurb buf rd +reg-tmp0+ -3)))
         (store-gp-dst ctx dst rd)))
      (:aset-u8-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rc (val-gp-reg ctx (third args) 14)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 258))
             (emit-sturb buf rc ra (+ -3 (ir-val-const-val idx-v)))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-reg buf +reg-tmp0+ ra rb)
               (emit-sturb buf rc +reg-tmp0+ -3)))))
      (:aref-i32-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 64))
             (emit-ldursw buf rd ra (+ -3 (* 4 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 2)
               (emit-ldursw buf rd +reg-tmp0+ -3)))
         (store-gp-dst ctx dst rd)))
      (:aset-i32-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rc (val-gp-reg ctx (third args) 14)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 64))
             (emit-stur-w buf rc ra (+ -3 (* 4 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 2)
               (emit-stur-w buf rc +reg-tmp0+ -3)))))
      (:aref-u32-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 64))
             (emit-ldur-w buf rd ra (+ -3 (* 4 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 2)
               (emit-ldur-w buf rd +reg-tmp0+ -3)))
         (store-gp-dst ctx dst rd)))
      (:aset-u32-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rc (val-gp-reg ctx (third args) 14)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 64))
             (emit-stur-w buf rc ra (+ -3 (* 4 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 2)
               (emit-stur-w buf rc +reg-tmp0+ -3)))))
      (:aref-bchar-raw
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 258))
             (emit-ldurb buf rd ra (+ -3 (ir-val-const-val idx-v)))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-reg buf +reg-tmp0+ ra rb)
               (emit-ldurb buf rd +reg-tmp0+ -3)))
         (emit-lsl-imm buf rd rd 8)
         (emit-add-imm buf rd rd +subtag-char+)
         (store-gp-dst ctx dst rd)))
      (:aref-f32
       ;; (aref-f32 vec tagged-idx) -> immediate single-float ((bits << 32) + +subtag-sfloat+)
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-add-shifted buf +reg-tmp0+ ra rb 0 1) ; tagged-idx = 2*i => <<1 = 4*i
         (emit-ldur-w buf rd +reg-tmp0+ -3)
         (emit-lsl-imm buf rd rd 32)
         (emit-add-imm buf rd rd +subtag-sfloat+)
         (store-gp-dst ctx dst rd)))
      (:aset-f32
       ;; (aset-f32 vec tagged-idx sfloat-val)
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rc (val-gp-reg ctx (third args) 14)))
         (emit-add-shifted buf +reg-tmp0+ ra rb 0 1)
         (emit-lsr-imm buf +reg-tmp1+ rc 32)
         (emit-stur-w buf +reg-tmp1+ +reg-tmp0+ -3)))

      (:checked-char
       (let* ((string (val-gp-reg ctx (first args) 14))
              (index (val-gp-reg ctx (second args) 15))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (base-string (asm-make-label buf))
              (box (asm-make-label buf))
              (slow (asm-make-label buf))
              (done (asm-make-label buf)))
         (emit-and-imm buf +reg-tmp0+ string +tag-mask+)
         (emit-cmp-imm buf +reg-tmp0+ +tag-other+)
         (emit-b-cond buf +cc-ne+ slow)
         (emit-tst-imm buf index +fixnum-mask+)
         (emit-b-cond buf +cc-ne+ slow)
         (emit-ldur buf +reg-tmp1+ string (- +tag-other+))
         ;; Both simple string headers give the tagged length when shifted by 11.
         (emit-lsr-imm buf +reg-tmp0+ +reg-tmp1+ 11)
         (emit-cmp-reg buf index +reg-tmp0+)
         (emit-b-cond buf +cc-hs+ slow)
         (emit-and-imm buf +reg-tmp1+ +reg-tmp1+ #xFFF)
         (emit-cmp-imm buf +reg-tmp1+ (make-hdr +wt-simple-base-string+ 0))
         (emit-b-cond buf +cc-eq+ base-string)
         (emit-cmp-imm buf +reg-tmp1+ (make-hdr +wt-simple-string+ 0))
         (emit-b-cond buf +cc-ne+ slow)
         (emit-add-shifted buf +reg-tmp1+ string index 0 1)
         (emit-ldur-w buf rd +reg-tmp1+ (- 8 +tag-other+))
         (emit-b buf box)
         (asm-bind-label buf base-string)
         (emit-add-shifted buf +reg-tmp1+ string index 2 1)
         (emit-ldurb buf rd +reg-tmp1+ (- 8 +tag-other+))
         (asm-bind-label buf box)
         (emit-lsl-imm buf rd rd 8)
         (emit-add-imm buf rd rd +subtag-char+)
         (asm-bind-label buf done)
         (store-gp-dst ctx dst rd)
         (push (lambda ()
                 (asm-bind-label buf slow)
                 (emit-cold-stub-call ctx insn (lambda () (emit-setup-call-args ctx args)) 2 aux rd)
                 (emit-b buf done))
               (cg-ctx-cold-stubs ctx))))

      (:aref-generic
       (let* ((a (first args)) (b (second args))
              (ra (val-gp-reg ctx a 14))
              (rb (val-gp-reg ctx b 15))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (sv-lbl (asm-make-label buf))
              (dispatch-lbl (asm-make-label buf))
              (u8-lbl (asm-make-label buf))
              (u32-lbl (asm-make-label buf))
              (i64-lbl (asm-make-label buf))
              (slow-lbl (asm-make-label buf))
              (done-lbl (asm-make-label buf)))
         ;; Fast path: TAG_OTHER (+11) + fixnum index -> SV / U8 / U32 / I64 / BSTRING (direct or 1D non-displaced WT_ARRAY_HEADER)
         (emit-and-imm buf +reg-tmp0+ ra 15)
         (emit-cmp-imm buf +reg-tmp0+ +tag-other+)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-tst-imm buf rb 1)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-mov-reg buf +reg-tmp0+ ra)
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ -11)
         (emit-and-imm buf +reg-tmp1+ +reg-tmp1+ #xFFF)
         (emit-cmp-imm buf +reg-tmp1+ #x08D)
         (emit-b-cond buf +cc-eq+ sv-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x14D)
         (emit-b-cond buf +cc-ne+ dispatch-lbl)
         ;; Unwrap 1D non-displaced WT_ARRAY_HEADER
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ -11)
         (emit-sub-imm buf +reg-tmp1+ +reg-tmp1+ 1 1) ; hdr - #x1000
         (emit-cmp-imm buf +reg-tmp1+ #x14D)          ; rank==1 && wt==20 && tag==#xD?
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ 21)     ; slot 3: displaced-to
         (emit-cmp-reg buf +reg-tmp1+ +reg-nil+)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp0+ +reg-tmp0+ -3)     ; slot 0: backing simple vector
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ -11)
         (emit-and-imm buf +reg-tmp1+ +reg-tmp1+ #xFFF)
         (emit-cmp-imm buf +reg-tmp1+ #x08D)
         (emit-b-cond buf +cc-eq+ sv-lbl)
         (asm-bind-label buf dispatch-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x13D)          ; WT_VEC_U8
         (emit-b-cond buf +cc-eq+ u8-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x11D)          ; WT_VEC_U32
         (emit-b-cond buf +cc-eq+ u32-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x0ED)          ; WT_VEC_I64
         (emit-b-cond buf +cc-eq+ i64-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x09D)          ; WT_SIMPLE_BSTRING
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 2 1)
         (emit-ldurb buf rd +reg-tmp0+ -3)
         (emit-lsl-imm buf rd rd 8)
         (emit-add-imm buf rd rd +subtag-char+)
         (emit-b buf done-lbl)
         (asm-bind-label buf u8-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 2 1)
         (emit-ldurb buf rd +reg-tmp0+ -3)
         (emit-lsl-imm buf rd rd 1)
         (emit-b buf done-lbl)
         (asm-bind-label buf u32-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 1)
         (emit-ldur-w buf rd +reg-tmp0+ -3)
         (emit-lsl-imm buf rd rd 1)
         (emit-b buf done-lbl)
         (asm-bind-label buf i64-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 2)
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ -3)
         (emit-adds-reg buf +reg-tmp1+ +reg-tmp1+ +reg-tmp1+)
         (emit-b-cond buf +cc-vs+ slow-lbl)
         (unless (= rd +reg-tmp1+) (emit-mov-reg buf rd +reg-tmp1+))
         (emit-b buf done-lbl)
         (asm-bind-label buf sv-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 2)
         (emit-ldur buf rd +reg-tmp0+ -3)
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)
         (push (lambda ()
                 (asm-bind-label buf slow-lbl)
                 (emit-cold-stub-call ctx insn
                                      (lambda () (emit-setup-call-args ctx (list a b)))
                                      2 'cl:aref rd)
                 (emit-b buf done-lbl))
               (cg-ctx-cold-stubs ctx))))
      (:aset-generic
       (let* ((a (first args)) (b (second args)) (c (third args))
              (ra (val-gp-reg ctx a 14))
              (rb (val-gp-reg ctx b 15))
              (sv-lbl (asm-make-label buf))
              (dispatch-lbl (asm-make-label buf))
              (f64-lbl (asm-make-label buf))
              (i64-lbl (asm-make-label buf))
              (u8-lbl (asm-make-label buf))
              (u32-lbl (asm-make-label buf))
              (slow-lbl (asm-make-label buf))
              (done-lbl (asm-make-label buf)))
         (emit-and-imm buf +reg-tmp0+ ra 15)
         (emit-cmp-imm buf +reg-tmp0+ +tag-other+)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-tst-imm buf rb 1)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-mov-reg buf +reg-tmp0+ ra)
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ -11)
         (emit-and-imm buf +reg-tmp1+ +reg-tmp1+ #xFFF)
         (emit-cmp-imm buf +reg-tmp1+ #x08D)
         (emit-b-cond buf +cc-eq+ sv-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x14D)
         (emit-b-cond buf +cc-ne+ dispatch-lbl)
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ -11)
         (emit-sub-imm buf +reg-tmp1+ +reg-tmp1+ 1 1)
         (emit-cmp-imm buf +reg-tmp1+ #x14D)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ 21)
         (emit-cmp-reg buf +reg-tmp1+ +reg-nil+)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp0+ +reg-tmp0+ -3)
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ -11)
         (emit-and-imm buf +reg-tmp1+ +reg-tmp1+ #xFFF)
         (emit-cmp-imm buf +reg-tmp1+ #x08D)
         (emit-b-cond buf +cc-eq+ sv-lbl)
         (asm-bind-label buf dispatch-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x0CD)          ; WT_VEC_F64
         (emit-b-cond buf +cc-eq+ f64-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x0ED)          ; WT_VEC_I64
         (emit-b-cond buf +cc-eq+ i64-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x13D)          ; WT_VEC_U8
         (emit-b-cond buf +cc-eq+ u8-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x11D)          ; WT_VEC_U32
         (emit-b-cond buf +cc-eq+ u32-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x09D)          ; WT_SIMPLE_BSTRING
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 2 1)
         (let ((rc (val-gp-reg ctx c +reg-tmp1+)))
           (emit-sub-imm buf +reg-tmp1+ rc +subtag-char+)
           (emit-tst-imm buf +reg-tmp1+ #xFF)
           (emit-b-cond buf +cc-ne+ slow-lbl)
           (emit-lsr-imm buf +reg-tmp1+ +reg-tmp1+ 8)
           (emit-sturb buf +reg-tmp1+ +reg-tmp0+ -3))
         (emit-b buf done-lbl)
         (asm-bind-label buf f64-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 2)
         (let ((rc (val-gp-reg ctx c +reg-tmp1+)))
           (emit-and-imm buf 15 rc 15)
           (emit-cmp-imm buf 15 +tag-other+)
           (emit-b-cond buf +cc-ne+ slow-lbl)
           (emit-ldur buf 15 rc -11)
           (emit-and-imm buf 15 15 #xFFF)
           (emit-cmp-imm buf 15 #x04D)
           (emit-b-cond buf +cc-ne+ slow-lbl)
           (emit-ldur-d buf +fp-tmp0+ rc -3)
           (emit-stur-d buf +fp-tmp0+ +reg-tmp0+ -3))
         (emit-b buf done-lbl)
         (asm-bind-label buf i64-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 2)
         (let ((rc (val-gp-reg ctx c +reg-tmp1+)))
           (emit-tst-imm buf rc 1)
           (emit-b-cond buf +cc-ne+ slow-lbl)
           (emit-asr-imm buf +reg-tmp1+ rc 1)
           (emit-stur buf +reg-tmp1+ +reg-tmp0+ -3))
         (emit-b buf done-lbl)
         (asm-bind-label buf u8-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 2 1)
         (let ((rc (val-gp-reg ctx c +reg-tmp1+)))
           (emit-tst-imm buf rc 1)
           (emit-b-cond buf +cc-ne+ slow-lbl)
           (emit-asr-imm buf +reg-tmp1+ rc 1)
           (emit-sturb buf +reg-tmp1+ +reg-tmp0+ -3))
         (emit-b buf done-lbl)
         (asm-bind-label buf u32-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 1)
         (let ((rc (val-gp-reg ctx c +reg-tmp1+)))
           (emit-tst-imm buf rc 1)
           (emit-b-cond buf +cc-ne+ slow-lbl)
           (emit-asr-imm buf +reg-tmp1+ rc 1)
           (emit-stur-w buf +reg-tmp1+ +reg-tmp0+ -3))
         (emit-b buf done-lbl)
         (asm-bind-label buf sv-lbl)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 2)
         (let ((rc (val-gp-reg ctx c +reg-tmp1+)))
           (emit-stur buf rc +reg-tmp0+ -3))
         (asm-bind-label buf done-lbl)
         (push (lambda ()
                 (asm-bind-label buf slow-lbl)
                 (emit-cold-stub-call ctx insn
                                      (lambda () (emit-setup-call-args ctx (list a b c)))
                                      3 'col::%aset-slow nil)
                 (emit-b buf done-lbl))
               (cg-ctx-cold-stubs ctx))))
      (:length-generic
       (let* ((a (first args))
              (ra (val-gp-reg ctx a 14))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (simple-lbl (asm-make-label buf))
              (hdr-done-lbl (asm-make-label buf))
              (slow-lbl (asm-make-label buf))
              (done-lbl (asm-make-label buf)))
         (emit-and-imm buf +reg-tmp0+ ra 15)
         (emit-cmp-imm buf +reg-tmp0+ +tag-other+)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp0+ ra -11)
         (emit-lsr-imm buf +reg-tmp1+ +reg-tmp0+ 4)
         (emit-and-imm buf +reg-tmp1+ +reg-tmp1+ #xFF)
         (emit-sub-imm buf +reg-tmp1+ +reg-tmp1+ 8)
         (emit-cmp-imm buf +reg-tmp1+ 11)             ; 8 <= wt <= 19?
         (emit-b-cond buf +cc-ls+ simple-lbl)
         (emit-sub-imm buf +reg-tmp0+ +reg-tmp0+ 1 1) ; hdr - #x1000
         (emit-cmp-imm buf +reg-tmp0+ #x14D)          ; rank==1 && wt==20?
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp1+ ra 5)              ; slot 1: fill-pointer
         (emit-cmp-reg buf +reg-tmp1+ +reg-nil+)
         (emit-b-cond buf +cc-ne+ hdr-done-lbl)
         (emit-ldur buf +reg-tmp1+ ra 37)             ; slot 5: dim[0]
         (asm-bind-label buf hdr-done-lbl)
         (emit-mov-reg buf rd +reg-tmp1+)
         (emit-b buf done-lbl)
         (asm-bind-label buf simple-lbl)
         (emit-lsr-imm buf rd +reg-tmp0+ 12)
         (emit-lsl-imm buf rd rd 1)
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)
         (push (lambda ()
                 (asm-bind-label buf slow-lbl)
                 (emit-cold-stub-call ctx insn
                                      (lambda () (emit-setup-call-args ctx (list a)))
                                      1 'cl:length rd)
                 (emit-b buf done-lbl))
               (cg-ctx-cold-stubs ctx))))
      (:vector-push-extend
       (let* ((a (first args)) (b (second args))
              (ra (val-gp-reg ctx a 14))
              (rb (val-gp-reg ctx b 15))
              (rd (when dst (dst-gp-reg dst +reg-tmp0+)))
              (sv-lbl (asm-make-label buf))
              (u32-lbl (asm-make-label buf))
              (u8-lbl (asm-make-label buf))
              (slow-lbl (asm-make-label buf))
              (done-lbl (asm-make-label buf)))
         ;; Fast path: 1D non-displaced WT_ARRAY_HEADER with fixnum fp < cap
         (emit-and-imm buf +reg-tmp0+ rb 15)
         (emit-cmp-imm buf +reg-tmp0+ +tag-other+)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp0+ rb -11)
         (emit-sub-imm buf +reg-tmp0+ +reg-tmp0+ 1 1) ; hdr - #x1000
         (emit-cmp-imm buf +reg-tmp0+ #x14D)          ; rank==1 && wt==20?
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp0+ rb 21)             ; slot 3: displaced-to
         (emit-cmp-reg buf +reg-tmp0+ +reg-nil+)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp0+ rb 5)              ; slot 1: fill-pointer
         (emit-tst-imm buf +reg-tmp0+ 1)              ; non-nil fixnum?
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp1+ rb 37)             ; slot 5: capacity dim[0]
         (emit-cmp-reg buf +reg-tmp0+ +reg-tmp1+)
         (emit-b-cond buf +cc-ge+ slow-lbl)
         ;; Load backing data vector & dispatch on widetag
         (emit-ldur buf +reg-tmp0+ rb -3)             ; slot 0: data
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ -11)
         (emit-and-imm buf +reg-tmp1+ +reg-tmp1+ #xFFF)
         (emit-cmp-imm buf +reg-tmp1+ #x08D)          ; WT_SIMPLE_VECTOR
         (emit-b-cond buf +cc-eq+ sv-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x11D)          ; WT_VEC_U32
         (emit-b-cond buf +cc-eq+ u32-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x13D)          ; WT_VEC_U8
         (emit-b-cond buf +cc-eq+ u8-lbl)
         (emit-cmp-imm buf +reg-tmp1+ #x09D)          ; WT_SIMPLE_BSTRING
         (emit-b-cond buf +cc-ne+ slow-lbl)
         ;; Base-string fast path
         (emit-sub-imm buf +reg-tmp1+ ra +subtag-char+)
         (emit-tst-imm buf +reg-tmp1+ #xFF)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp1+ rb 5)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ +reg-tmp1+ 2 1)
         (emit-lsr-imm buf +reg-tmp1+ ra 8)
         (emit-sturb buf +reg-tmp1+ +reg-tmp0+ -3)
         (emit-ldur buf +reg-tmp1+ rb 5)
         (emit-add-imm buf +reg-tmp0+ +reg-tmp1+ 2)
         (emit-stur buf +reg-tmp0+ rb 5)
         (when rd (emit-mov-reg buf rd +reg-tmp1+))
         (emit-b buf done-lbl)
         ;; U8 fast path
         (asm-bind-label buf u8-lbl)
         (emit-tst-imm buf ra 1)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp1+ rb 5)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ +reg-tmp1+ 2 1)
         (emit-asr-imm buf +reg-tmp1+ ra 1)
         (emit-sturb buf +reg-tmp1+ +reg-tmp0+ -3)
         (emit-ldur buf +reg-tmp1+ rb 5)
         (emit-add-imm buf +reg-tmp0+ +reg-tmp1+ 2)
         (emit-stur buf +reg-tmp0+ rb 5)
         (when rd (emit-mov-reg buf rd +reg-tmp1+))
         (emit-b buf done-lbl)
         ;; U32 fast path
         (asm-bind-label buf u32-lbl)
         (emit-tst-imm buf ra 1)
         (emit-b-cond buf +cc-ne+ slow-lbl)
         (emit-ldur buf +reg-tmp1+ rb 5)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ +reg-tmp1+ 0 1)
         (emit-asr-imm buf +reg-tmp1+ ra 1)
         (emit-stur-w buf +reg-tmp1+ +reg-tmp0+ -3)
         (emit-ldur buf +reg-tmp1+ rb 5)
         (emit-add-imm buf +reg-tmp0+ +reg-tmp1+ 2)
         (emit-stur buf +reg-tmp0+ rb 5)
         (when rd (emit-mov-reg buf rd +reg-tmp1+))
         (emit-b buf done-lbl)
         ;; Simple-vector fast path
         (asm-bind-label buf sv-lbl)
         (emit-ldur buf +reg-tmp1+ rb 5)
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ +reg-tmp1+ 0 2)
         (emit-stur buf ra +reg-tmp0+ -3)
         (emit-add-imm buf +reg-tmp0+ +reg-tmp1+ 2)
         (emit-stur buf +reg-tmp0+ rb 5)
         (when rd (emit-mov-reg buf rd +reg-tmp1+))
         (asm-bind-label buf done-lbl)
         (when dst (store-gp-dst ctx dst rd))
         (push (lambda ()
                 (asm-bind-label buf slow-lbl)
                 (emit-cold-stub-call ctx insn
                                      (lambda () (emit-setup-call-args ctx (list a b)))
                                      2 'col::%vpe2 rd)
                 (emit-b buf done-lbl))
               (cg-ctx-cold-stubs ctx))))

      ;; Low-level untagged memory access intrinsics (for core CL library!)
      (:obj-ref
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 2) ; tagged idx * 4 = unboxed idx * 8
         (emit-ldr-imm buf rd +reg-tmp0+ 8)
         (store-gp-dst ctx dst rd)))
      (:obj-set
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rc (val-gp-reg ctx (third args) 14)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 2)
         (emit-str-imm buf rc +reg-tmp0+ 8)))
      (:raw-u64-ref
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 2)
         (emit-ldr-imm buf rd +reg-tmp0+ 8)
         (emit-lsl-imm buf rd rd 1)
         (store-gp-dst ctx dst rd)))
      (:raw-u64-set
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rc (val-gp-reg ctx (third args) 14)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 2)
         (emit-asr-imm buf +reg-tmp1+ rc 1)
         (emit-str-imm buf +reg-tmp1+ +reg-tmp0+ 8)))
      (:raw-u8-ref
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-asr-imm buf +reg-tmp1+ rb 1)
         (emit-add-reg buf +reg-tmp0+ +reg-tmp0+ +reg-tmp1+)
         (emit-ldrb-imm buf rd +reg-tmp0+ 8)
         (emit-lsl-imm buf rd rd 1)
         (store-gp-dst ctx dst rd)))
      (:raw-u8-set
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rc (val-gp-reg ctx (third args) 14)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-asr-imm buf +reg-tmp1+ rb 1)
         (emit-add-reg buf +reg-tmp0+ +reg-tmp0+ +reg-tmp1+)
         (emit-asr-imm buf +reg-tmp1+ rc 1)
         (emit-strb-imm buf +reg-tmp1+ +reg-tmp0+ 8)))
      (:raw-u32-ref
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 1) ; tagged idx * 2 = unboxed idx * 4
         (emit-ldr-w-imm buf rd +reg-tmp0+ 8)
         (emit-lsl-imm buf rd rd 1)
         (store-gp-dst ctx dst rd)))
      (:raw-u32-set
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (rc (val-gp-reg ctx (third args) 14)))
         (emit-and-imm buf +reg-tmp0+ ra (lognot 15))
         (emit-add-shifted buf +reg-tmp0+ +reg-tmp0+ rb 0 1)
         (emit-asr-imm buf +reg-tmp1+ rc 1)
         (emit-str-w-imm buf +reg-tmp1+ +reg-tmp0+ 8)))

      ;; ---- Instances ----
      (:inst-layout
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         ;; TAG_INSTANCE = 9, layout at untagged +8 => [ra, #-1]
         (emit-ldur buf rd ra -1)
         (store-gp-dst ctx dst rd)))
      (:inst-ref
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         ;; slots[i] at untagged +16 + 8*i => ra - 9 + 16 + 4*tagged_idx = ra + 7 + (rb << 2)
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 31))
             (emit-ldur buf rd ra (+ 7 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 2)
               (emit-ldur buf rd +reg-tmp0+ 7)))
         (store-gp-dst ctx dst rd)))
      (:inst-set
       (let* ((idx-v (second args))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (rc (val-gp-reg ctx (third args) 14)))
         (if (and (ir-val-const-p idx-v) (integerp (ir-val-const-val idx-v))
                  (<= 0 (ir-val-const-val idx-v) 31))
             (emit-stur buf rc ra (+ 7 (* 8 (ir-val-const-val idx-v))))
             (let ((rb (val-gp-reg ctx idx-v +reg-tmp1+)))
               (emit-add-shifted buf +reg-tmp0+ ra rb 0 2)
               (emit-stur buf rc +reg-tmp0+ 7)))))

      ;; ---- Symbols (Handles BOTH regular TAG_SYMBOL +7 and static NIL!) ----
      ((:sym-val :checked-sym-val)
       (let* ((sym-v (first args))
              (sym-def (ir-val-def sym-v))
              (sym-def2 (if (and sym-def (eq (ir-insn-op sym-def) :copy))
                            (ir-val-def (first (ir-insn-args sym-def)))
                            sym-def))
              (non-nil-sym-p
                (and sym-def2 (eq (ir-insn-op sym-def2) :const-pool)
                     (let* ((idx (ir-insn-aux sym-def2))
                            (consts (ir-func-consts fn)))
                       (and (integerp idx) (< idx (length consts))
                            (symbolp (aref consts idx))
                            (not (null (aref consts idx)))))))
              (ra (val-gp-reg ctx sym-v +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (if non-nil-sym-p
             (emit-ldur buf rd ra 1) ; guaranteed TAG_SYMBOL (+7): ptr - 7 + 8 = ra + 1
             (let ((nil-lbl (asm-make-label buf))
                   (done-lbl (asm-make-label buf)))
               (emit-cmp-reg buf ra +reg-nil+)
               (emit-b-cond buf +cc-eq+ nil-lbl)
               (emit-ldur buf rd ra 1) ; ptr - 7 + 8 = ra + 1
               (emit-b buf done-lbl)
               (asm-bind-label buf nil-lbl)
               (emit-mov-reg buf rd +reg-nil+)
               (asm-bind-label buf done-lbl)))
         (when (eq op :checked-sym-val)
           (let ((unb-lbl (asm-make-label buf))
                 (resume (asm-make-label buf))
                 (sym-const-idx (ir-add-const fn aux)))
             (emit-cmp-imm buf rd +unbound+)
             (emit-b-cond buf +cc-eq+ unb-lbl)
             (push
              (lambda ()
                (asm-bind-label buf unb-lbl)
                (emit-cold-stub-call ctx insn
                                     (lambda () (emit-load-const ctx 0 sym-const-idx))
                                     1 'cl-user::%unbound-variable-error rd)
                (emit-b buf resume))
              (cg-ctx-cold-stubs ctx))
             (asm-bind-label buf resume)))
         (store-gp-dst ctx dst rd)))
      (:sym-set-val
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+)))
         (emit-stur buf rb ra 1)))
      (:sym-fn
       (let* ((sym-v (first args))
              (ra (val-gp-reg ctx sym-v +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldur buf rd ra 9) ; ptr - 7 + 16 = ra + 9
         (when aux
           (let ((unb-lbl (asm-make-label buf))
                 (err-idx (ir-add-const fn 'cl-user::%undefined-function-error))
                 (name-idx (ir-add-const fn aux)))
             (emit-cmp-imm buf rd +unbound+)
             (emit-b-cond buf +cc-eq+ unb-lbl)
             (push
              (lambda ()
                (asm-bind-label buf unb-lbl)
                (emit-load-const ctx 0 name-idx)
                (emit-mov-imm buf +reg-nargs+ 1)
                (emit-load-const ctx +reg-fn+ err-idx)
                (emit-ldur buf +reg-fn+ +reg-fn+ 9)
                (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)
                (emit-blr buf +reg-tmp0+))
              (cg-ctx-cold-stubs ctx))))
         (store-gp-dst ctx dst rd)))
      (:sym-set-fn
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+)))
         (emit-stur buf rb ra 9)))
      (:sym-setf-fn
       (let* ((sym-v (first args))
              (ra (val-gp-reg ctx sym-v +reg-tmp0+))
              (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldur buf rd ra 41) ; ptr - 7 + 48 = ra + 41
         (when aux
           (let ((unb-lbl (asm-make-label buf))
                 (err-idx (ir-add-const fn 'cl-user::%undefined-function-error))
                 (name-idx (ir-add-const fn aux)))
             (emit-cmp-imm buf rd +unbound+)
             (emit-b-cond buf +cc-eq+ unb-lbl)
             (push
              (lambda ()
                (asm-bind-label buf unb-lbl)
                (emit-load-const ctx 0 name-idx)
                (emit-mov-imm buf +reg-nargs+ 1)
                (emit-load-const ctx +reg-fn+ err-idx)
                (emit-ldur buf +reg-fn+ +reg-fn+ 9)
                (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)
                (emit-blr buf +reg-tmp0+))
              (cg-ctx-cold-stubs ctx))))
         (store-gp-dst ctx dst rd)))
      (:sym-set-setf-fn
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+)))
         (emit-stur buf rb ra 41)))
      (:sym-name
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (nil-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-cmp-reg buf ra +reg-nil+)
         (emit-b-cond buf +cc-eq+ nil-lbl)
         (emit-ldur buf rd ra 17) ; ptr - 7 + 24 = ra + 17
         (emit-b buf done-lbl)
         (asm-bind-label buf nil-lbl)
         (emit-ldur buf rd +reg-nil+ 29) ; static_nil[4] = nil_base + 32 => (nil_base|3) + 29!
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)))
      (:sym-pkg
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (nil-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-cmp-reg buf ra +reg-nil+)
         (emit-b-cond buf +cc-eq+ nil-lbl)
         (emit-ldur buf rd ra 25) ; ptr - 7 + 32 = ra + 25
         (emit-b buf done-lbl)
         (asm-bind-label buf nil-lbl)
         (emit-ldur buf rd +reg-nil+ 37) ; static_nil[5] = +40 => +37
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)))
      (:sym-set-pkg
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (nil-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-cmp-reg buf ra +reg-nil+)
         (emit-b-cond buf +cc-eq+ nil-lbl)
         (emit-stur buf rb ra 25)
         (emit-b buf done-lbl)
         (asm-bind-label buf nil-lbl)
         (emit-stur buf rb +reg-nil+ 37)
         (asm-bind-label buf done-lbl)))
      (:sym-plist
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (nil-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-cmp-reg buf ra +reg-nil+)
         (emit-b-cond buf +cc-eq+ nil-lbl)
         (emit-ldur buf rd ra 33) ; ptr - 7 + 40 = ra + 33
         (emit-b buf done-lbl)
         (asm-bind-label buf nil-lbl)
         (emit-ldur buf rd +reg-nil+ 45) ; static_nil[6] = +48 => +45
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)))
      (:sym-set-plist
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+))
             (nil-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-cmp-reg buf ra +reg-nil+)
         (emit-b-cond buf +cc-eq+ nil-lbl)
         (emit-stur buf rb ra 33)
         (emit-b buf done-lbl)
         (asm-bind-label buf nil-lbl)
         (emit-stur buf rb +reg-nil+ 45)
         (asm-bind-label buf done-lbl)))
      (:sym-flags
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldur buf rd ra 49) ; ptr - 7 + 56 = ra + 49
         (store-gp-dst ctx dst rd)))
      (:sym-set-flags
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+)))
         (emit-stur buf rb ra 49)))
      (:struct-layout
       ;; Fast leaf plist lookup for (get 'aux 'cl-user::%struct-layout) — ZERO calls, ZERO clobbers!
       (let* ((sym-idx (ir-add-const fn aux))
              (key-idx (ir-add-const fn 'cl-user::%struct-layout))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (save-r14 (= rd +reg-tmp0+))
              (key-reg (if save-r14 14 rd))
              (loop-lbl (asm-make-label buf))
              (found-lbl (asm-make-label buf))
              (not-found-lbl (asm-make-label buf))
              (done-lbl (asm-make-label buf)))
         (when save-r14
           (emit-sub-sp buf 16)
           (emit-str-imm buf 14 +reg-sp+ 0))
         (emit-load-const ctx key-reg key-idx)
         (emit-load-const ctx +reg-tmp0+ sym-idx)
         (emit-ldur buf +reg-tmp0+ +reg-tmp0+ 33) ; sym->plist
         (asm-bind-label buf loop-lbl)
         (emit-and-imm buf +reg-tmp1+ +reg-tmp0+ 15)
         (emit-cmp-imm buf +reg-tmp1+ +tag-cons+)
         (emit-b-cond buf +cc-ne+ not-found-lbl)
         (emit-ldur buf +reg-tmp1+ +reg-tmp0+ -3) ; car(pl)
         (emit-cmp-reg buf +reg-tmp1+ key-reg)
         (emit-b-cond buf +cc-eq+ found-lbl)
         (emit-ldur buf +reg-tmp0+ +reg-tmp0+ 5)  ; cdr(pl)
         (emit-and-imm buf +reg-tmp1+ +reg-tmp0+ 15)
         (emit-cmp-imm buf +reg-tmp1+ +tag-cons+)
         (emit-b-cond buf +cc-ne+ not-found-lbl)
         (emit-ldur buf +reg-tmp0+ +reg-tmp0+ 5)  ; cddr(pl)
         (emit-b buf loop-lbl)
         (asm-bind-label buf found-lbl)
         (emit-ldur buf +reg-tmp0+ +reg-tmp0+ 5)  ; cdr(pl)
         (emit-ldur buf rd +reg-tmp0+ -3)         ; cadr(pl)
         (emit-b buf done-lbl)
         (asm-bind-label buf not-found-lbl)
         (emit-mov-reg buf rd +reg-nil+)
         (asm-bind-label buf done-lbl)
         (when save-r14
           (emit-ldr-imm buf 14 +reg-sp+ 0)
           (emit-add-sp buf 16))
         (store-gp-dst ctx dst rd)))

      ;; ---- Closures & Mutable Cells ----
      (:cell-make
       (let ((ra (val-gp-reg ctx (first args) 14))
             (rd (dst-gp-reg dst +reg-tmp0+))
             (mask (fn-live-tagged-mask fn insn)))
         (when (< ra 24) (setf mask (logior mask (ash 1 ra))))
         (emit-inline-alloc ctx 16 mask
           (lambda (ptr)
             (emit-mov-imm buf +reg-tmp0+ (make-hdr +wt-cell+ 0))
             (emit-stp buf +reg-tmp0+ ra ptr 0)
             (emit-add-imm buf rd ptr +tag-other+)))
         (store-gp-dst ctx dst rd)))
      (:cell-ref
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldur buf rd ra -3) ; TAG_OTHER (+11), val at +8 => -3
         (store-gp-dst ctx dst rd)))
      (:cell-set
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rb (val-gp-reg ctx (second args) +reg-tmp1+)))
         (emit-stur buf rb ra -3)))
      (:env-ref
       (let ((rd (dst-gp-reg dst +reg-tmp0+))
             ;; cur_fn (x24) is TAG_FUNC (+5), env[i] is at untagged +32 + 8*i => +27 + 8*i
             (off (+ 27 (* 8 aux))))
         (if (<= off 255)
             (emit-ldur buf rd +reg-cur-fn+ off)
             (progn
               (emit-and-imm buf +reg-tmp0+ +reg-cur-fn+ (lognot 15))
               (emit-ldr-imm buf rd +reg-tmp0+ (+ 32 (* 8 aux)))))
         (store-gp-dst ctx dst rd)))
      (:make-closure
       (let* ((sub-fn aux)
              (code-idx (gethash sub-fn (cg-ctx-sub-unit-map ctx)))
              (name-idx (ir-add-const fn (ir-func-name sub-fn)))
              (n-env (length args))
              (sz (align16 (+ 32 (* 8 n-env))))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (mask (fn-live-tagged-mask fn insn)))
         ;; Include all captured args in GC mask!
         (dolist (a args)
           (let ((loc (ir-val-loc a)))
             (when (and loc (eq (first loc) :gp) (< (second loc) 24))
               (setf mask (logior mask (ash 1 (second loc)))))))
         (emit-inline-alloc ctx sz mask
           (lambda (ptr)
             ;; ptr is x17; set header, entry, code_obj, name, env[0..n-env-1]
             (emit-mov-imm buf +reg-tmp0+ (make-hdr +wt-func+ n-env))
             (emit-str-imm buf +reg-tmp0+ ptr 0)
             ;; Load sub-fn code_obj from const pool -> ptr+16, and code_obj->code_ptr -> ptr+8!
             (emit-load-const ctx +reg-tmp0+ code-idx)
             (emit-str-imm buf +reg-tmp0+ ptr 16)
             (emit-ldur buf +reg-tmp0+ +reg-tmp0+ -3) ; code_obj (+11) -> code_ptr (+8) = -3!
             (emit-str-imm buf +reg-tmp0+ ptr 8)
             (emit-load-const ctx +reg-tmp0+ name-idx)
             (emit-str-imm buf +reg-tmp0+ ptr 24)
             (loop for a in args for i from 0 do
               (let ((r (val-gp-reg ctx a +reg-tmp0+)))
                 (emit-str-imm buf r ptr (+ 32 (* 8 i)))))
             (emit-add-imm buf rd ptr +tag-func+)))
         (store-gp-dst ctx dst rd)))

      ;; ---- Runtime Allocations (via C helpers) ----
      (:alloc-vec
       ;; (%alloc-vec wt len elem-sz) -> rt_alloc_vec(th, unbox(wt), unbox(len), unbox(elem-sz))
       (emit-setup-call-args ctx (list (first args) (second args) (third args)))
       (emit-asr-imm buf 3 2 1)
       (emit-asr-imm buf 2 1 1)
       (emit-asr-imm buf 1 0 1)
       (emit-mov-reg buf 0 +reg-thread+)
       (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-rt-table+)
       (emit-ldr-imm buf +reg-tmp0+ +reg-tmp0+ (* 8 +rt-alloc-vec+))
       (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-call-c-tramp+)
       (emit-blr buf +reg-tmp1+)
       (store-gp-dst ctx dst 0))

      (:alloc-instance
       ;; (%alloc-instance layout n-slots) -> fast inline bump-pointer when n-slots is constant,
       ;; or GC-exact c_root_ptr-saved rt_alloc_vec when n-slots is dynamic!
       (let* ((layout-v (first args))
              (nslots-v (second args))
              (const-n (and (ir-val-const-p nslots-v)
                            (integerp (ir-val-const-val nslots-v))
                            (<= 0 (ir-val-const-val nslots-v) 64)
                            (ir-val-const-val nslots-v))))
         (if const-n
             (let* ((sz (align16 (+ 16 (* 8 const-n))))
                    (rd (dst-gp-reg dst +reg-tmp0+))
                    (mask (fn-live-tagged-mask fn insn)))
               (let ((loc (ir-val-loc layout-v)))
                 (when (and loc (eq (first loc) :gp) (< (second loc) 24))
                   (setf mask (logior mask (ash 1 (second loc))))))
               (emit-inline-alloc ctx sz mask
                 (lambda (ptr)
                   (emit-mov-imm buf +reg-tmp0+ (make-hdr +wt-instance+ const-n))
                   (emit-str-imm buf +reg-tmp0+ ptr 0)
                   (let ((rl (val-gp-reg ctx layout-v +reg-tmp0+)))
                     (emit-str-imm buf rl ptr 8))
                   (dotimes (i const-n)
                     (emit-str-imm buf +reg-nil+ ptr (+ 16 (* 8 i))))
                   (emit-add-imm buf rd ptr +tag-instance+)))
               (store-gp-dst ctx dst rd))
             ;; Dynamic n-slots: push layout-v & nslots-v onto th->c_root_ptr so GC traces layout-v
             ;; and neither is clobbered across rt_alloc_vec!
             (let ((rl (val-gp-reg ctx layout-v 14))
                   (rn (val-gp-reg ctx nslots-v +reg-tmp1+)))
               (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-c-root-ptr+)
               (emit-str-imm buf rl +reg-tmp0+ 0)
               (emit-str-imm buf rn +reg-tmp0+ 8)
               (emit-add-imm buf +reg-tmp0+ +reg-tmp0+ 16)
               (emit-str-imm buf +reg-tmp0+ +reg-thread+ +th-c-root-ptr+)
               (emit-asr-imm buf 2 rn 1)
               (emit-add-imm buf 2 2 1) ; layout + n-slots words
               (emit-mov-imm buf 1 +wt-instance+)
               (emit-mov-imm buf 3 8)
               (emit-mov-reg buf 0 +reg-thread+)
               (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-rt-table+)
               (emit-ldr-imm buf +reg-tmp0+ +reg-tmp0+ (* 8 +rt-alloc-vec+))
               (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-call-c-tramp+)
               (emit-blr buf +reg-tmp1+)
               ;; Pop layout (x2) and nslots (x1) from th->c_root_ptr (relocated if GC ran!)
               (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-c-root-ptr+)
               (emit-sub-imm buf +reg-tmp1+ +reg-tmp1+ 16)
               (emit-str-imm buf +reg-tmp1+ +reg-thread+ +th-c-root-ptr+)
               (emit-ldr-imm buf 2 +reg-tmp1+ 0)
               (emit-ldr-imm buf 1 +reg-tmp1+ 8)
               ;; x0 is TAG_OTHER (+11); untag -> fix hdr to (WT_INSTANCE, n-slots), store layout at +8, tag +9!
               (emit-and-imm buf +reg-tmp0+ 0 (lognot 15))
               (emit-asr-imm buf 1 1 1)
               (emit-lsl-imm buf 1 1 12)
               (emit-add-imm buf 1 1 (logior (ash +wt-instance+ 4) +tag-header+))
               (emit-str-imm buf 1 +reg-tmp0+ 0)
               (emit-str-imm buf 2 +reg-tmp0+ 8)
               (emit-add-imm buf 0 +reg-tmp0+ +tag-instance+)
               (store-gp-dst ctx dst 0)))))

      (:alloc-symbol
       ;; (%alloc-symbol name) -> inline 64-byte WT_SYMBOL!
       (let* ((name-v (first args))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (mask (fn-live-tagged-mask fn insn)))
         (let ((loc (ir-val-loc name-v)))
           (when (and loc (eq (first loc) :gp) (< (second loc) 24))
             (setf mask (logior mask (ash 1 (second loc))))))
         (emit-inline-alloc ctx 64 mask
           (lambda (ptr)
             (emit-mov-imm buf +reg-tmp0+ (make-hdr +wt-symbol+ 0))
             (emit-str-imm buf +reg-tmp0+ ptr 0)
             (emit-mov-imm buf +reg-tmp0+ +unbound+)
             (emit-str-imm buf +reg-tmp0+ ptr +sym-value+)
             (emit-str-imm buf +reg-tmp0+ ptr +sym-function+)
             (emit-str-imm buf +reg-tmp0+ ptr +sym-setf-fn+)
             (let ((rname (val-gp-reg ctx name-v +reg-tmp0+)))
               (emit-str-imm buf rname ptr +sym-name+))
             (emit-str-imm buf +reg-nil+ ptr +sym-package+)
             (emit-str-imm buf +reg-nil+ ptr +sym-plist+)
             (emit-mov-imm buf +reg-tmp0+ 0)
             (emit-str-imm buf +reg-tmp0+ ptr +sym-flags+)
             (emit-add-imm buf rd ptr +tag-symbol+)))
         (store-gp-dst ctx dst rd)))

      ((:alloc-ratio :alloc-complex)
       (let* ((wt (if (eq op :alloc-ratio) +wt-ratio+ +wt-complex+))
              (a-v (first args))
              (b-v (second args))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (mask (fn-live-tagged-mask fn insn)))
         (dolist (v args)
           (let ((loc (ir-val-loc v)))
             (when (and loc (eq (first loc) :gp) (< (second loc) 24))
               (setf mask (logior mask (ash 1 (second loc)))))))
         (emit-inline-alloc ctx 32 mask
           (lambda (ptr)
             (emit-mov-imm buf +reg-tmp0+ (make-hdr wt 0))
             (emit-str-imm buf +reg-tmp0+ ptr 0)
             (let ((ra (val-gp-reg ctx a-v +reg-tmp0+)))
               (emit-str-imm buf ra ptr 8))
             (let ((rb (val-gp-reg ctx b-v +reg-tmp0+)))
               (emit-str-imm buf rb ptr 16))
             (emit-str-imm buf +reg-nil+ ptr 24)
             (emit-add-imm buf rd ptr +tag-other+)))
         (store-gp-dst ctx dst rd)))

      (:alloc-func
       ;; (%alloc-func code-obj name) -> inline 32-byte WT_FUNC (0 env)!
       (let* ((c-v (first args))
              (n-v (second args))
              (rd (dst-gp-reg dst +reg-tmp0+))
              (mask (fn-live-tagged-mask fn insn)))
         (dolist (v args)
           (let ((loc (ir-val-loc v)))
             (when (and loc (eq (first loc) :gp) (< (second loc) 24))
               (setf mask (logior mask (ash 1 (second loc)))))))
         (emit-inline-alloc ctx 32 mask
           (lambda (ptr)
             (emit-mov-imm buf +reg-tmp0+ (make-hdr +wt-func+ 0))
             (emit-str-imm buf +reg-tmp0+ ptr 0)
             (let ((rc (val-gp-reg ctx c-v +reg-tmp0+)))
               (emit-str-imm buf rc ptr +func-code+)
               (emit-ldur buf +reg-tmp0+ rc -3) ; code_obj->code_ptr
               (emit-str-imm buf +reg-tmp0+ ptr +func-entry+))
             (let ((rn (val-gp-reg ctx n-v +reg-tmp0+)))
               (emit-str-imm buf rn ptr +func-name+))
             (emit-add-imm buf rd ptr +tag-func+)))
         (store-gp-dst ctx dst rd)))

      ;; ---- C Runtime Calls ----
      (:call-c
       ;; aux = rt_table index; args passed as x1..x5 with x0 = th!
       (let ((n (length args)))
         (let ((pairs nil))
           (loop for i from 0 below (min n 5) for a in args do
             (when (ir-val-loc a)
               (push (cons (list :gp (1+ i)) (ir-val-loc a)) pairs)))
           (when pairs (emit-parallel-moves ctx pairs nil)))
         (emit-mov-reg buf 0 +reg-thread+)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-rt-table+)
         (emit-ldr-imm buf +reg-tmp0+ +reg-tmp0+ (* 8 aux))
         (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-call-c-tramp+)
         (emit-blr buf +reg-tmp1+)
         (when dst (store-gp-dst ctx dst 0))))

      (:call-c-f64
       ;; aux = rt_table libm index; args are tagged double-floats -> unbox to d0[, d1], call, box d0!
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+)))
         (emit-ldur-d buf 0 ra -3))
       (when (second args)
         (let ((rb (val-gp-reg ctx (second args) +reg-tmp0+)))
           (emit-ldur-d buf 1 rb -3)))
       (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-rt-table+)
       (emit-ldr-imm buf +reg-tmp0+ +reg-tmp0+ (* 8 aux))
       (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-call-c-tramp+)
       (emit-blr buf +reg-tmp1+)
       ;; Box d0 into double-float! (preserve live callee-saved tagged regs in mask!)
       (let ((mask (logand (fn-live-tagged-mask fn insn)
                           #x00780000))) ; x19..x22 only (caller-saved were clobbered by C call)
         (emit-inline-alloc ctx 16 mask
           (lambda (ptr)
             (emit-mov-imm buf +reg-tmp0+ (make-hdr +wt-double-float+ 0))
             (emit-str-imm buf +reg-tmp0+ ptr 0)
             (emit-str-d-imm buf 0 ptr 8)
             (emit-add-imm buf 0 ptr +tag-other+))))
       (when dst (store-gp-dst ctx dst 0)))

      (:global-roots
       (let ((rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldr-imm buf rd +reg-thread+ +th-global-roots+)
         (store-gp-dst ctx dst rd)))
      (:set-global-roots
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+)))
         (emit-str-imm buf ra +reg-thread+ +th-global-roots+)))
      (:mv-buf-ref
       (let ((ra (val-gp-reg ctx (first args) +reg-tmp0+))
             (rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-mv-buf+)
         (emit-add-shifted buf +reg-tmp1+ +reg-tmp1+ ra 0 2)
         (emit-ldr-imm buf rd +reg-tmp1+ 0)
         (store-gp-dst ctx dst rd)))

      ;; ---- Function Calls & Tail Calls ----
      (:call-self
       (let ((sb (emit-setup-call-args ctx args)))
         (emit-mov-imm buf +reg-nargs+ (length args))
         (emit-mov-reg buf +reg-fn+ +reg-cur-fn+)
         (emit-bl buf (ir-func-asm-fast-entry-label fn))
         (when (> sb 0) (emit-add-sp buf sb))
         (when dst (store-gp-dst ctx dst 0))))

      (:call-local
       (let ((sb (emit-setup-call-args ctx args)))
         (emit-mov-imm buf +reg-nargs+ (length args))
         (emit-mov-reg buf +reg-fn+ +reg-cur-fn+)
         (emit-bl buf (ir-func-asm-fast-entry-label aux))
         (when (> sb 0) (emit-add-sp buf sb))
         (when dst (store-gp-dst ctx dst 0))))

      (:call-sym
       (let* ((sym-v (first args))
              (call-args (cdr args))
              (sb (emit-setup-call-args ctx call-args)))
         (emit-mov-imm buf +reg-nargs+ (length call-args))
         ;; Load sym from const pool directly using aux symbol!
         (let ((idx (ir-add-const fn aux)))
           (declare (ignore sym-v))
           (emit-load-const ctx +reg-fn+ idx)
           (emit-ldur buf +reg-fn+ +reg-fn+ 9)     ; sym->function
           (when (and (>= (ir-func-safety fn) 1)
                      (not (eq aux 'cl-user::%undefined-function-error)))
             (let ((ok-lbl (asm-make-label buf))
                   (err-idx (ir-add-const fn 'cl-user::%undefined-function-error)))
               (emit-cmp-imm buf +reg-fn+ +unbound+)
               (emit-b-cond buf +cc-ne+ ok-lbl)
               (emit-load-const ctx 0 idx)
               (emit-mov-imm buf +reg-nargs+ 1)
               (emit-load-const ctx +reg-fn+ err-idx)
               (emit-ldur buf +reg-fn+ +reg-fn+ 9)
               (asm-bind-label buf ok-lbl))))
         (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)   ; fn->entry
         (emit-blr buf +reg-tmp0+)
         (when (> sb 0) (emit-add-sp buf sb))
         (when dst (store-gp-dst ctx dst 0))))

      (:call
       (let* ((fn-v (first args))
              (call-args (cdr args))
              (sb (emit-setup-call-args ctx call-args)))
         ;; Note: fn-v may have been overwritten if it was in x0..x5!
         ;; Load fn-v via parallel move into x7 TOGETHER with x0..x5!
         (declare (ignore sb))
         ;; Better: redo cleanly using unified parallel move for (x7 <- fn-v, x0..x5 <- args)!
         nil))

      (:apply-vec
       (let ((rfn (val-gp-reg ctx (first args) 14))
             (rvec (val-gp-reg ctx (second args) +reg-tmp0+)))
         (emit-parallel-moves ctx (list (cons '(:gp 0) (list :gp rfn))
                                        (cons '(:gp 1) (list :gp rvec)))
                              nil)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-apply-tramp+)
         (emit-blr buf +reg-tmp0+)
         (when dst (store-gp-dst ctx dst 0))))

      (:tail-apply-vec
       (let ((rfn (val-gp-reg ctx (first args) 14))
             (rvec (val-gp-reg ctx (second args) +reg-tmp0+)))
         (emit-parallel-moves ctx (list (cons '(:gp 0) (list :gp rfn))
                                        (cons '(:gp 1) (list :gp rvec)))
                              nil)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-apply-tramp+)
         (emit-blr buf +reg-tmp0+)
         (emit-epilogue ctx nil)))

      ((:tail-call-sym :tail-call :tail-call-self :tail-call-local)
       ;; For simplicity & 100% safety with stack args and mv preservation:
       ;; When <= 6 args and fixed frame, do true tail jump or call+return-mv!
       (let ((call-args (if (or (eq op :tail-call-self) (eq op :tail-call-local)) args (cdr args))))
         (cond
           ((<= (length call-args) 6)
            ;; True tail call! Load target into x7, args into x0..x5, pop frame, B/BR!
            (let ((pairs nil))
              (loop for i from 0 below (length call-args) for a in call-args do
                (when (ir-val-loc a) (push (cons (list :gp i) (ir-val-loc a)) pairs)))
              (when (and (eq op :tail-call) (ir-val-loc (first args)))
                (push (cons (list :gp +reg-fn+) (ir-val-loc (first args))) pairs))
              (when pairs (emit-parallel-moves ctx pairs nil)))
            (emit-mov-imm buf +reg-nargs+ (length call-args))
            (cond
              ((eq op :tail-call-sym)
               (let ((idx (ir-add-const fn aux)))
                 (emit-load-const ctx +reg-fn+ idx)
                 (emit-ldur buf +reg-fn+ +reg-fn+ 9)
                 (when (and (>= (ir-func-safety fn) 1)
                            (not (eq aux 'cl-user::%undefined-function-error)))
                   (let ((ok-lbl (asm-make-label buf))
                         (err-idx (ir-add-const fn 'cl-user::%undefined-function-error)))
                     (emit-cmp-imm buf +reg-fn+ +unbound+)
                     (emit-b-cond buf +cc-ne+ ok-lbl)
                     (emit-load-const ctx 0 idx)
                     (emit-mov-imm buf +reg-nargs+ 1)
                     (emit-load-const ctx +reg-fn+ err-idx)
                     (emit-ldur buf +reg-fn+ +reg-fn+ 9)
                     (asm-bind-label buf ok-lbl)))))
              ((or (eq op :tail-call-self) (eq op :tail-call-local))
               (emit-mov-reg buf +reg-fn+ +reg-cur-fn+))
              ((eq op :tail-call)
               (unless (type-subtypep (ir-val-type (first args)) :function)
                 (emit-coerce-fn-reg ctx))))
            ;; Pop our frame cleanly and B/BR!
            (unless (cg-ctx-leaf-p ctx)
              (emit-ld-fp-list buf (cg-ctx-callee-fp-offs ctx) t)
              (emit-ld-fp-list buf (cg-ctx-callee-unboxed-offs ctx))
              (emit-ld-fp-list buf (cons (cons +reg-cur-fn+ -16) (cg-ctx-callee-tagged-offs ctx)))
              (emit-mov-sp buf +reg-sp+ +reg-fp+)
              (emit-ldp-post buf +reg-fp+ +reg-lr+ +reg-sp+ 16))
            (cond
              ((eq op :tail-call-self)
               (emit-b buf (ir-func-asm-fast-entry-label fn)))
              ((eq op :tail-call-local)
               (emit-b buf (ir-func-asm-fast-entry-label aux)))
              (t
               (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)
               (emit-br buf +reg-tmp0+))))
           ((eq op :tail-call)
            ;; > 6 args indirect tail call: push stack args, then parallel-move x7 + x0..x5 together!
            (let* ((n (length call-args))
                   (n-extra (- n 6))
                   (sb (align16 (* 8 n-extra))))
              (emit-sub-sp buf sb)
              (loop for i from 6 below n for v in (nthcdr 6 call-args) do
                (let ((r (val-gp-reg ctx v +reg-tmp1+)))
                  (emit-str-imm buf r +reg-sp+ (* 8 (- i 6)))))
              (let ((pairs nil))
                (when (ir-val-loc (first args))
                  (push (cons (list :gp +reg-fn+) (ir-val-loc (first args))) pairs))
                (loop for i from 0 below 6 for v in call-args do
                  (when (ir-val-loc v)
                    (push (cons (list :gp i) (ir-val-loc v)) pairs)))
                (when pairs (emit-parallel-moves ctx pairs nil)))
              (emit-mov-imm buf +reg-nargs+ n)
              (unless (type-subtypep (ir-val-type (first args)) :function)
                (emit-coerce-fn-reg ctx))
              (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)
              (emit-blr buf +reg-tmp0+)
              (emit-add-sp buf sb)
              (emit-epilogue ctx nil)))
           (t
            ;; > 6 args: call and forward multiple values!
            (let ((sb (emit-setup-call-args ctx call-args)))
              (emit-mov-imm buf +reg-nargs+ (length call-args))
              (ecase op
                (:tail-call-sym
                 (let ((idx (ir-add-const fn aux)))
                   (emit-load-const ctx +reg-fn+ idx)
                   (emit-ldur buf +reg-fn+ +reg-fn+ 9)
                   (when (and (>= (ir-func-safety fn) 1)
                              (not (eq aux 'cl-user::%undefined-function-error)))
                     (let ((ok-lbl (asm-make-label buf))
                           (err-idx (ir-add-const fn 'cl-user::%undefined-function-error)))
                       (emit-cmp-imm buf +reg-fn+ +unbound+)
                       (emit-b-cond buf +cc-ne+ ok-lbl)
                       (emit-load-const ctx 0 idx)
                       (emit-mov-imm buf +reg-nargs+ 1)
                       (emit-load-const ctx +reg-fn+ err-idx)
                       (emit-ldur buf +reg-fn+ +reg-fn+ 9)
                       (asm-bind-label buf ok-lbl)))
                   (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)
                   (emit-blr buf +reg-tmp0+)))
                (:tail-call-self
                 (emit-mov-reg buf +reg-fn+ +reg-cur-fn+)
                 (emit-bl buf (ir-func-asm-fast-entry-label fn)))
                (:tail-call-local
                 (emit-mov-reg buf +reg-fn+ +reg-cur-fn+)
                 (emit-bl buf (ir-func-asm-fast-entry-label aux))))
              (when (> sb 0) (emit-add-sp buf sb))
              (emit-epilogue ctx nil))))))

      ;; ---- Multiple Values ----
      (:values
       (let ((n (length args)))
         (cond
           ((= n 0)
            (emit-mov-reg buf 0 +reg-nil+)
            (emit-mov-imm buf +reg-nargs+ 0))
           (t
            (when (> n 4)
              (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-mv-buf+)
              (loop for i from 4 below n for a in (nthcdr 4 args) do
                (let ((r (val-gp-reg ctx a +reg-tmp0+)))
                  (emit-str-imm buf r +reg-tmp1+ (* 8 (- i 4))))))
            (let ((pairs nil))
              (loop for i from 0 below (min n 4) for a in args do
                (when (ir-val-loc a) (push (cons (list :gp i) (ir-val-loc a)) pairs)))
              (when pairs (emit-parallel-moves ctx pairs nil)))
            (emit-mov-imm buf +reg-nargs+ n)))
         (when dst (store-gp-dst ctx dst 0))))

      (:mv-ref
       ;; Read multiple-value index AUX (1, 2, 3 from x1..x3 or 4+ from mv_buf) if x6 > aux, else NIL!
       (let ((idx aux)
             (rd (dst-gp-reg dst +reg-tmp0+))
             (nil-lbl (asm-make-label buf))
             (done-lbl (asm-make-label buf)))
         (emit-cmp-imm buf +reg-nargs+ idx)
         (emit-b-cond buf +cc-le+ nil-lbl)
         (if (< idx 4)
             (emit-mov-reg buf rd idx)
             (progn
               (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-mv-buf+)
               (emit-ldr-imm buf rd +reg-tmp0+ (* 8 (- idx 4)))))
         (emit-b buf done-lbl)
         (asm-bind-label buf nil-lbl)
         (emit-mov-reg buf rd +reg-nil+)
         (asm-bind-label buf done-lbl)
         (store-gp-dst ctx dst rd)))

      (:mv-save-all
       ;; Save current multiple values (x0..x3, x6, mv_buf) into a fresh simple-vector!
       ;; Only trust live x0..x3, x6 if def0 is a multi-value producer immediately
       ;; preceding this instruction (ignoring dead insns and MV-preserving cleanup ops).
       ;; Otherwise materialize single value (x0=val, x6=1) from v0's actual register/slot!
       (let* ((v0 (first args))
              (mv-prod-p (mv-live-from-prev-p ctx v0 insn)))
         (unless mv-prod-p
           (let ((r0 (val-gp-reg ctx v0 0)))
             (emit-mov-reg buf 0 r0)
             (emit-mov-imm buf +reg-nargs+ 1)))
         ;; Save x0..x3 into c_root_stack so GC traces them during rt_alloc_vec!
         (emit-sub-sp buf 48)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-c-root-ptr+)
         (emit-stp buf 0 1 +reg-tmp0+ 0)
         (emit-stp buf 2 3 +reg-tmp0+ 16)
         (emit-add-imm buf +reg-tmp0+ +reg-tmp0+ 32)
         (emit-str-imm buf +reg-tmp0+ +reg-thread+ +th-c-root-ptr+)
         (emit-str-imm buf +reg-nargs+ +reg-thread+ +th-mv-count+)
         ;; Allocate simple-vector of length x6
         (emit-mov-reg buf 2 +reg-nargs+)
         (emit-mov-imm buf 1 +wt-simple-vector+)
         (emit-mov-imm buf 3 8)
         (emit-mov-reg buf 0 +reg-thread+)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-rt-table+)
         (emit-ldr-imm buf +reg-tmp0+ +reg-tmp0+ (* 8 +rt-alloc-vec+))
         (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-call-c-tramp+)
         (emit-blr buf +reg-tmp1+)
         ;; Reload GC-updated x0..x3 from c_root_stack and fill vector x0!
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-c-root-ptr+)
         (emit-sub-imm buf +reg-tmp0+ +reg-tmp0+ 32)
         (emit-str-imm buf +reg-tmp0+ +reg-thread+ +th-c-root-ptr+)
         (emit-ldp buf 8 9 +reg-tmp0+ 0)
         (emit-ldp buf 10 11 +reg-tmp0+ 16)
         (emit-ldr-imm buf 12 +reg-thread+ +th-mv-count+)
         (emit-and-imm buf 13 0 (lognot 15))
         (emit-add-imm buf 13 13 8) ; &vec->data[0]
         (let ((done (asm-make-label buf)) (lp (asm-make-label buf)))
           (emit-cmp-imm buf 12 0) (emit-b-cond buf +cc-eq+ done)
           (emit-str-imm buf 8 13 0)
           (emit-cmp-imm buf 12 1) (emit-b-cond buf +cc-eq+ done)
           (emit-str-imm buf 9 13 8)
           (emit-cmp-imm buf 12 2) (emit-b-cond buf +cc-eq+ done)
           (emit-str-imm buf 10 13 16)
           (emit-cmp-imm buf 12 3) (emit-b-cond buf +cc-eq+ done)
           (emit-str-imm buf 11 13 24)
           (emit-cmp-imm buf 12 4) (emit-b-cond buf +cc-eq+ done)
           (emit-ldr-imm buf 14 +reg-thread+ +th-mv-buf+)
           (emit-mov-imm buf 15 4)
           (asm-bind-label buf lp)
           (emit-sub-imm buf +reg-tmp0+ 15 4)
           (emit-ldr-reg-lsl3 buf +reg-tmp1+ 14 +reg-tmp0+)
           (emit-str-reg-lsl3 buf +reg-tmp1+ 13 15)
           (emit-add-imm buf 15 15 1)
           (emit-cmp-reg buf 15 12)
           (emit-b-cond buf +cc-lt+ lp)
           (asm-bind-label buf done))
         (emit-add-sp buf 48)
         (store-gp-dst ctx dst 0)))

      (:mv-restore-all
       ;; Restore x0..x3, x6, mv_buf from simple-vector (first args)
       (let ((rv (val-gp-reg ctx (first args) 13))
             (done (asm-make-label buf))
             (lp (asm-make-label buf)))
         (emit-and-imm buf 13 rv (lognot 15))
         (emit-ldr-imm buf +reg-nargs+ 13 0)
         (emit-lsr-imm buf +reg-nargs+ +reg-nargs+ 12)
         (emit-add-imm buf 13 13 8)
         (emit-mov-reg buf 0 +reg-nil+)
         (emit-cmp-imm buf +reg-nargs+ 0) (emit-b-cond buf +cc-eq+ done)
         (emit-ldr-imm buf 0 13 0)
         (emit-cmp-imm buf +reg-nargs+ 1) (emit-b-cond buf +cc-eq+ done)
         (emit-ldr-imm buf 1 13 8)
         (emit-cmp-imm buf +reg-nargs+ 2) (emit-b-cond buf +cc-eq+ done)
         (emit-ldr-imm buf 2 13 16)
         (emit-cmp-imm buf +reg-nargs+ 3) (emit-b-cond buf +cc-eq+ done)
         (emit-ldr-imm buf 3 13 24)
         (emit-cmp-imm buf +reg-nargs+ 4) (emit-b-cond buf +cc-eq+ done)
         (emit-ldr-imm buf 14 +reg-thread+ +th-mv-buf+)
         (emit-mov-imm buf 15 4)
         (asm-bind-label buf lp)
         (emit-ldr-reg-lsl3 buf +reg-tmp1+ 13 15)
         (emit-sub-imm buf +reg-tmp0+ 15 4)
         (emit-str-reg-lsl3 buf +reg-tmp1+ 14 +reg-tmp0+)
         (emit-add-imm buf 15 15 1)
         (emit-cmp-reg buf 15 +reg-nargs+)
         (emit-b-cond buf +cc-lt+ lp)
         (asm-bind-label buf done)
         (when dst (store-gp-dst ctx dst 0))))

      (:mv-call
       ;; args = (fn-val mv-vec-1 mv-vec-2 ...)
       (let* ((fn-v (first args))
              (mv-vecs (cdr args))
              (nvecs (length mv-vecs)))
         (cond
           ((= nvecs 0)
            ;; 0 argument forms: call fn-v with 0 args!
            (let ((rfn (val-gp-reg ctx fn-v +reg-fn+)))
              (emit-mov-reg buf +reg-fn+ rfn)
              (emit-mov-imm buf +reg-nargs+ 0)
              (unless (type-subtypep (ir-val-type fn-v) :function)
                (emit-coerce-fn-reg ctx))
              (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)
              (emit-blr buf +reg-tmp0+)
              (when dst (store-gp-dst ctx dst 0))))
           ((= nvecs 1)
            ;; Fast path: 1 mv-vec -> pass directly to _col_apply_trampoline!
            (let ((pairs nil))
              (when (ir-val-loc fn-v) (push (cons '(:gp 0) (ir-val-loc fn-v)) pairs))
              (when (ir-val-loc (first mv-vecs)) (push (cons '(:gp 1) (ir-val-loc (first mv-vecs))) pairs))
              (when pairs (emit-parallel-moves ctx pairs nil)))
            (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-apply-tramp+)
            (emit-blr buf +reg-tmp0+)
            (when dst (store-gp-dst ctx dst 0)))
           (t
            ;; General case: push fn + all mv-vecs onto c_root_stack, sum lengths,
            ;; allocate combined simple-vector via rt_alloc_vec, copy elements, apply!
            (let ((nroots (1+ nvecs)))
              ;; Save fn-v and all mv-vecs onto c_root_stack via unallocated x14
              ;; BEFORE clobbering any allocatable GP register (x0..x13)!
              (emit-ldr-imm buf 14 +reg-thread+ +th-c-root-ptr+)
              (let ((rfn (val-gp-reg ctx fn-v +reg-tmp0+)))
                (emit-str-imm buf rfn 14 0))
              (loop for mv in mv-vecs for i from 1 do
                (let ((rmv (val-gp-reg ctx mv +reg-tmp0+)))
                  (emit-str-imm buf rmv 14 (* 8 i))))
              ;; Now all operands are safely rooted; sum mv-vec lengths into x13.
              (emit-mov-imm buf 13 0) ; total length
              (loop for i from 1 to nvecs do
                (emit-ldr-imm buf +reg-tmp1+ 14 (* 8 i))
                (emit-and-imm buf +reg-tmp1+ +reg-tmp1+ (lognot 15))
                (emit-ldr-imm buf +reg-tmp1+ +reg-tmp1+ 0)
                (emit-lsr-imm buf +reg-tmp1+ +reg-tmp1+ 12)
                (emit-add-reg buf 13 13 +reg-tmp1+))
              (emit-add-imm buf 14 14 (* 8 nroots))
              (emit-str-imm buf 14 +reg-thread+ +th-c-root-ptr+)
              ;; Call rt_alloc_vec(th, WT_SIMPLE_VECTOR, total, 8)
              (emit-mov-reg buf 0 +reg-thread+)
              (emit-mov-imm buf 1 +wt-simple-vector+)
              (emit-mov-reg buf 2 13)
              (emit-mov-imm buf 3 8)
              (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-rt-table+)
              (emit-ldr-imm buf +reg-tmp0+ +reg-tmp0+ (* 8 +rt-alloc-vec+))
              (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-call-c-tramp+)
              (emit-blr buf +reg-tmp1+)
              ;; x0 = combined simple-vector! Pop c_root_stack -> x12
              (emit-ldr-imm buf 12 +reg-thread+ +th-c-root-ptr+)
              (emit-sub-imm buf 12 12 (* 8 nroots))
              (emit-str-imm buf 12 +reg-thread+ +th-c-root-ptr+)
              ;; x1 = combined vec, x13 = &combined->data[0], x14 = dst idx
              (emit-mov-reg buf 1 0)
              (emit-and-imm buf 13 1 (lognot 15))
              (emit-add-imm buf 13 13 8)
              (emit-mov-imm buf 14 0)
              ;; Copy each mv-vec from c_root_stack[1..nvecs]
              (loop for i from 1 to nvecs do
                (let ((lp (asm-make-label buf))
                      (dn (asm-make-label buf)))
                  (emit-ldr-imm buf 8 12 (* 8 i))
                  (emit-and-imm buf 8 8 (lognot 15))
                  (emit-ldr-imm buf 9 8 0)
                  (emit-lsr-imm buf 9 9 12) ; len
                  (emit-add-imm buf 8 8 8)  ; &src->data[0]
                  (emit-mov-imm buf 10 0)   ; src idx
                  (asm-bind-label buf lp)
                  (emit-cmp-reg buf 10 9)
                  (emit-b-cond buf +cc-ge+ dn)
                  (emit-ldr-reg-lsl3 buf 11 8 10)
                  (emit-str-reg-lsl3 buf 11 13 14)
                  (emit-add-imm buf 10 10 1)
                  (emit-add-imm buf 14 14 1)
                  (emit-b buf lp)
                  (asm-bind-label buf dn)))
              ;; x0 = saved fn from c_root_stack[0], x1 = combined vec -> apply!
              (emit-ldr-imm buf 0 12 0)
              (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-apply-tramp+)
              (emit-blr buf +reg-tmp0+)
              (when dst (store-gp-dst ctx dst 0)))))))

      ;; ---- Dynamic Bindings & Non-Local Unwind ----
      (:bind-special
       ;; Push (sym, old_val) onto th->bind_stack_ptr and set sym->value = new_val!
       (let ((rsym (val-gp-reg ctx (first args) 14))
             (rval (val-gp-reg ctx (second args) 15)))
         (emit-ldur buf +reg-tmp0+ rsym 1) ; old_val = sym->value
         (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-bind-ptr+)
         (emit-stp buf rsym +reg-tmp0+ +reg-tmp1+ 0)
         (emit-add-imm buf +reg-tmp1+ +reg-tmp1+ 16)
         (emit-str-imm buf +reg-tmp1+ +reg-thread+ +th-bind-ptr+)
         (emit-stur buf rval rsym 1)))

      (:progv-bind
       ;; args = (syms-list vals-list): bind each sym in syms-list to corresponding val (or +unbound+)
       (let ((rsyms (val-gp-reg ctx (first args) 14))
             (rvals (val-gp-reg ctx (second args) +reg-tmp0+))
             (lp (asm-make-label buf))
             (no-val (asm-make-label buf))
             (got-val (asm-make-label buf))
             (done (asm-make-label buf)))
         (emit-parallel-moves ctx (list (cons '(:gp 8) (list :gp rsyms))
                                        (cons '(:gp 9) (list :gp rvals)))
                              nil)
         (emit-ldr-imm buf 10 +reg-thread+ +th-bind-ptr+)
         (asm-bind-label buf lp)
         (emit-cmp-reg buf 8 +reg-nil+)
         (emit-b-cond buf +cc-eq+ done)
         (emit-ldur buf 11 8 -3) ; sym = car(syms)
         (emit-ldur buf 8 8 5)   ; syms = cdr(syms)
         (emit-cmp-reg buf 9 +reg-nil+)
         (emit-b-cond buf +cc-eq+ no-val)
         (emit-ldur buf 12 9 -3) ; new_val = car(vals)
         (emit-ldur buf 9 9 5)   ; vals = cdr(vals)
         (emit-b buf got-val)
         (asm-bind-label buf no-val)
         (emit-mov-imm buf 12 +unbound+)
         (asm-bind-label buf got-val)
         ;; Push (sym, old_val) onto bind_stack and set sym->value = new_val
         (emit-ldur buf 13 11 1) ; old_val = sym->value
         (emit-stp buf 11 13 10 0)
         (emit-add-imm buf 10 10 16)
         (emit-stur buf 12 11 1)
         (emit-b buf lp)
         (asm-bind-label buf done)
         (emit-str-imm buf 10 +reg-thread+ +th-bind-ptr+)))

      (:unbind-special
       ;; Pop AUX entries from th->bind_stack_ptr, restoring sym->value = old_val!
       (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-bind-ptr+)
       (if (and (> aux 0) (<= (* 16 aux) 512))
           (progn
             (emit-sub-imm buf +reg-tmp0+ +reg-tmp0+ (* 16 aux))
             (emit-str-imm buf +reg-tmp0+ +reg-thread+ +th-bind-ptr+)
             (loop for i from (1- aux) downto 0 do
               (emit-ldp buf 14 15 +reg-tmp0+ (* 16 i))
               (emit-stur buf 15 14 1)))
           (progn
             (dotimes (i aux)
               (emit-sub-imm buf +reg-tmp0+ +reg-tmp0+ 16)
               (emit-ldp buf 14 15 +reg-tmp0+ 0) ; 14=sym, 15=old_val
               (emit-stur buf 15 14 1))
             (emit-str-imm buf +reg-tmp0+ +reg-thread+ +th-bind-ptr+))))

      (:save-bind-sp
       (let ((rd (dst-gp-reg dst +reg-tmp0+)))
         (emit-ldr-imm buf rd +reg-thread+ +th-bind-ptr+)
         (store-gp-dst ctx dst rd)))

      (:restore-bind-sp
       (let ((rtarget (val-gp-reg ctx (first args) 13))
             (lp (asm-make-label buf))
             (done (asm-make-label buf)))
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-bind-ptr+)
         (asm-bind-label buf lp)
         (emit-cmp-reg buf +reg-tmp0+ rtarget)
         (emit-b-cond buf +cc-ls+ done)
         (emit-sub-imm buf +reg-tmp0+ +reg-tmp0+ 16)
         (emit-ldp buf 14 15 +reg-tmp0+ 0)
         (emit-stur buf 15 14 1)
         (emit-b buf lp)
         (asm-bind-label buf done)
         (emit-str-imm buf +reg-tmp0+ +reg-thread+ +th-bind-ptr+)))

      (:unwind-push
       ;; aux = (kind land-bb res-vid), args = (tag-or-cleanup-fn)
       (let* ((kind (first aux))
              (land-bb (second aux))
              (rtag (val-gp-reg ctx (first args) 14)))
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-unwind-ptr+)
         (emit-mov-imm buf +reg-tmp1+ kind)
         (emit-stp buf +reg-tmp1+ rtag +reg-tmp0+ +ue-kind+)
         (emit-mov-sp buf +reg-tmp1+ +reg-sp+)
         (emit-stp buf +reg-fp+ +reg-tmp1+ +reg-tmp0+ +ue-fp+)
         (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-bind-ptr+)
         (if land-bb
             (progn
               (emit-adr buf 15 (ir-block-asm-label land-bb))
               (emit-stp buf +reg-tmp1+ 15 +reg-tmp0+ +ue-bind-sp+))
             (emit-stp buf +reg-tmp1+ +reg-xzr+ +reg-tmp0+ +ue-bind-sp+))
         (emit-stp buf 19 20 +reg-tmp0+ +ue-x19+)
         (emit-stp buf 21 22 +reg-tmp0+ +ue-x21+)
         (emit-stp buf 23 24 +reg-tmp0+ +ue-x23+)
         (emit-add-imm buf +reg-tmp0+ +reg-tmp0+ +unwind-entry-size+)
         (emit-str-imm buf +reg-tmp0+ +reg-thread+ +th-unwind-ptr+)))

      (:catch-val
       ;; Thrown value arrives in x0 (multiple values in x0..x3, x6)!
       (when dst (store-gp-dst ctx dst 0)))

      (:unwind-pop
       (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-unwind-ptr+)
       (emit-sub-imm buf +reg-tmp0+ +reg-tmp0+ +unwind-entry-size+)
       (emit-str-imm buf +reg-tmp0+ +reg-thread+ +th-unwind-ptr+))

      (:throw
       ;; args = (tag val), aux = kind
       ;; col-throw-trampoline expects:
       ;;   x0..x3 = mv 0..3, x6 = nvals, x7 = tag, x8 = unwind kind
       (let* ((tag-v (first args))
              (val-v (second args))
              (mv-prod-p (mv-live-from-prev-p ctx val-v insn)))
         (if mv-prod-p
             ;; Multiple values are live in x0..x3, x6, th->mv_buf: load tag into x7 without clobbering them!
             (let ((rtag (val-gp-reg ctx tag-v 7)))
               (unless (= rtag 7)
                 (emit-mov-reg buf 7 rtag)))
             (let ((rtag (val-gp-reg ctx tag-v 14))
                   (rval (val-gp-reg ctx val-v +reg-tmp0+)))
               (emit-parallel-moves ctx (list (cons '(:gp 7) (list :gp rtag))
                                              (cons '(:gp 0) (list :gp rval)))
                                    nil)
               (emit-mov-imm buf +reg-nargs+ 1)))
         (emit-mov-imm buf 8 aux)
         (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-throw-tramp+)
         (emit-blr buf +reg-tmp0+)
         ;; Only reached if target not found: x0 = kind, x1 = tag
         (emit-lsl-imm buf 0 0 1)
         (emit-mov-imm buf +reg-nargs+ 2)
         (let ((err-idx (ir-add-const fn 'cl-user::%unwind-error)))
           (emit-load-const ctx +reg-fn+ err-idx)
           (emit-ldur buf +reg-fn+ +reg-fn+ 9)
           (emit-ldur buf +reg-tmp0+ +reg-fn+ 3)
           (emit-blr buf +reg-tmp0+))))

      ;; ---- Control Flow Terminators ----
      (:br
       (emit-phi-moves-for-edge ctx bb aux)
       (let* ((mat-ht (cg-ctx-mv-edge-mat ctx))
              (mat-val (and mat-ht (gethash bb mat-ht))))
         (when mat-val
           (let ((r0 (val-gp-reg ctx mat-val 0)))
             (unless (= r0 0) (emit-mov-reg buf 0 r0))
             (emit-mov-imm buf +reg-nargs+ 1))))
       (unless (eq aux (cg-ctx-next-bb ctx))
         (emit-b buf (ir-block-asm-label aux))))

      (:cond-br
       (let ((rc (val-gp-reg ctx (first args) +reg-tmp0+))
             (then-bb (car aux))
             (else-bb (cdr aux))
             (nxt (cg-ctx-next-bb ctx)))
         (let ((has-then-phi (fn-phi-moves fn bb then-bb))
               (has-else-phi (fn-phi-moves fn bb else-bb)))
           (emit-cmp-reg buf rc +reg-nil+)
           (if (and (null has-then-phi) (null has-else-phi))
               (cond
                 ((eq then-bb nxt)
                  (emit-b-cond buf +cc-eq+ (ir-block-asm-label else-bb)))
                 ((eq else-bb nxt)
                  (emit-b-cond buf +cc-ne+ (ir-block-asm-label then-bb)))
                 (t
                  (emit-b-cond buf +cc-ne+ (ir-block-asm-label then-bb))
                  (emit-b buf (ir-block-asm-label else-bb))))
               (let ((else-edge (asm-make-label buf)))
                 (emit-b-cond buf +cc-eq+ else-edge)
                 (emit-phi-moves-for-edge ctx bb then-bb)
                 (emit-b buf (ir-block-asm-label then-bb))
                 (asm-bind-label buf else-edge)
                 (emit-phi-moves-for-edge ctx bb else-bb)
                 (unless (eq else-bb nxt)
                   (emit-b buf (ir-block-asm-label else-bb))))))))

      (:br-cmp
       (let* ((cc-op (first aux))
              (then-bb (second aux))
              (else-bb (third aux))
              (nxt (cg-ctx-next-bb ctx))
              (a (first args)) (b (second args))
              (ra (val-gp-reg ctx a +reg-tmp0+))
              (b-imm (and (ir-val-const-p b) (integerp (ir-val-const-val b))
                          (let ((v (if (eq (ir-val-rep b) :i64)
                                       (ir-val-const-val b)
                                       (* 2 (ir-val-const-val b)))))
                            (and (<= 0 v 4095) v))))
              (has-then-phi (fn-phi-moves fn bb then-bb))
              (has-else-phi (fn-phi-moves fn bb else-bb))
              (cc (cmp-op-to-arm64-cc cc-op)))
         (if b-imm
             (emit-cmp-imm buf ra b-imm)
             (emit-cmp-reg buf ra (val-gp-reg ctx b +reg-tmp1+)))
         (if (and (null has-then-phi) (null has-else-phi))
             (cond
               ((eq then-bb nxt)
                (emit-b-cond buf (logxor cc 1) (ir-block-asm-label else-bb)))
               ((eq else-bb nxt)
                (emit-b-cond buf cc (ir-block-asm-label then-bb)))
               (t
                (emit-b-cond buf cc (ir-block-asm-label then-bb))
                (emit-b buf (ir-block-asm-label else-bb))))
             (let ((else-edge (asm-make-label buf)))
               (emit-b-cond buf (logxor cc 1) else-edge)
               (emit-phi-moves-for-edge ctx bb then-bb)
               (emit-b buf (ir-block-asm-label then-bb))
               (asm-bind-label buf else-edge)
               (emit-phi-moves-for-edge ctx bb else-bb)
               (unless (eq else-bb nxt)
                 (emit-b buf (ir-block-asm-label else-bb)))))))

      (:br-fcmp
       (let* ((cc-op (first aux))
              (then-bb (second aux))
              (else-bb (third aux))
              (nxt (cg-ctx-next-bb ctx))
              (da (val-fp-reg ctx (first args) +fp-tmp0+))
              (db (val-fp-reg ctx (second args) +fp-tmp1+))
              (has-then-phi (fn-phi-moves fn bb then-bb))
              (has-else-phi (fn-phi-moves fn bb else-bb)))
         (emit-fcmp-d buf da db)
         (if (and (null has-then-phi) (null has-else-phi))
             (progn
               (emit-b-cond buf (cmp-op-to-arm64-cc cc-op t) (ir-block-asm-label then-bb))
               (unless (eq else-bb nxt)
                 (emit-b buf (ir-block-asm-label else-bb))))
             (let ((then-edge (asm-make-label buf)))
               (emit-b-cond buf (cmp-op-to-arm64-cc cc-op t) then-edge)
               (emit-phi-moves-for-edge ctx bb else-bb)
               (emit-b buf (ir-block-asm-label else-bb))
               (asm-bind-label buf then-edge)
               (emit-phi-moves-for-edge ctx bb then-bb)
               (unless (eq then-bb nxt)
                 (emit-b buf (ir-block-asm-label then-bb)))))))

      (:br-tag
       (let* ((kind (first aux))
              (then-bb (second aux))
              (else-bb (third aux))
              (nxt (cg-ctx-next-bb ctx))
              (ra (val-gp-reg ctx (first args) +reg-tmp0+))
              (big-fn (> (length (ir-func-blocks fn)) 64))
              (has-then-phi (fn-phi-moves fn bb then-bb))
              (has-else-phi (fn-phi-moves fn bb else-bb))
              (no-phi (and (null has-then-phi) (null has-else-phi)))
              (then-lbl (if no-phi (ir-block-asm-label then-bb) (asm-make-label buf)))
              (else-lbl (if no-phi (ir-block-asm-label else-bb) (asm-make-label buf))))
         (if (and no-phi (eq else-bb nxt) (not (eq kind :cons)))
             (ecase kind
               (:fixnum
                (if big-fn
                    (progn (emit-tst-imm buf ra 1) (emit-b-cond buf +cc-eq+ then-lbl))
                    (emit-tbz buf ra 0 then-lbl)))
               (:list
                (emit-and-imm buf +reg-tmp0+ ra 15)
                (emit-cmp-imm buf +reg-tmp0+ +tag-cons+)
                (emit-b-cond buf +cc-eq+ then-lbl))
               (:symbol
                (emit-cmp-reg buf ra +reg-nil+)
                (emit-b-cond buf +cc-eq+ then-lbl)
                (emit-and-imm buf +reg-tmp0+ ra 15)
                (emit-cmp-imm buf +reg-tmp0+ +tag-symbol+)
                (emit-b-cond buf +cc-eq+ then-lbl))
               ((:func :instance :other)
                (let ((tag (ecase kind
                             (:func +tag-func+)
                             (:instance +tag-instance+)
                             (:other +tag-other+))))
                  (emit-and-imm buf +reg-tmp0+ ra 15)
                  (emit-cmp-imm buf +reg-tmp0+ tag)
                  (emit-b-cond buf +cc-eq+ then-lbl))))
             (progn
               (ecase kind
                 (:fixnum
                  (if big-fn
                      (progn (emit-tst-imm buf ra 1) (emit-b-cond buf +cc-ne+ else-lbl))
                      (emit-tbnz buf ra 0 else-lbl)))
                 (:cons
                  (emit-cmp-reg buf ra +reg-nil+)
                  (emit-b-cond buf +cc-eq+ else-lbl)
                  (emit-and-imm buf +reg-tmp0+ ra 15)
                  (emit-cmp-imm buf +reg-tmp0+ +tag-cons+)
                  (emit-b-cond buf +cc-ne+ else-lbl))
                 (:list
                  (emit-and-imm buf +reg-tmp0+ ra 15)
                  (emit-cmp-imm buf +reg-tmp0+ +tag-cons+)
                  (emit-b-cond buf +cc-ne+ else-lbl))
                 (:symbol
                  (emit-cmp-reg buf ra +reg-nil+)
                  (emit-b-cond buf +cc-eq+ then-lbl)
                  (emit-and-imm buf +reg-tmp0+ ra 15)
                  (emit-cmp-imm buf +reg-tmp0+ +tag-symbol+)
                  (emit-b-cond buf +cc-ne+ else-lbl))
                 ((:func :instance :other)
                  (let ((tag (ecase kind
                               (:func +tag-func+)
                               (:instance +tag-instance+)
                               (:other +tag-other+))))
                    (emit-and-imm buf +reg-tmp0+ ra 15)
                    (emit-cmp-imm buf +reg-tmp0+ tag)
                    (emit-b-cond buf +cc-ne+ else-lbl))))
               (if no-phi
                   (unless (eq then-bb nxt)
                     (emit-b buf then-lbl))
                   (progn
                     (asm-bind-label buf then-lbl)
                     (emit-phi-moves-for-edge ctx bb then-bb)
                     (emit-b buf (ir-block-asm-label then-bb))
                     (asm-bind-label buf else-lbl)
                     (emit-phi-moves-for-edge ctx bb else-bb)
                     (unless (eq else-bb nxt)
                       (emit-b buf (ir-block-asm-label else-bb)))))))))

      (:br-cmp-generic
       ;; Ultra-fast fused compare+branch for untyped fixnum comparisons (fib, tak, ack)!
       (let* ((cc-op (first aux))
              (then-bb (second aux))
              (else-bb (third aux))
              (nxt (cg-ctx-next-bb ctx))
              (a (first args)) (b (second args))
              (ra (val-gp-reg ctx a 14))
              (b-const (and (ir-val-const-p b) (integerp (ir-val-const-val b))
                            (<= 0 (* 2 (ir-val-const-val b)) 4095)
                            (* 2 (ir-val-const-val b))))
              (has-then-phi (fn-phi-moves fn bb then-bb))
              (has-else-phi (fn-phi-moves fn bb else-bb))
              (slow-lbl (asm-make-label buf))
              (then-edge (if has-then-phi (asm-make-label buf) (ir-block-asm-label then-bb)))
              (else-edge (if has-else-phi (asm-make-label buf) (ir-block-asm-label else-bb)))
              (sym (ecase cc-op
                     (:< 'cl:<) (:<= 'cl:<=) (:> 'cl:>) (:>= 'cl:>=) (:= 'cl:=) (:/= 'cl:/=))))
         (let ((big-fn (> (length (ir-func-blocks fn)) 64)))
           (if b-const
               (progn
                 (if big-fn
                     (progn (emit-tst-imm buf ra 1) (emit-b-cond buf +cc-ne+ slow-lbl))
                     (emit-tbnz buf ra 0 slow-lbl))
                 (emit-cmp-imm buf ra b-const))
               (let ((rb (val-gp-reg ctx b +reg-tmp1+)))
                 (emit-orr-reg buf +reg-tmp0+ ra rb)
                 (if big-fn
                     (progn (emit-tst-imm buf +reg-tmp0+ 1) (emit-b-cond buf +cc-ne+ slow-lbl))
                     (emit-tbnz buf +reg-tmp0+ 0 slow-lbl))
                 (emit-cmp-reg buf ra rb))))
         (emit-b-cond buf (cmp-op-to-arm64-cc cc-op) then-edge)
         (if has-else-phi
             (progn
               (asm-bind-label buf else-edge)
               (emit-phi-moves-for-edge ctx bb else-bb)
               (unless (and (not has-then-phi) (eq else-bb nxt))
                 (emit-b buf (ir-block-asm-label else-bb))))
             (unless (and (not has-then-phi) (eq else-bb nxt))
               (emit-b buf else-edge)))
         (when has-then-phi
           (asm-bind-label buf then-edge)
           (emit-phi-moves-for-edge ctx bb then-bb)
           (unless (eq then-bb nxt)
             (emit-b buf (ir-block-asm-label then-bb))))
         (push (lambda ()
                 (asm-bind-label buf slow-lbl)
                 (emit-cold-stub-call ctx insn
                                      (lambda () (emit-setup-call-args ctx (list a b)))
                                      2 sym +reg-tmp0+)
                 (emit-cmp-reg buf +reg-tmp0+ +reg-nil+)
                 (emit-b-cond buf +cc-ne+ then-edge)
                 (emit-b buf else-edge))
               (cg-ctx-cold-stubs ctx))))

      (:ret
       (let ((v0 (first args)))
         (if (mv-live-from-prev-p ctx v0 insn)
             (emit-epilogue ctx nil)
             (let ((ra (val-gp-reg ctx v0 0)))
               (emit-mov-reg buf 0 ra)
               (emit-epilogue ctx t)))))

      (:ret-mv
       (let ((n (length args)))
         (cond
           ((= n 0)
            (emit-mov-reg buf 0 +reg-nil+)
            (emit-mov-imm buf +reg-nargs+ 0))
           (t
            (when (> n 4)
              (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-mv-buf+)
              (loop for i from 4 below n for a in (nthcdr 4 args) do
                (let ((r (val-gp-reg ctx a +reg-tmp0+)))
                  (emit-str-imm buf r +reg-tmp1+ (* 8 (- i 4))))))
            (let ((pairs nil))
              (loop for i from 0 below (min n 4) for a in args do
                (when (ir-val-loc a) (push (cons (list :gp i) (ir-val-loc a)) pairs)))
              (when pairs (emit-parallel-moves ctx pairs nil)))
            (emit-mov-imm buf +reg-nargs+ n)))
         (emit-epilogue ctx nil)))

      (t (error "ARM64 codegen: unhandled IR op ~S" op)))))

;;; Fixup :call in emit-insn (clean unified parallel move for x7 + x0..x5!)
(defun emit-general-call-insn (ctx insn)
  (let* ((buf (cg-ctx-buf ctx))
         (args (ir-insn-args insn))
         (dst (ir-insn-dst insn))
         (fn-v (first args))
         (call-args (cdr args))
         (n (length call-args))
         (sb 0))
    (when (> n 6)
      (let* ((n-extra (- n 6))
             (aligned (align16 (* 8 n-extra))))
        (setf sb aligned)
        (emit-sub-sp buf aligned)
        (loop for i from 6 below n for v in (nthcdr 6 call-args) do
          (let ((r (val-gp-reg ctx v +reg-tmp1+)))
            (emit-str-imm buf r +reg-sp+ (* 8 (- i 6)))))))
    (let ((pairs nil))
      (when (ir-val-loc fn-v)
        (push (cons (list :gp +reg-fn+) (ir-val-loc fn-v)) pairs))
      (loop for i from 0 below (min n 6) for v in call-args do
        (when (ir-val-loc v) (push (cons (list :gp i) (ir-val-loc v)) pairs)))
      (when pairs (emit-parallel-moves ctx pairs nil)))
    (emit-mov-imm buf +reg-nargs+ n)
    (unless (type-subtypep (ir-val-type fn-v) :function)
      (emit-coerce-fn-reg ctx))
    (emit-ldur buf +reg-tmp0+ +reg-fn+ 3) ; fn->entry
    (emit-blr buf +reg-tmp0+)
    (when (> sb 0) (emit-add-sp buf sb))
    (when dst (store-gp-dst ctx dst 0))))

;;; ============================================================================
;;; Master Codegen Driver -> compiled-unit
;;; ============================================================================

(defun %insn-in-list-p (insn lst)
  (declare (optimize (speed 3) (safety 0)))
  (dolist (x lst nil)
    (when (eq x insn) (return t))))

(defun emit-block-insns (ctx bb handled-entry-args)
  "Emit all instructions in basic block BB, batching consecutive :cons and :bind-special clusters."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((fn (cg-ctx-fn ctx))
         (buf (cg-ctx-buf ctx))
         (insns (ir-block-insns bb))
         (ninsns (length insns))
         (ii 0))
    (declare (type fixnum ninsns ii))
    (loop while (< ii ninsns) do
      (let ((insn (aref insns ii)))
        (cond
          ((or (ir-insn-dead-p insn) (and handled-entry-args (%insn-in-list-p insn handled-entry-args)))
           (incf ii))
          ((eq (ir-insn-op insn) :cons)
           (let ((j ii)
                 (last-cons ii)
                 (cons-count 0))
             (declare (type fixnum j last-cons cons-count))
             (loop while (and (< j ninsns) (< cons-count 16)) do
               (let* ((ins (aref insns j))
                      (iop (ir-insn-op ins)))
                 (cond
                   ((or (ir-insn-dead-p ins) (and handled-entry-args (%insn-in-list-p ins handled-entry-args)))
                    (incf j))
                   ((eq iop :cons)
                    (incf cons-count)
                    (setf last-cons j)
                    (incf j))
                   ((or (case iop ((:const-nil :const-t :const-tagged :const-i64) t) (otherwise nil))
                        (and (eq iop :const-pool)
                             (integerp (ir-insn-aux ins))
                             (<= (the fixnum (ir-insn-aux ins)) 4091)))
                    (incf j))
                   (t (return)))))
             (if (>= cons-count 2)
                 (let ((total-bytes (* 16 cons-count))
                       (mask0 (fn-live-tagged-mask fn insn))
                       (slow-lbl (asm-make-label buf))
                       (done-lbl (asm-make-label buf)))
                   ;; Single upfront heap check for all CONS-COUNT cells (100% GC-exact using first-cons mask)!
                   (emit-add-imm buf +reg-tmp0+ +reg-alloc+ total-bytes)
                   (emit-cmp-reg buf +reg-tmp0+ +reg-alloc-end+)
                   (emit-b-cond buf +cc-hi+ slow-lbl)
                   (asm-bind-label buf done-lbl)
                   (push (lambda ()
                           (asm-bind-label buf slow-lbl)
                           (emit-mov-imm buf +reg-tmp1+
                                         (logior (ash (logand mask0 #xFFFFFFFF) 32) total-bytes))
                           (emit-ldr-imm buf +reg-tmp0+ +reg-thread+ +th-gc-tramp+)
                           (emit-blr buf +reg-tmp0+)
                           (emit-mov-reg buf +reg-alloc+ +reg-tmp0+)
                           (emit-b buf done-lbl))
                         (cg-ctx-cold-stubs ctx))
                   (loop for k fixnum from ii to last-cons do
                     (let ((ins (aref insns k)))
                       (unless (or (ir-insn-dead-p ins) (and handled-entry-args (%insn-in-list-p ins handled-entry-args)))
                         (if (eq (ir-insn-op ins) :cons)
                             (let* ((cargs (ir-insn-args ins))
                                    (cdst (ir-insn-dst ins))
                                    (ra (val-gp-reg ctx (first cargs) 14))
                                    (rb (val-gp-reg ctx (second cargs) 15))
                                    (rd (dst-gp-reg cdst +reg-tmp0+)))
                               (emit-stp-post buf ra rb +reg-alloc+ 16)
                               (emit-sub-imm buf rd +reg-alloc+ (- 16 +tag-cons+))
                               (store-gp-dst ctx cdst rd))
                             (emit-insn ctx bb ins)))))
                   (setf ii (1+ last-cons)))
                 (progn
                   (emit-insn ctx bb insn)
                   (incf ii)))))
          ((eq (ir-insn-op insn) :bind-special)
           (let ((j ii)
                 (last-bind ii)
                 (bind-count 0))
             (declare (type fixnum j last-bind bind-count))
             (loop while (and (< j ninsns) (< bind-count 32)) do
               (let* ((ins (aref insns j))
                      (iop (ir-insn-op ins)))
                 (cond
                   ((or (ir-insn-dead-p ins) (and handled-entry-args (%insn-in-list-p ins handled-entry-args)))
                    (incf j))
                   ((eq iop :bind-special)
                    (incf bind-count)
                    (setf last-bind j)
                    (incf j))
                   ((or (case iop ((:const-nil :const-t :const-tagged :const-i64) t) (otherwise nil))
                        (and (eq iop :const-pool)
                             (integerp (ir-insn-aux ins))
                             (<= (the fixnum (ir-insn-aux ins)) 4091)))
                    (incf j))
                   (t (return)))))
             (if (>= bind-count 2)
                 (let ((bind-off 0))
                   (declare (type fixnum bind-off))
                   (emit-ldr-imm buf +reg-tmp1+ +reg-thread+ +th-bind-ptr+)
                   (loop for k fixnum from ii to last-bind do
                     (let ((ins (aref insns k)))
                       (unless (or (ir-insn-dead-p ins) (and handled-entry-args (%insn-in-list-p ins handled-entry-args)))
                         (if (eq (ir-insn-op ins) :bind-special)
                             (let* ((bargs (ir-insn-args ins))
                                    (rsym (val-gp-reg ctx (first bargs) 14))
                                    (rval (val-gp-reg ctx (second bargs) 15)))
                               (emit-ldur buf +reg-tmp0+ rsym 1)
                               (emit-stp buf rsym +reg-tmp0+ +reg-tmp1+ bind-off)
                               (emit-stur buf rval rsym 1)
                               (incf bind-off 16))
                             (emit-insn ctx bb ins)))))
                   (emit-add-imm buf +reg-tmp1+ +reg-tmp1+ bind-off)
                   (emit-str-imm buf +reg-tmp1+ +reg-thread+ +th-bind-ptr+)
                   (setf ii (1+ last-bind)))
                 (progn
                   (emit-insn ctx bb insn)
                   (incf ii)))))
          ((eq (ir-insn-op insn) :call)
           (emit-general-call-insn ctx insn)
           (incf ii))
          (t
           (emit-insn ctx bb insn)
           (incf ii)))))))

(defun precreate-local-func-labels (fn buf)
  "Recursively pre-create asm-fast-entry-label for all lifted local functions in FN."
  (declare (optimize (speed 3) (safety 0)))
  (dolist (lf (ir-func-local-funcs fn))
    (setf (ir-func-asm-entry-label lf) (asm-make-label buf)
          (ir-func-asm-fast-entry-label lf) (asm-make-label buf))
    (precreate-local-func-labels lf buf)))

(defun emit-func-into-buf (fn buf)
  "Emit FN, its cold stubs, and all its lifted local functions into shared asm-buf BUF."
  (declare (optimize (speed 3) (safety 0)))
  (let ((ctx (compute-frame-layout fn buf)))
    ;; First recursively compile all nested closures and intern their compiled-units in const pool!
    (dolist (sf (ir-func-sub-funcs fn))
      (let* ((sub-unit (codegen-ir-func sf))
             (cidx (ir-add-const fn sub-unit)))
        (setf (gethash sf (cg-ctx-sub-unit-map ctx)) cidx)))
    ;; Pre-create asm-labels for all basic blocks
    (let ((blocks (ir-func-blocks fn))
          (entry-bb (ir-func-entry-block fn)))
      (loop for bb across blocks do
        (setf (ir-block-asm-label bb) (asm-make-label buf)))
      (compute-mv-phis ctx)
      ;; Emit prologue
      (emit-prologue ctx)
      ;; Emit basic blocks in RPO order!
      (let ((nblocks (length blocks)))
        (declare (type fixnum nblocks))
        (loop for bi fixnum from 0 below nblocks
              for bb = (aref blocks bi) do
          (setf (cg-ctx-next-bb ctx)
                (if (< (1+ bi) nblocks) (aref blocks (1+ bi)) nil))
          (asm-bind-label buf (ir-block-asm-label bb))
          ;; In entry block when x0..x6 are not saved to stack, sanitize :opt-arg regs in-place
          ;; and emit all register :arg/:opt-arg/:nargs moves in parallel!
          (let ((handled-entry-args nil))
            (when (and (eq bb entry-bb) (not (ir-func-needs-arg-save-p fn)))
              (let ((arg-pairs nil))
                (loop for insn across (ir-block-insns bb) do
                  (unless (ir-insn-dead-p insn)
                    (let ((op (ir-insn-op insn)))
                      (cond
                        ((and (eq op :arg) (< (the fixnum (ir-insn-aux insn)) 6))
                         (let ((dloc (and (ir-insn-dst insn) (ir-val-loc (ir-insn-dst insn)))))
                           (when dloc
                             (push (cons dloc (list :gp (ir-insn-aux insn))) arg-pairs))
                           (push insn handled-entry-args)))
                        ((and (eq op :opt-arg) (< (the fixnum (ir-insn-aux insn)) 6))
                         (let ((idx (ir-insn-aux insn))
                               (dloc (and (ir-insn-dst insn) (ir-val-loc (ir-insn-dst insn)))))
                           (emit-cmp-imm buf +reg-nargs+ idx)
                           (emit-csel buf idx idx +reg-nil+ +cc-hi+)
                           (when dloc
                             (push (cons dloc (list :gp idx)) arg-pairs))
                           (push insn handled-entry-args)))
                        ((eq op :nargs)
                         (let ((dloc (and (ir-insn-dst insn) (ir-val-loc (ir-insn-dst insn)))))
                           (when dloc
                             (push (cons dloc (list :gp +reg-nargs+)) arg-pairs))
                           (push insn handled-entry-args)))))))
                (when arg-pairs
                  (emit-parallel-moves ctx arg-pairs nil))))
            (emit-block-insns ctx bb handled-entry-args))))
      ;; Emit out-of-line cold stubs (GC alloc slow paths, generic arithmetic fallbacks, catch pads)
      (dolist (stub (nreverse (cg-ctx-cold-stubs ctx)))
        (funcall stub)))
    ;; Emit all lifted local functions into the same asm-buf!
    (dolist (lf (ir-func-local-funcs fn))
      (emit-func-into-buf lf buf))))

(defun count-ir-func-insns (fn)
  (let ((n 0))
    (declare (type fixnum n))
    (loop for bb across (ir-func-blocks fn) do
      (incf n (length (ir-block-insns bb))))
    (dolist (lf (ir-func-local-funcs fn))
      (incf n (the fixnum (count-ir-func-insns lf))))
    n))

(defun codegen-ir-func (fn)
  "Compile register-allocated FN (and all nested closures & lifted local funcs) into a compiled-unit."
  (declare (optimize (speed 3) (safety 0)))
  (let ((buf (make-asm-buf)))
    (when (>= (the fixnum (count-ir-func-insns fn)) 300)
      (setf (asm-buf-far-tbz-p buf) t))
    (precreate-local-func-labels fn buf)
    (emit-func-into-buf fn buf)
    ;; Finalize machine code bytes (consts includes all constants added by fn & lifted local funcs)!
    (make-compiled-unit :name (ir-func-name fn)
                        :debug-info (if (ir-func-docstring fn)
                                        (vector (ir-func-name fn) (ir-func-docstring fn))
                                        (ir-func-name fn))
                        :bytes (asm-finalize buf)
                        :consts (copy-seq (ir-func-consts fn))
                        :env-count (ir-func-env-count fn))))

(defun compile-lambda-to-unit (name ll body &optional (env (make-comp-env :speed *compile-speed*
                                                                          :safety *compile-safety*
                                                                          :debug *compile-debug*)))
  "End-to-end compile (lambda ll . body) -> compiled-unit!"
  (multiple-value-bind (ir-fn _) (compile-lambda name ll body env)
    (declare (ignore _))
    (optimize-ir-func ir-fn)
    (regalloc-ir-func ir-fn)
    (codegen-ir-func ir-fn)))
