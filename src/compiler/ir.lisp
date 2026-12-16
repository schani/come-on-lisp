;;;; Come On Lisp — SSA Intermediate Representation (IR)

(in-package #:col-comp)

;; Thread ABI shared by compiled polls and the native runtime.
(defconstant col-abi::+th-safepoint+ 256)
(defconstant col-abi::+th-safepoint-tramp+ 264)
(defconstant col-abi::+th-waiter+ 272)
(defconstant col-abi::+th-stack-limit+ 280)
(defconstant col-abi::+th-stack-state+ 288) ; 0 armed, 1 deferred native fault, 2 signaling
(defconstant col-abi::+th-altstack+ 296)
(defconstant col-abi::+th-stack-guard+ 304)
(defconstant col-abi::+stack-page+ 16384)
(defconstant col-abi::+th-wake-semaphore+ 320)
(defconstant col-abi::+th-underflow-trap+ 328) ; desired FPCR UFE bit
(defconstant col-abi::+th-libm-fpsr+ 336)
(defconstant col-abi::+th-defer+ 344) ; nonzero while safepoints must not switch threads
(defconstant col-abi::+th-size+ 352)

(defconstant +col-fixnum-min+ (- (ash 1 62)))
(defconstant +col-fixnum-max+ (1- (ash 1 62)))

(defun range-fits-fixnum-p (lo hi)
  (and (integerp lo) (integerp hi)
       (>= lo +col-fixnum-min+)
       (<= hi +col-fixnum-max+)))

(defun ir-const-int (v)
  (and v (ir-val-const-p v) (integerp (ir-val-const-val v)) (ir-val-const-val v)))

(defun ir-val-in-range-p (v lo hi)
  (and v (ir-val-lo v) (ir-val-hi v) (<= lo (ir-val-lo v) (ir-val-hi v) hi)))

(defstruct (ir-val (:constructor %make-ir-val (id rep type)))
  (id 0 :type fixnum)
  (rep :tagged)          ; :tagged | :i64 | :f64 | :f32
  (type :top)            ; compiler type keyword
  (def nil)              ; defining ir-insn or nil
  (const-p nil)
  (const-val nil)
  (lo nil)               ; sound integer lower bound (inclusive) or nil
  (hi nil)               ; sound integer upper bound (inclusive) or nil
  (nonneg-float-p nil)   ; T when provably >= 0 and non-NaN float
  (loc nil)              ; physical location assigned by regalloc
  (fixed-length nil)      ; declared simple-vector length at this definition
  (uses nil))            ; optional use list / count

(defstruct (ir-insn (:constructor %make-ir-insn (op dst args aux block)))
  (id 0 :type fixnum)    ; instruction index for live intervals
  (op nil)
  (dst nil)
  (args nil)
  (aux nil)
  (block nil)
  (dead-p nil))

(defstruct (ir-block (:constructor %make-ir-block (id name)))
  (id 0 :type fixnum)
  (name nil)
  (insns (make-array 16 :adjustable t :fill-pointer 0))
  (preds nil)
  (succs nil)
  (idom nil)
  (dom-children nil)
  (df nil)
  (rpo-num -1 :type fixnum)
  (loop-depth 0 :type fixnum)
  (safepoint-p nil)
  (safepoint-roots nil)
  (asm-label nil)
  (terminated-p nil))

(defstruct (ir-func (:constructor %make-ir-func (name)))
  (name nil)
  (lambda-list nil)
  (docstring nil)
  (params nil)                ; list of ir-val for required/entry params
  (min-args 0 :type fixnum)
  (max-args 0)                ; fixnum or nil (if &rest/&key)
  (has-varargs-p nil)         ; true if &optional/&rest/&key
  (needs-arg-save-p nil)      ; true if &rest/&key or &optional with max-args > 6 (requires x0..x6 stack save)
  (entry-block nil)
  (blocks (make-array 16 :adjustable t :fill-pointer 0))
  (next-val-id 0 :type fixnum)
  (next-block-id 0 :type fixnum)
  (next-var-id 0 :type fixnum)
  (consts (make-array 16 :adjustable t :fill-pointer 0))
  (const-map nil)
  (env-count 0 :type fixnum)
  (sub-funcs nil)             ; compiled inner closures (list of ir-func)
  (local-funcs nil)           ; non-escaping local labels/flet (list of ir-func)
  (parent-func nil)
  (is-local-p nil)
  (local-unboxed-p nil)       ; true if local func uses direct unboxed calling convention
  (param-reps nil)            ; list of :tagged/:i64/:f64/:f32 when local-unboxed-p
  (ret-rep nil)               ; :tagged/:i64/:f64/:f32 when local-unboxed-p (single return)
  (ret-reps nil)              ; list of reps when local-unboxed-p returns 2+ unboxed values
  (speed 2 :type fixnum)
  (safety 1 :type fixnum)
  (debug 1 :type fixnum)
  ;; Filled by regalloc / analysis
  (has-calls-p nil)
  (has-allocs-p nil)
  (has-cold-stubs-p nil)
  (n-tagged-spills 0 :type fixnum)
  (n-unboxed-spills 0 :type fixnum)
  (used-callee-tagged nil)
  (used-callee-unboxed nil)
  (used-callee-fp nil)
  (phi-moves nil)             ; lazy (equal ht): (phi-edge-key pred succ) -> list of (dst-val . src-val)
  (live-tagged-at-insn nil)   ; lazy (eq ht): insn -> bitmask of live tagged GP regs
  (cold-live-regs nil)        ; lazy (eq ht): cold-stub insn -> (tagged-gp unboxed-gp fp)
  (asm-entry-label nil)
  (asm-fast-entry-label nil)
  (asm-body-label nil)
  (minimal-frame-p nil))

(defun local-extra-reg-args-p (fn)
  "Return T if FN is a non-escaping fixed-arity local function passing args 6..9 in x8..x11."
  (and (ir-func-is-local-p fn)
       (not (ir-func-has-varargs-p fn))
       (<= 7 (ir-func-min-args fn) 10)))

(defun local-no-stack-args-p (fn)
  "Return T if FN receives all arguments in registers (never on the stack)."
  (or (local-extra-reg-args-p fn) (ir-func-local-unboxed-p fn)))

(defun local-arg-gp-reg (idx)
  (declare (type fixnum idx))
  (if (< idx 6) idx (+ idx 2))) ; 0..5 -> x0..x5, 6..9 -> x8..x11

(defun mv-preserving-op-p (op)
  (member op '(:unwind-pop :unbind-special :restore-bind-sp :nop)))

(defun phi-edge-key (pred succ)
  (declare (optimize (speed 3) (safety 0)))
  (cons (ir-block-id pred) (ir-block-id succ)))

(defun make-ir-func (name &key (speed 2) (safety 1) (debug 1))
  (let* ((fn (%make-ir-func name))
         (entry (ir-new-block fn :entry)))
    (setf (ir-func-entry-block fn) entry
          (ir-func-speed fn) speed
          (ir-func-safety fn) safety
          (ir-func-debug fn) debug)
    fn))

(defun ir-new-val (fn &key (rep :tagged) (type :top))
  (declare (optimize (speed 3) (safety 0)))
  (let ((id (ir-func-next-val-id fn)))
    (declare (type fixnum id))
    (setf (ir-func-next-val-id fn) (+ id 1))
    (%make-ir-val id rep type)))

(defun ir-new-block (fn &optional (name :bb))
  (declare (optimize (speed 3) (safety 0)))
  (let* ((id (ir-func-next-block-id fn))
         (bb (%make-ir-block id name)))
    (declare (type fixnum id))
    (setf (ir-func-next-block-id fn) (+ id 1))
    (vector-push-extend bb (ir-func-blocks fn))
    bb))

(defun ir-add-const (fn obj)
  "Intern literal OBJ in FN's constant pool; return index."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((consts (ir-func-consts fn))
         (n (length consts))
         (cmap (ir-func-const-map fn)))
    (declare (type fixnum n))
    (flet ((intern-in-ht (ht)
             (or (gethash obj ht)
                 (progn (vector-push-extend obj consts)
                        (setf (gethash obj ht) n)))))
      (if (symbolp obj)
          (let ((sym-ht (and cmap (car cmap))))
            (cond
              (sym-ht (intern-in-ht sym-ht))
              ((< n 12)
               (dotimes (i n)
                 (when (eq (aref consts i) obj) (return-from ir-add-const i)))
               (vector-push-extend obj consts)
               n)
              (t
               (let ((ht (make-hash-table :test 'eq)))
                 (dotimes (i n)
                   (let ((el (aref consts i)))
                     (when (symbolp el) (setf (gethash el ht) i))))
                 (if cmap (setf (car cmap) ht) (setf (ir-func-const-map fn) (cons ht nil)))
                 (intern-in-ht ht)))))
          (intern-in-ht (or (and cmap (cdr cmap))
                            (let ((ht (make-hash-table :test 'eq)))
                              (if cmap (setf (cdr cmap) ht) (setf (ir-func-const-map fn) (cons nil ht)))
                              ht)))))))

(defun ir-terminator-op-p (op)
  (declare (optimize (speed 3) (safety 0)))
  (case op
    ((:br :cond-br :br-cmp :br-cmp-generic :br-fcmp :br-tag :jump-table :ret :ret-mv
      :tail-call :tail-call-sym :tail-call-self :tail-call-local
      :tail-apply-vec :throw :unreachable :br-mask)
     t)))

(defun ir-emit (fn bb op &key dst args aux (rep :tagged) (type :top) (has-dst t))
  "Append an instruction to BB (unless BB is already terminated). Returns DST or insn."
  (declare (optimize (speed 3) (safety 0)))
  (when (ir-block-terminated-p bb)
    (return-from ir-emit (or dst (when has-dst (ir-new-val fn :rep rep :type type)))))
  (let* ((d (or dst (when has-dst (ir-new-val fn :rep rep :type type))))
         (insn (%make-ir-insn op d args aux bb)))
    (when d (setf (ir-val-def d) insn))
    (vector-push-extend insn (ir-block-insns bb))
    (when (ir-terminator-op-p op)
      (setf (ir-block-terminated-p bb) t))
    (or d insn)))

(defun ir-insert-at-front (bb insn)
  "Insert INSN at the front of BB (used for phi-nodes)."
  (let* ((vec (ir-block-insns bb))
         (n (length vec)))
    (vector-push-extend nil vec)
    (replace vec vec :start1 1 :end2 n)
    (setf (aref vec 0) insn)
    (setf (ir-insn-block insn) bb)
    insn))

(defun block-ends-with-br-to-p (pbb target-bb)
  (let* ((pinsns (ir-block-insns pbb))
         (plen (length pinsns)))
    (and (> plen 0)
         (let ((term (aref pinsns (1- plen))))
           (and (eq (ir-insn-op term) :br)
                (eq (ir-insn-aux term) target-bb))))))

(defun ir-insert-at (bb pos insn)
  "Insert INSN into BB at index POS."
  (let* ((vec (ir-block-insns bb))
         (n (length vec)))
    (vector-push-extend nil vec)
    (loop for i from n above pos do
      (setf (aref vec i) (aref vec (1- i))))
    (setf (aref vec pos) insn
          (ir-insn-block insn) bb)
    insn))

(defun ir-insert-before-term (bb insn)
  "Insert INSN right before BB's terminator (or at end if unterminated)."
  (let* ((vec (ir-block-insns bb))
         (n (length vec)))
    (if (and (> n 0) (ir-terminator-op-p (ir-insn-op (aref vec (1- n)))))
        (progn
          (vector-push-extend (aref vec (1- n)) vec)
          (setf (aref vec (1- n)) insn)
          (setf (ir-insn-block insn) bb)
          insn)
        (progn
          (vector-push-extend insn vec)
          (setf (ir-insn-block insn) bb)
          insn))))

(defun ir-emit-before-term (fn bb op args &key dst aux (rep :tagged) (type :top type-p) (has-dst t))
  (let* ((d (or dst (when has-dst (ir-new-val fn :rep rep :type type))))
         (insn (%make-ir-insn op d args aux bb)))
    (when d
      (setf (ir-val-def d) insn)
      (when (and dst type-p) (setf (ir-val-type d) type)))
    (ir-insert-before-term bb insn)
    (or d insn)))

(defun ir-emit-at-front (fn bb op args &key dst aux (rep :tagged) (type :top type-p) (has-dst t))
  (let* ((d (or dst (when has-dst (ir-new-val fn :rep rep :type type))))
         (insn (%make-ir-insn op d args aux bb)))
    (when d
      (setf (ir-val-def d) insn)
      (when (and dst type-p) (setf (ir-val-type d) type)))
    (ir-insert-at-front bb insn)
    (or d insn)))

(defun ir-emit-at (fn bb pos op args &key dst aux (rep :tagged) (type :top type-p) (has-dst t))
  (let* ((d (or dst (when has-dst (ir-new-val fn :rep rep :type type))))
         (insn (%make-ir-insn op d args aux bb)))
    (when d
      (setf (ir-val-def d) insn)
      (when (and dst type-p) (setf (ir-val-type d) type)))
    (ir-insert-at bb pos insn)
    (or d insn)))

(defun ir-dominates-p (a b)
  "Return T if block A dominates block B (requires computed idom)."
  (let ((cur b))
    (loop
      (when (eq cur a) (return t))
      (when (or (null cur) (eq cur (ir-block-idom cur))) (return nil))
      (setf cur (ir-block-idom cur)))))

(defun ir-find-natural-loops (fn)
  "Return an EQ hash table mapping each loop header block to an EQ hash table of its body blocks."
  (let ((loops (make-hash-table :test 'eq)))
    (loop for tail across (ir-func-blocks fn) do
      (dolist (hdr (ir-block-succs tail))
        (when (ir-dominates-p hdr tail)
          (let ((body (or (gethash hdr loops)
                          (let ((ht (make-hash-table :test 'eq)))
                            (setf (gethash hdr ht) t
                                  (gethash hdr loops) ht)
                            ht))))
            (unless (gethash tail body)
              (setf (gethash tail body) t)
              (let ((wl (list tail)))
                (loop while wl do
                  (let ((b (pop wl)))
                    (dolist (p (ir-block-preds b))
                      (unless (gethash p body)
                        (setf (gethash p body) t)
                        (push p wl)))))))))))
    loops))

(defun ir-rebuild-cfg (fn)
  "Recompute preds/succs lists for all blocks in FN from terminators."
  (declare (optimize (speed 3) (safety 0)))
  (let ((blocks (ir-func-blocks fn)))
    (loop for bb across blocks do
      (setf (ir-block-preds bb) nil
            (ir-block-succs bb) nil))
    (flet ((add-edge (bb tgt)
             (when (ir-block-p tgt)
               (let ((sl (ir-block-succs bb))
                     (found nil))
                 (dolist (x sl)
                   (when (eq x tgt) (setf found t) (return)))
                 (unless found
                   (setf (ir-block-succs bb) (cons tgt sl))))
               (let ((pl (ir-block-preds tgt))
                     (found nil))
                 (dolist (x pl)
                   (when (eq x bb) (setf found t) (return)))
                 (unless found
                   (setf (ir-block-preds tgt) (cons bb pl)))))))
      (loop for bb across blocks do
        (let* ((insns (ir-block-insns bb))
               (n (length insns)))
          (declare (type fixnum n))
          (when (> n 0)
            ;; Include any :unwind-push landing blocks in CFG edges!
            (dotimes (i n)
              (let ((insn (aref insns i)))
                (when (and (eq (ir-insn-op insn) :unwind-push)
                           (consp (ir-insn-aux insn)))
                  (add-edge bb (cadr (ir-insn-aux insn))))))
            (let* ((term (aref insns (- n 1)))
                   (op (ir-insn-op term))
                   (aux (ir-insn-aux term)))
              (case op
                (:br (add-edge bb aux))
                (:jump-table
                 (when (consp aux)
                   (add-edge bb (car aux))
                   (loop for tgt across (cdr aux) do (add-edge bb tgt))))
                ((:cond-br :br-cmp :br-cmp-generic :br-fcmp :br-tag :br-mask)
                 (when (consp aux)
                   (if (ir-block-p (car aux))
                       (progn
                         (add-edge bb (car aux))
                         (add-edge bb (cdr aux)))
                       (progn
                         (add-edge bb (cadr aux))
                         (add-edge bb (caddr aux))))))))))))))

(defun ir-compute-rpo (fn)
  "Compute loop-contiguous Reverse Post-Order reachable blocks starting from entry-block.
   Visits loop-exit successors before active-loop-body successors so every natural loop
   stays contiguous in RPO (crucial for linear scan register allocation and code layout)."
  (declare (optimize (speed 3) (safety 0)))
  (ir-rebuild-cfg fn)
  (let* ((entry (ir-func-entry-block fn))
         (nb (ir-func-next-block-id fn))
         (state1 (make-array nb :element-type '(unsigned-byte 8) :initial-element 0))
         (postorder1 nil)
         (n-reach 0)
         (back-edges nil))
    (declare (type fixnum nb n-reach)
             (type (simple-array (unsigned-byte 8) (*)) state1))
    ;; Pass 1: discover DFS back-edges (tail -> hdr) AND compute postorder simultaneously
    ;; state1: 0 = unvisited, 1 = on-stack, 2 = finished
    ;; Visit cold exit blocks (:ret/:ret-mv/:throw/:unreachable) BEFORE hot continuations
    ;; so cold exits end up at the tail of RPO and hot paths fall through without taken branches.
    (labels ((cold-exit-p (b)
               (let* ((ins (ir-block-insns b)) (ni (length ins)))
                 (and (> ni 0)
                      (or (member (ir-insn-op (aref ins (- ni 1)))
                                  '(:ret :ret-mv :throw :unreachable))
                          (and (>= ni 2)
                               (let ((prev (aref ins (- ni 2))))
                                 (and (eq (ir-insn-op prev) :call-sym)
                                      (member (ir-insn-aux prev)
                                              '(cl:error cl-user::%case-type-error)))))))))
             (visit-succ (bb s)
               (let ((st (aref state1 (ir-block-id s))))
                 (declare (type fixnum st))
                 (cond
                   ((= st 1) (push (cons bb s) back-edges))
                   ((= st 0) (dfs1 s)))))
             (dfs1 (bb)
               (let ((id (ir-block-id bb)))
                 (declare (type fixnum id))
                 (setf (aref state1 id) 1)
                 (let ((succs (ir-block-succs bb)))
                   (if (and succs (cdr succs) (null (cddr succs))
                            (not (cold-exit-p (car succs)))
                            (cold-exit-p (cadr succs)))
                       (progn
                         (visit-succ bb (cadr succs))
                         (visit-succ bb (car succs)))
                       (dolist (s succs)
                         (visit-succ bb s))))
                 (setf (aref state1 id) 2)
                 (setf n-reach (+ n-reach 1))
                 (push bb postorder1))))
      (dfs1 entry))
    (let ((postorder postorder1)
          (loop-hdrs nil))
      (when back-edges
        ;; Mark blocks belonging to each back-edge's loop
        (let ((lh (make-array nb :initial-element nil)))
          (declare (type simple-vector lh))
          (setf loop-hdrs lh)
          (flet ((memq-p (item lst)
                   (dolist (x lst nil)
                     (when (eq x item) (return t)))))
            (dolist (edge back-edges)
              (let* ((tail (car edge))
                     (hdr (cdr edge))
                     (hid (ir-block-id hdr))
                     (tid (ir-block-id tail)))
                (declare (type fixnum hid tid))
                (unless (memq-p hdr (svref lh hid))
                  (push hdr (svref lh hid)))
                (unless (memq-p hdr (svref lh tid))
                  (push hdr (svref lh tid))
                  (let ((wl (list tail)))
                    (loop while wl do
                      (let ((b (pop wl)))
                        (unless (eq b hdr)
                          (dolist (p (ir-block-preds b))
                            (let ((pid (ir-block-id p)))
                              (declare (type fixnum pid))
                              (when (and (/= (aref state1 pid) 0)
                                         (not (memq-p hdr (svref lh pid))))
                                (push hdr (svref lh pid))
                                (push p wl))))))))))))
          ;; Pass 2: RPO DFS visiting lower active-loop-depth successors FIRST
          (let ((state2 (make-array nb :element-type '(unsigned-byte 8) :initial-element 0)))
            (declare (type (simple-array (unsigned-byte 8) (*)) state2))
            (setf postorder nil)
            (labels ((active-depth (s)
                       (let ((cnt 0))
                         (declare (type fixnum cnt))
                         (dolist (h (svref lh (ir-block-id s)) cnt)
                           (when (= (aref state2 (ir-block-id h)) 1)
                             (setf cnt (+ cnt 1))))))
                     (dfs2 (bb)
                       (let ((id (ir-block-id bb)))
                         (declare (type fixnum id))
                         (when (= (aref state2 id) 0)
                           (setf (aref state2 id) 1)
                           (let ((succs (ir-block-succs bb)))
                             (cond
                               ((null succs) nil)
                               ((null (cdr succs))
                                (dfs2 (car succs)))
                               ((null (cddr succs))
                                (let ((s0 (car succs))
                                      (s1 (cadr succs)))
                                  (if (> (the fixnum (active-depth s0))
                                         (the fixnum (active-depth s1)))
                                      (progn (dfs2 s1) (dfs2 s0))
                                      (progn (dfs2 s0) (dfs2 s1)))))
                               (t
                                (dolist (s (sort (copy-list succs) #'< :key #'active-depth))
                                  (dfs2 s)))))
                           (setf (aref state2 id) 2)
                           (push bb postorder)))))
              (dfs2 entry)))))
      (let* ((old-blocks (ir-func-blocks fn))
             (all-reachable (= n-reach (the fixnum (length old-blocks))))
             (new-blocks old-blocks))
        (setf (fill-pointer new-blocks) 0)
        (let ((idx 0))
          (declare (type fixnum idx))
          (dolist (bb postorder)
            (setf (ir-block-rpo-num bb) idx
                  (ir-block-loop-depth bb)
                  (if loop-hdrs (length (svref (the simple-vector loop-hdrs) (ir-block-id bb))) 0))
            (vector-push-extend bb new-blocks)
            (setf idx (+ idx 1))))
        ;; Filter preds to reachable blocks only (skip if all blocks were reachable!)
        (unless all-reachable
          (loop for bb across new-blocks do
            (let ((kept nil))
              (dolist (p (ir-block-preds bb))
                (when (/= (aref state1 (ir-block-id p)) 0)
                  (push p kept)))
              (setf (ir-block-preds bb) (nreverse kept)))))
        new-blocks))))

(defun ir-rewrite-block-target (bb old-tgt new-tgt)
  "Rewrite terminator target OLD-TGT -> NEW-TGT in BB."
  (let* ((insns (ir-block-insns bb))
         (n (length insns))
         (term (and (> n 0) (aref insns (1- n)))))
    (when term
      (let ((op (ir-insn-op term))
            (aux (ir-insn-aux term)))
        (cond
          ((eq op :br)
           (when (eq aux old-tgt) (setf (ir-insn-aux term) new-tgt)))
          ((eq op :jump-table)
           (when (eq (car aux) old-tgt) (setf (car aux) new-tgt))
           (let ((vec (cdr aux)))
             (dotimes (i (length vec))
               (when (eq (svref vec i) old-tgt)
                 (setf (svref vec i) new-tgt)))))
          ((member op '(:cond-br :br-cmp :br-cmp-generic :br-fcmp :br-tag :br-mask))
           (cond
             ((and (consp aux) (ir-block-p (car aux)))
              (when (eq (car aux) old-tgt) (setf (car aux) new-tgt))
              (when (eq (cdr aux) old-tgt) (setf (cdr aux) new-tgt)))
             ((and (consp aux) (listp aux) (>= (length aux) 3))
              (when (eq (second aux) old-tgt) (setf (second aux) new-tgt))
              (when (eq (third aux) old-tgt) (setf (third aux) new-tgt))))))))))

(defun ir-print-func (fn &optional (stream *standard-output*))
  "Pretty-print SSA IR for debugging."
  (format stream "~%=== IR FUNC ~S (params=~D, env=~D, speed=~D safety=~D) ===~%"
          (ir-func-name fn) (length (ir-func-params fn))
          (ir-func-env-count fn) (ir-func-speed fn) (ir-func-safety fn))
  (loop for bb across (ir-func-blocks fn) do
    (format stream "  B~D (~A) preds=~A succs=~A:~%"
            (ir-block-id bb) (ir-block-name bb)
            (mapcar #'ir-block-id (ir-block-preds bb))
            (mapcar #'ir-block-id (ir-block-succs bb)))
    (loop for insn across (ir-block-insns bb) do
      (unless (ir-insn-dead-p insn)
        (format stream "    ")
        (when (ir-insn-dst insn)
          (let ((d (ir-insn-dst insn)))
            (format stream "v~D:~A[~A] = " (ir-val-id d) (ir-val-rep d) (ir-val-type d))))
        (format stream "~A" (ir-insn-op insn))
        (dolist (a (ir-insn-args insn))
          (format stream " v~D" (ir-val-id a)))
        (when (ir-insn-aux insn)
          (let ((aux (ir-insn-aux insn)))
            (format stream " {~A}"
                    (cond
                      ((ir-block-p aux)
                       (format nil "B~D" (ir-block-id aux)))
                      ((ir-func-p aux)
                       (format nil "FN:~S" (ir-func-name aux)))
                      ((and (consp aux) (ir-block-p (car aux)) (ir-block-p (cdr aux)))
                       (format nil "B~D/B~D"
                               (ir-block-id (car aux))
                               (ir-block-id (cdr aux))))
                      ((and (consp aux) (consp (cdr aux)) (consp (cddr aux)) (null (cdddr aux))
                            (ir-block-p (second aux)) (ir-block-p (third aux)))
                       (format nil "~A B~D/B~D" (first aux)
                               (ir-block-id (second aux))
                               (ir-block-id (third aux))))
                      ((eq (ir-insn-op insn) :phi)
                       (format nil "~{(B~D->v~D)~^ ~}"
                               (loop for (p . v) in aux append (list (ir-block-id p) (ir-val-id v)))))
                      (t (let ((*print-circle* t) (*print-level* 2))
                           (format nil "~S" aux)))))))
        (format stream "~%")))))
