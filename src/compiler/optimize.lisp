;;;; Come On Lisp — Optimizing SSA Middle-End
;;;; Passes:
;;;;   1. Dominators & Dominance Frontiers (Cooper-Harvey-Kennedy)
;;;;   2. mem2reg (Local Variable -> Minimal SSA Phi Promotion)
;;;;   3. Self-Tail-Call-to-Loop Conversion
;;;;   4. Type Propagation & Generic Op Specialization
;;;;   5. Representation Selection (Unboxed i64 / f64 Loops & Box/Unbox Elimination)
;;;;   6. Constant Folding, Strength Reduction, FMA Fusion & Compare-Branch Fusion
;;;;   7. CSE/GVN & Dead Code Elimination (DCE)

(in-package #:col-comp)

;;; ============================================================================
;;; Utilities: Value Substitution & Pure-Instruction Classification
;;; ============================================================================

(defun ir-replace-uses (fn old-val new-val)
  "Replace all uses of OLD-VAL with NEW-VAL across FN."
  (when (eq old-val new-val) (return-from ir-replace-uses))
  (loop for bb across (ir-func-blocks fn) do
    (loop for insn across (ir-block-insns bb) do
      (unless (ir-insn-dead-p insn)
        (if (eq (ir-insn-op insn) :phi)
            ;; Phi args are stored as alist ((pred-bb . val) ...) in aux!
            (dolist (pair (ir-insn-aux insn))
              (when (eq (cdr pair) old-val)
                (setf (cdr pair) new-val)))
            (let ((args (ir-insn-args insn)))
              (loop for cell on args do
                (when (eq (car cell) old-val)
                  (setf (car cell) new-val)))))))))

(defun ir-apply-replacements (fn repl)
  "Apply all value replacements in flat simple-vector REPL (val-id -> new ir-val) in one O(N) pass."
  (declare (optimize (speed 3) (safety 0)))
  (let ((n (length repl)))
    (declare (type fixnum n) (type simple-vector repl))
    (labels ((resolve (v)
               (let ((cur v))
                 (loop
                   (let* ((id (ir-val-id cur))
                          (nxt (and (< id n) (svref repl id))))
                     (declare (type fixnum id))
                     (if (and nxt (not (eq nxt cur)))
                         (setf cur nxt)
                         (return cur)))))))
      (loop for bb across (ir-func-blocks fn) do
        (loop for insn across (ir-block-insns bb) do
          (unless (ir-insn-dead-p insn)
            (if (eq (ir-insn-op insn) :phi)
                (dolist (pair (ir-insn-aux insn))
                  (let* ((v (cdr pair))
                         (id (ir-val-id v)))
                    (declare (type fixnum id))
                    (when (and (< id n) (svref repl id))
                      (setf (cdr pair) (resolve v)))))
                (let ((args (ir-insn-args insn)))
                  (loop for cell on args do
                    (let* ((v (car cell))
                           (id (ir-val-id v)))
                      (declare (type fixnum id))
                      (when (and (< id n) (svref repl id))
                        (setf (car cell) (resolve v)))))))))))))

(defun ir-insn-pure-p (op)
  (declare (optimize (speed 3) (safety 0)))
  (case op
    ((:const-nil :const-t :const-tagged :const-i64 :const-f64 :const-f32
      :const-pool :arg :opt-arg :nargs :rest-list :rest-length :arg-dyn-idx :env-ref :make-closure :phi :copy :mv-ref
      :cons :alloc-complex :complex-part :alloc-sized-sv :alloc-small-string :box-fixnum :unbox-fixnum :box-f64 :unbox-f64 :box-f32 :unbox-f32
      :dyadic-denominator :fixnum-length :i64->f64 :i64->f32 :f64->i64 :f32->f64 :f64->f32
      :umulh :imsub :iadd :isub :imul :ineg :iand :ior :ixor :inot :ishl :ishl-imm :ishr :ishr-imm
      :iash :imod :icmp :icmp-bool :matrix-storage :matrix-columns :integer-low-word :box-s64 :box-u64
      :simple-vector-limit :row-major-storage :word-ash :iushr-imm :f32-add :f32-sub :f32-mul :fmul-rounded
      :fadd :fsub :fmul :fdiv :fmadd :fmsub :fneg :fabs :fsqrt :fsin :fcos :fatan2 :fexp :flog :fpow :fcmp :fcmp-bool
      :eq :eq-imm :nullp :fixnump :consp :listp :symbolp :funcp :instancep :otherp
      :subtag-eq :tag-of :widetag-of :hdr-data :box-char :unbox-char
      :sym-name :inst-layout :struct-layout :vlen :global-roots
      :fixnum->dfloat :dfloat->fixnum :sfloat->dfloat :dfloat->sfloat
      :df-add :df-sub :df-mul :df-div :df-sqrt :df-abs :df-neg :df-cmp
      :fx-mul :fx-and :fx-ior :fx-xor :fx-not :fx-ash :obj-bits :fixnum-field :integer-range-p :matrix-rows :alloc-small-array :other-widetag-p
      :fsinf :fcosf :alloc-sized-f64 :fsinh :flog1p :mv-save-all :mv-restore-all :structure-match :imadd :iadd-shifted)
     t)
    (otherwise nil)))

(defun ir-compact-block (bb)
  "Remove instructions marked dead-p from BB in place (zero allocation)."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((insns (ir-block-insns bb))
         (n (length insns))
         (w 0))
    (declare (type fixnum n w))
    (dotimes (r n)
      (let ((insn (aref insns r)))
        (unless (ir-insn-dead-p insn)
          (unless (= w r)
            (setf (aref insns w) insn))
          (setf w (+ w 1)))))
    (unless (= w n)
      (setf (fill-pointer insns) w))))

;;; ============================================================================
;;; Pass 1: Dominators & Dominance Frontiers (Cooper, Harvey, Kennedy 2001)
;;; ============================================================================

(defun ir-compute-dominators (fn)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((blocks (ir-compute-rpo fn))
         (n (length blocks))
         (entry (ir-func-entry-block fn)))
    (declare (type fixnum n))
    (loop for bb across blocks do
      (setf (ir-block-idom bb) nil
            (ir-block-dom-children bb) nil
            (ir-block-df bb) nil))
    (setf (ir-block-idom entry) entry)
    (when (> n 1)
      (labels ((intersect (b1 b2)
                 (let ((f1 b1) (f2 b2))
                   (loop while (not (eq f1 f2)) do
                     (loop while (> (the fixnum (ir-block-rpo-num f1))
                                    (the fixnum (ir-block-rpo-num f2))) do
                       (setf f1 (ir-block-idom f1)))
                     (loop while (> (the fixnum (ir-block-rpo-num f2))
                                    (the fixnum (ir-block-rpo-num f1))) do
                       (setf f2 (ir-block-idom f2))))
                   f1)))
        (let ((changed t))
          (loop while changed do
            (setf changed nil)
            (loop for i of-type fixnum from 1 below n do
              (let* ((b (aref blocks i))
                     (new-idom nil))
                (dolist (p (ir-block-preds b))
                  (when (ir-block-idom p)
                    (setf new-idom (if new-idom (intersect p new-idom) p))))
                (when (and new-idom (not (eq new-idom (ir-block-idom b))))
                  (setf (ir-block-idom b) new-idom
                        changed t)))))))
      ;; Build dom-children
      (loop for i of-type fixnum from 1 below n do
        (let* ((b (aref blocks i))
               (idom (ir-block-idom b)))
          (when idom
            (push b (ir-block-dom-children idom)))))
      ;; Compute dominance frontiers
      (loop for b across blocks do
        (let ((preds (ir-block-preds b)))
          (when (cdr preds)
            (let ((b-idom (ir-block-idom b)))
              (dolist (p preds)
                (let ((runner p))
                  (loop while (and runner (not (eq runner b-idom))) do
                    (let ((df (ir-block-df runner))
                          (found nil))
                      (dolist (x df)
                        (when (eq x b) (setf found t) (return)))
                      (unless found
                        (setf (ir-block-df runner) (cons b df))))
                    (setf runner (ir-block-idom runner))))))))))))

;;; ============================================================================
;;; Pass 2: mem2reg (Promote :var-set / :var-get into Minimal SSA :phi Nodes!)
;;; ============================================================================

(defun ir-mark-single-value-reads (fn)
  ;; A lexical reference has one value. Compiler temporaries also carry the
  ;; results of IF, BLOCK and CATCH, including all their secondary values.
  (let ((assignments (make-array (ir-func-next-var-id fn) :initial-element nil))
        (pending nil))
    (loop for bb across (ir-func-blocks fn) do
      (loop for insn across (ir-block-insns bb)
            for args = (ir-insn-args insn) do
        (case (ir-insn-op insn)
          (:var-set (push (first args) (aref assignments (ir-insn-aux insn))))
          ((:ret :mv-count :mv-save-all :mv-ref) (push (first args) pending))
          (:throw (push (second args) pending)))))
    (loop while pending for def = (ir-val-def (pop pending)) when def do
      (case (ir-insn-op def)
        (:lexical-get (setf (ir-insn-op def) :single-value-get))
        (:var-get
         (let ((id (ir-insn-aux def)))
           (setf pending (nconc (aref assignments id) pending)
                 (aref assignments id) nil)))))))

(defun ir-mem2reg (fn)
  (declare (optimize (speed 3) (safety 0)))
  (when (= (ir-func-next-var-id fn) 0)
    (ir-compute-dominators fn)
    (return-from ir-mem2reg fn))
  (ir-compute-dominators fn)
  (ir-mark-single-value-reads fn)
  (let* ((nvars (ir-func-next-var-id fn))
         (nb-id (ir-func-next-block-id fn))
         (def-blocks (make-array nvars :initial-element nil))
         (phi-var-map nil) ; lazy eq ht: phi-insn -> var-id
         (in-wl-ep nil)
         (has-phi-ep nil))
    (declare (type fixnum nvars nb-id) (type simple-vector def-blocks))
    ;; Collect def blocks for each var-id (:var-set and :unwind-push) in ONE scan!
    (loop for bb across (ir-func-blocks fn) do
      (loop for insn across (ir-block-insns bb) do
        (let ((op (ir-insn-op insn)))
          (cond
            ((eq op :var-set)
             (let* ((vid (ir-insn-aux insn))
                    (cur (svref def-blocks vid)))
               (declare (type fixnum vid))
               (unless (and cur (or (eq (car cur) bb)
                                    (dolist (x (cdr cur) nil)
                                      (when (eq x bb) (return t)))))
                 (setf (svref def-blocks vid) (cons bb cur)))))
            ((eq op :unwind-push)
             (let* ((aux (ir-insn-aux insn))
                    (exit-bb (second aux))
                    (res-vid (third aux)))
               (when (and exit-bb res-vid)
                 (let ((cur (svref def-blocks res-vid)))
                   (unless (and cur (or (eq (car cur) exit-bb)
                                        (dolist (x (cdr cur) nil)
                                          (when (eq x exit-bb) (return t)))))
                     (setf (svref def-blocks res-vid) (cons exit-bb cur)))))))))))
    ;; Insert phi nodes at iterated dominance frontiers (zero hash tables via epoch arrays!)
    (dotimes (vid nvars)
      (let ((dbs (svref def-blocks vid)))
        (when (and dbs
                   (dolist (d dbs nil)
                     (when (ir-block-df d) (return t))))
          (unless in-wl-ep
            (setf in-wl-ep (make-array nb-id :element-type '(signed-byte 64) :initial-element 0)
                  has-phi-ep (make-array nb-id :element-type '(signed-byte 64) :initial-element 0)))
          (let ((stamp (+ vid 1))
                (worklist nil))
            (declare (type fixnum stamp)
                     (type (simple-array (signed-byte 64) (*)) in-wl-ep has-phi-ep))
            (dolist (b dbs)
              (setf (aref in-wl-ep (ir-block-id b)) stamp)
              (push b worklist))
            (loop while worklist do
              (let ((b (pop worklist)))
                (dolist (y (ir-block-df b))
                  (let ((yid (ir-block-id y)))
                    (declare (type fixnum yid))
                    (unless (= (aref has-phi-ep yid) stamp)
                      (setf (aref has-phi-ep yid) stamp)
                      (let* ((dst (ir-new-val fn :rep :tagged :type :top))
                             (phi (%make-ir-insn :phi dst nil nil y)))
                        (unless phi-var-map
                          (setf phi-var-map (make-hash-table :test 'eq)))
                        (setf (ir-val-def dst) phi
                              (gethash phi phi-var-map) vid)
                        (ir-insert-at-front y phi))
                      (unless (= (aref in-wl-ep yid) stamp)
                        (setf (aref in-wl-ep yid) stamp)
                        (push y worklist)))))))))))
    ;; Rename variables via DFS over dominator tree!
    (let ((stacks (make-array nvars :initial-element nil))
          (repl (make-array (ir-func-next-val-id fn) :initial-element nil))
          (has-repl nil)
          (nil-val nil))
      (declare (type simple-vector stacks repl))
      (let* ((entry (ir-func-entry-block fn))
             (nv (ir-new-val fn :rep :tagged :type :null))
             (ninsn (%make-ir-insn :const-nil nv nil nil entry)))
        (setf (ir-val-def nv) ninsn
              (ir-val-const-p nv) t
              (ir-val-const-val nv) nil)
        (ir-insert-at-front entry ninsn)
        (setf nil-val nv))
      (labels ((cur-val (vid)
                 (declare (type fixnum vid))
                 (let ((st (svref stacks vid)))
                   (if st (car st) nil-val)))
               (rename (bb)
                 (let ((pushed-vids nil))
                   (loop for insn across (ir-block-insns bb) do
                     (let ((op (ir-insn-op insn)))
                       (cond
                         ((and phi-var-map (eq op :phi))
                          (let ((vid (gethash insn phi-var-map)))
                            (when vid
                              (push (ir-insn-dst insn) (svref stacks vid))
                              (push vid pushed-vids))))
                         ((eq op :var-set)
                          (let ((vid (ir-insn-aux insn))
                                (val (first (ir-insn-args insn))))
                            (push val (svref stacks vid))
                            (push vid pushed-vids)
                            (setf (ir-insn-dead-p insn) t)))
                         ((member op '(:var-get :lexical-get :single-value-get))
                          (let* ((vid (ir-insn-aux insn))
                                 (dst (ir-insn-dst insn))
                                 (val (cur-val vid)))
                            (if (or (eq op :single-value-get)
                                    (and (not (eq (ir-val-type dst) :top))
                                         (not (type-subtypep (ir-val-type val) (ir-val-type dst)))))
                                (setf (ir-insn-op insn) (if (eq op :single-value-get) :values :copy)
                                      (ir-insn-args insn) (list val)
                                      (ir-insn-aux insn) nil)
                                (progn
                                  (unless (eq dst val)
                                    (setf (svref repl (ir-val-id dst)) val
                                          has-repl t))
                                  (setf (ir-insn-dead-p insn) t))))))))
                   ;; Fill phi operands in successors (only when phis exist, stop at first non-phi!)
                   (when phi-var-map
                     (dolist (succ (ir-block-succs bb))
                       (loop for insn across (ir-block-insns succ)
                             while (eq (ir-insn-op insn) :phi) do
                               (let ((vid (gethash insn phi-var-map)))
                                 (when vid
                                   (push (cons bb (cur-val vid)) (ir-insn-aux insn)))))))
                   ;; Recurse into dominator children
                   (dolist (child (ir-block-dom-children bb))
                     (rename child))
                   ;; Pop stacks
                   (dolist (vid pushed-vids)
                     (pop (svref stacks vid))))))
        (rename (ir-func-entry-block fn))
        (when has-repl
          (ir-apply-replacements fn repl))))
    ;; Compact blocks and eliminate trivial phis (only if phis were placed!)
    (loop for bb across (ir-func-blocks fn) do (ir-compact-block bb))
    (when phi-var-map
      (ir-eliminate-trivial-phis fn)))
  fn)

(defun ir-eliminate-trivial-phis (fn)
  (declare (optimize (speed 3) (safety 0)))
  (let ((changed t)
        (any-changed nil))
    (loop while changed do
      (setf changed nil)
      (let ((repl (make-array (ir-func-next-val-id fn) :initial-element nil)))
        (declare (type simple-vector repl))
        (loop for bb across (ir-func-blocks fn) do
          (loop for insn across (ir-block-insns bb)
                while (eq (ir-insn-op insn) :phi) do
                  (unless (ir-insn-dead-p insn)
                    (let ((dst (ir-insn-dst insn))
                          (unique nil)
                          (trivial t))
                      (dolist (pair (ir-insn-aux insn))
                        (let ((v (cdr pair)))
                          (unless (eq v dst)
                            (cond
                              ((null unique) (setf unique v))
                              ((not (eq unique v)) (setf trivial nil) (return))))))
                      (when (and trivial unique)
                        ;; Resolve unique through repl to avoid any mutual phi cycle!
                        (let ((target unique))
                          (loop
                            (let ((nxt (svref repl (ir-val-id target))))
                              (if (and nxt (not (eq nxt target)))
                                  (setf target nxt)
                                  (return))))
                          (unless (eq target dst)
                            (setf (svref repl (ir-val-id dst)) target
                                  (ir-insn-dead-p insn) t
                                  changed t
                                  any-changed t))))))))
        (when changed
          (ir-apply-replacements fn repl))))
    (when any-changed
      (loop for bb across (ir-func-blocks fn) do (ir-compact-block bb)))))

;;; ============================================================================
;;; Pass 3: Self-Tail-Call-to-Loop Conversion!
;;; ============================================================================

(defun ir-self-tailcall-to-loop (fn)
  "Convert :tail-call-self in fixed-arity functions into a direct loop back-edge with SSA phis!"
  (when (ir-func-has-varargs-p fn) (return-from ir-self-tailcall-to-loop))
  (let ((tail-sites nil))
    (loop for bb across (ir-func-blocks fn) do
      (let* ((insns (ir-block-insns bb))
             (n (length insns)))
        (when (and (> n 0)
                   (let ((last (aref insns (1- n))))
                     (or (eq (ir-insn-op last) :tail-call-self)
                         (and (eq (ir-insn-op last) :tail-call-local)
                              (eq (ir-insn-aux last) fn)
                              (= (length (ir-insn-args last))
                                 (length (ir-func-params fn)))))))
          (push (cons bb (aref insns (1- n))) tail-sites))))
    (unless tail-sites (return-from ir-self-tailcall-to-loop))
    ;; Split entry-block right after all :arg instructions!
    (let* ((entry (ir-func-entry-block fn))
           (entry-insns (ir-block-insns entry))
           (split-idx 0))
      ;; Find index after :const-nil and :arg instructions
      (loop for i from 0 below (length entry-insns)
            for insn = (aref entry-insns i)
            while (member (ir-insn-op insn) '(:arg :const-nil :const-t))
            do (setf split-idx (1+ i)))
      (let* ((loop-hdr (ir-new-block fn :tco-loop))
             (params (ir-func-params fn))
             (param-phis nil))
        ;; Move instructions [split-idx .. end) from entry to loop-hdr
        (loop for i from split-idx below (length entry-insns) do
          (let ((insn (aref entry-insns i)))
            (setf (ir-insn-block insn) loop-hdr)
            (vector-push-extend insn (ir-block-insns loop-hdr))))
        (setf (fill-pointer entry-insns) split-idx)
        (setf (ir-block-terminated-p loop-hdr) (ir-block-terminated-p entry)
              (ir-block-terminated-p entry) nil)
        ;; Update any existing phis in successors of entry that referenced entry -> now loop-hdr!
        (loop for bb across (ir-func-blocks fn) do
          (loop for insn across (ir-block-insns bb) do
            (when (eq (ir-insn-op insn) :phi)
              (dolist (pair (ir-insn-aux insn))
                (when (eq (car pair) entry)
                  (setf (car pair) loop-hdr))))))
        ;; Create phi nodes in loop-hdr for each parameter
        (dolist (p params)
          (let* ((phi-v (ir-new-val fn :rep (ir-val-rep p) :type (ir-val-type p)))
                 (phi (%make-ir-insn :phi phi-v nil (list (cons entry p)) loop-hdr)))
            (setf (ir-val-def phi-v) phi)
            ;; Replace uses of p in all blocks EXCEPT entry with phi-v!
            (loop for bb across (ir-func-blocks fn) do
              (unless (eq bb entry)
                (loop for insn across (ir-block-insns bb) do
                  (if (eq (ir-insn-op insn) :phi)
                      (dolist (pair (ir-insn-aux insn))
                        (when (eq (cdr pair) p) (setf (cdr pair) phi-v)))
                      (loop for cell on (ir-insn-args insn) do
                        (when (eq (car cell) p) (setf (car cell) phi-v)))))))
            (push phi param-phis)))
        (setf param-phis (nreverse param-phis))
        ;; Insert phis at front of loop-hdr
        (dolist (phi (reverse param-phis))
          (ir-insert-at-front loop-hdr phi))
        ;; Entry branches to loop-hdr
        (ir-emit fn entry :br :aux loop-hdr :has-dst nil)
        ;; Rewrite each :tail-call-self into :br loop-hdr + add phi incoming args!
        (dolist (site tail-sites)
          (let* ((bb (car site))
                 (insn (cdr site))
                 (args (ir-insn-args insn)))
            (loop for phi in param-phis for a in args do
              (push (cons bb a) (ir-insn-aux phi)))
            (setf (ir-insn-op insn) :br
                  (ir-insn-dst insn) nil
                  (ir-insn-args insn) nil
                  (ir-insn-aux insn) loop-hdr)))
        (ir-compute-dominators fn)))))

;;; ============================================================================
;;; Pass 4: Type Inference & Generic Operation Specialization
;;; ============================================================================

(defun ir-block-can-reach-without-p (start target avoid)
  "Can START reach TARGET along CFG succs without passing through AVOID?"
  (when (eq start target) (return-from ir-block-can-reach-without-p t))
  (when (eq start avoid) (return-from ir-block-can-reach-without-p nil))
  (let ((visited (make-hash-table :test 'eq))
        (wl (list start)))
    (setf (gethash start visited) t)
    (loop while wl do
      (let ((cur (pop wl)))
        (dolist (s (ir-block-succs cur))
          (when (eq s target) (return-from ir-block-can-reach-without-p t))
          (unless (or (eq s avoid) (gethash s visited))
            (setf (gethash s visited) t)
            (push s wl)))))
    nil))

(defun ir-copy-source (v)
  (loop for def = (ir-val-def v) while (and def (eq (ir-insn-op def) :copy))
        do (setf v (first (ir-insn-args def))))
  v)

(defun ir-phi-induction-range (bb phi-insn)
  "Soundly compute (values lo hi) for a monotonic induction :phi bounded by BB's loop test,
   or a shrinking right-shift :phi (step = (ash dst -c), c > 0)."
  (let ((dst (ir-insn-dst phi-insn))
        (pairs (ir-insn-aux phi-insn)))
    (unless (= (length pairs) 2)
      (return-from ir-phi-induction-range (values nil nil)))
    ;; Identify init edge vs step edge: (+ dst c), (- dst c), or (ash dst -c)
    (let ((init-v nil) (step-pred nil) (step-c nil) (rshift-p nil))
      (dolist (pair pairs)
        (let* ((v (cdr pair))
               (def (and v (ir-val-def v))))
          (cond
            ((and def (member (ir-insn-op def) '(:add-generic :sub-generic :iadd :isub)))
             (let ((a0 (first (ir-insn-args def)))
                   (a1 (second (ir-insn-args def))))
               (cond
                 ((and (eq (ir-copy-source a0) dst) (ir-val-const-p a1) (integerp (ir-val-const-val a1)))
                  (let ((c (if (member (ir-insn-op def) '(:sub-generic :isub))
                               (- (ir-val-const-val a1))
                               (ir-val-const-val a1))))
                    (when (and (/= c 0) (<= -1048576 c 1048576))
                      (setf step-pred (car pair) step-c c))))
                 ((and (eq (ir-copy-source a1) dst) (member (ir-insn-op def) '(:add-generic :iadd))
                       (ir-val-const-p a0) (integerp (ir-val-const-val a0)))
                  (let ((c (ir-val-const-val a0)))
                    (when (and (/= c 0) (<= -1048576 c 1048576))
                      (setf step-pred (car pair) step-c c)))))))
            ((and def (eq (ir-insn-op def) :call-sym) (eq (ir-insn-aux def) 'cl:ash)
                  (= (length (cdr (ir-insn-args def))) 2))
             (let* ((cargs (cdr (ir-insn-args def)))
                    (a0 (first cargs))
                    (a1 (second cargs)))
               (when (and (eq (ir-copy-source a0) dst) (ir-val-const-p a1)
                          (integerp (ir-val-const-val a1))
                          (< (ir-val-const-val a1) 0))
                 (setf step-pred (car pair) rshift-p t)))))))
      (unless step-pred (return-from ir-phi-induction-range (values nil nil)))
      (dolist (pair pairs)
        (unless (eq (car pair) step-pred)
          (setf init-v (cdr pair))))
      (let ((ilo (and init-v (ir-val-lo init-v)))
            (ihi (and init-v (ir-val-hi init-v))))
        (when rshift-p
          ;; Arithmetic right shift shrinks toward 0 (non-neg) or -1 (neg): always stays in bounds!
          (cond
            ((and ilo ihi)
             (return-from ir-phi-induction-range
               (values (if (>= ilo 0) 0 ilo) (if (< ihi 0) -1 ihi))))
            ((and init-v (eq (ir-val-type init-v) :fixnum))
             (return-from ir-phi-induction-range
               (values +col-fixnum-min+ +col-fixnum-max+)))
            (t
             (return-from ir-phi-induction-range (values nil nil)))))
        (unless (and ilo ihi) (return-from ir-phi-induction-range (values nil nil)))
        ;; Inspect BB's terminator for a loop-exit comparison on DST!
        (let* ((insns (ir-block-insns bb))
               (n (length insns))
               (term (and (> n 0) (aref insns (1- n)))))
          (unless (and term (eq (ir-insn-op term) :cond-br))
            (return-from ir-phi-induction-range (values nil nil)))
          (let* ((cval (first (ir-insn-args term)))
                 (cdef (and cval (ir-val-def cval)))
                 (then-bb (car (ir-insn-aux term)))
                 (else-bb (cdr (ir-insn-aux term))))
            (unless (and cdef (member (ir-insn-op cdef) '(:cmp-generic :icmp-bool :icmp)))
              (return-from ir-phi-induction-range (values nil nil)))
            (let* ((ca (first (ir-insn-args cdef)))
                   (cb (second (ir-insn-args cdef)))
                   (cop (ir-insn-aux cdef))
                   (bound nil)
                   (norm-op nil))
              (cond
                ((eq (ir-copy-source ca) dst) (setf bound cb norm-op cop))
                ((eq (ir-copy-source cb) dst)
                 (setf bound ca
                       norm-op (case cop (:< :>) (:<= :>=) (:> :<) (:>= :<=) (:= :=) (:/= :/=)))))
              (unless (and bound norm-op (or (eq (ir-val-type bound) :fixnum)
                                             (and (ir-val-lo bound) (ir-val-hi bound))))
                (return-from ir-phi-induction-range (values nil nil)))
              (let ((invariant (or (ir-val-const-p bound)
                                   (and (ir-val-def bound)
                                    (loop for parent = (ir-block-idom bb) then (ir-block-idom parent)
                                          while (and parent (not (eq parent bb)))
                                          thereis (eq parent (ir-insn-block (ir-val-def bound)))
                                          until (eq parent (ir-block-idom parent))))))
                    (blo (or (ir-val-lo bound) +col-fixnum-min+))
                    (bhi (or (ir-val-hi bound) +col-fixnum-max+))
                    (then-reaches (ir-block-can-reach-without-p then-bb step-pred bb))
                    (else-reaches (ir-block-can-reach-without-p else-bb step-pred bb)))
                (cond
                  ;; Increasing induction variable (step-c > 0)
                  ((> step-c 0)
                   (cond
                     ;; Exit on >= or > (then does not reach step-pred) -> continues when dst <= bhi
                     ((and (member norm-op '(:>= :>)) (not then-reaches) else-reaches)
                      (values ilo (max ihi (+ bhi step-c))))
                     ;; Continue on < or <= (else does not reach step-pred) -> continues when dst <= bhi
                     ((and (member norm-op '(:< :<=)) then-reaches (not else-reaches))
                      (values ilo (max ihi (+ bhi step-c))))
                     ;; Exact step +1 stopping on = bound
                     ((and invariant (= step-c 1) (<= ihi blo)
                           (or (and (eq norm-op :=) (not then-reaches) else-reaches)
                               (and (eq norm-op :/=) then-reaches (not else-reaches))))
                      (values ilo (max ihi bhi)))
                     (t (values nil nil))))
                  ;; Decreasing induction variable (step-c < 0)
                  ((< step-c 0)
                   (cond
                     ((and (member norm-op '(:<= :<)) (not then-reaches) else-reaches)
                      (values (min ilo (+ blo step-c)) ihi))
                     ((and (member norm-op '(:> :>=)) then-reaches (not else-reaches))
                      (values (min ilo (+ blo step-c)) ihi))
                     ((and invariant (= step-c -1) (>= ilo bhi)
                           (or (and (eq norm-op :=) (not then-reaches) else-reaches)
                               (and (eq norm-op :/=) then-reaches (not else-reaches))))
                      (values (min ilo blo) ihi))
                     (t (values nil nil))))
                  (t (values nil nil)))))))))))

(defun simple-1d-vec-type-p (ty)
  (member ty '(:simple-vector :vec-f64 :vec-f32 :vec-i64 :vec-u64
               :vec-i32 :vec-u32 :vec-i8 :vec-u8
               :simple-bstring :simple-string :simple-bit-vec)))

(defun nonnegative-double-p (v &optional (depth 0))
  (let* ((def (ir-val-def v))
         (args (and def (ir-insn-args def))))
    (or (and (ir-val-const-p v) (realp (ir-val-const-val v))
             (>= (ir-val-const-val v) 0))
        (and def (eq (ir-insn-op def) :call-sym) (eq (ir-insn-aux def) 'cl:float)
             (second args) (ir-val-lo (second args)) (>= (ir-val-lo (second args)) 0))
        (and (eq (ir-val-type v) :fixnum) (ir-val-lo v) (>= (ir-val-lo v) 0))
        (and def (eq (ir-insn-op def) :mul-generic)
             (or (and (eq (first args) (second args)) (eq (ir-val-type (first args)) :double-float))
                 (and (< depth 8) (nonnegative-double-p (first args) (1+ depth))
                      (nonnegative-double-p (second args) (1+ depth)))))
        (and def (< depth 8) (eq (ir-insn-op def) :add-generic)
             (nonnegative-double-p (first args) (1+ depth))
             (or (eq (first args) (second args)) (nonnegative-double-p (second args) (1+ depth)))))))

(defun mixed-extremum-p (v)
  (let* ((def (ir-val-def v))
         (args (and def (cdr (ir-insn-args def)))))
    (and def (eq (ir-insn-op def) :call-sym) (member (ir-insn-aux def) '(cl:min cl:max))
         (= (length args) 2)
         (some (lambda (x) (eq (ir-val-type x) :double-float)) args)
         (some (lambda (x) (and (eq (ir-val-type x) :fixnum)
                                (ir-val-lo x) (ir-val-hi x)
                                (<= (- (ash 1 53)) (ir-val-lo x) (ir-val-hi x) (ash 1 53)))) args))))

(defun conditional-counter-range (bb phi)
  ;; If a loop adds either zero or K to an accumulator per iteration,
  ;; bound its growth by a monotonically increasing index on the same edges.
  (let* ((pairs (ir-insn-aux phi))
         (dst (ir-insn-dst phi))
         (back (find-if (lambda (p) (>= (ir-block-rpo-num (car p)) (ir-block-rpo-num bb))) pairs))
         (join (and back (ir-val-def (cdr back)))))
    (when (and (= (length pairs) 2) join (eq (ir-insn-op join) :phi)
               (eq (ir-insn-block join) (car back)) (rassoc dst (ir-insn-aux join)))
      (let* ((init (cdr (if (eq back (first pairs)) (second pairs) (first pairs))))
             (lo 0) (hi 0))
        (unless (and (ir-val-const-p init) (integerp (ir-val-const-val init)))
          (return-from conditional-counter-range nil))
        (dolist (p (ir-insn-aux join))
          (unless (eq (cdr p) dst)
            (let* ((op (ir-val-def (cdr p))) (args (and op (ir-insn-args op)))
                   (step (and (eq (first args) dst) (second args) (ir-val-const-p (second args))
                              (ir-val-const-val (second args)))))
              (unless (and (integerp step) (member (ir-insn-op op) '(:add-generic :sub-generic)))
                (return-from conditional-counter-range nil))
              (when (eq (ir-insn-op op) :sub-generic) (setf step (- step)))
              (setf lo (min lo step) hi (max hi step)))))
        (loop for iv across (ir-block-insns bb) while (eq (ir-insn-op iv) :phi) do
          (let* ((incoming (cdr (assoc (car back) (ir-insn-aux iv))))
                 (step (and incoming (ir-val-def incoming)))
                 (args (and step (ir-insn-args step))))
            (when (and step (eq (ir-insn-op step) :add-generic)
                       (eq (first args) (ir-insn-dst iv))
                       (ir-val-const-p (second args)) (eql (ir-val-const-val (second args)) 1))
              (multiple-value-bind (a b) (ir-phi-induction-range bb iv)
                (when (and a b)
                  (let ((seed (ir-val-const-val init)) (trips (- b a)))
                    (return-from conditional-counter-range
                      (values (+ seed (* lo trips)) (+ seed (* hi trips))))))))))))))

(defun numeric-recurrence-type (phi)
  ;; Prove a loop invariant by substituting the entry type on the back edge.
  (let* ((dst (ir-insn-dst phi))
         (pairs (ir-insn-aux phi))
         (entry (find-if (lambda (p) (< (ir-block-rpo-num (car p))
                                        (ir-block-rpo-num (ir-insn-block phi)))) pairs))
         (seed (and entry (ir-val-type (cdr entry))))
         (candidate (cond ((member seed '(:single-float :double-float)) seed)
                          ((and seed (not (eq seed :bottom)) (type-subtypep seed :integer)) :integer))))
    (labels ((infer (v depth &optional seen)
               (let ((ty (ir-val-type v)) (def (ir-val-def v)))
                 (cond ((eq v dst) candidate)
                       ((mixed-extremum-p v) :real)
                       ((eq ty :bottom) nil)
                       ((type-subtypep ty :integer) :integer)
                       ((member ty '(:single-float :double-float)) ty)
                       ((and (< depth 12) def (eq (ir-insn-op def) :phi) candidate)
                        (when (or (member v seen)
                                  (every (lambda (p) (eq candidate (infer (cdr p) (1+ depth) (cons v seen))))
                                         (ir-insn-aux def)))
                          candidate))
                       ((and (< depth 8) def
                             (member (ir-insn-op def) '(:add-generic :sub-generic :mul-generic)))
                        (let ((a (infer (first (ir-insn-args def)) (1+ depth) seen))
                              (b (infer (second (ir-insn-args def)) (1+ depth) seen)))
                          (when (and a b)
                            (cond ((or (eq a :double-float) (eq b :double-float)) :double-float)
                                  ((or (eq a :real) (eq b :real)) nil)
                                  ((or (eq a :single-float) (eq b :single-float)) :single-float)
                                  (t :integer)))))))))
      (when (and candidate (every (lambda (p) (eq candidate (infer (cdr p) 0))) pairs))
        candidate))))

(defun exact-double-quotient-operands (value)
  (let ((def (ir-val-def value)))
    (when (and def (eq (ir-insn-op def) :div-generic))
      (let ((args (ir-insn-args def)))
        (when (and (every (lambda (v)
                            (and (eq (ir-val-type v) :fixnum)
                                 (ir-val-lo v) (ir-val-hi v)
                                 (<= (- (ash 1 53)) (ir-val-lo v) (ir-val-hi v) (ash 1 53))))
                          args)
                   (plusp (ir-val-lo (second args))))
          args)))))

(defun float-coercion-p (fn sym args format)
  (and (eq sym 'cl:coerce) (= (length args) 2)
       (let ((def (ir-val-def (second args))))
         (and def (eq (ir-insn-op def) :const-pool)
              (eq (aref (ir-func-consts fn) (ir-insn-aux def)) format)))))

(defun vector-constructor-dimension (def)
  (when def
    (case (ir-insn-op def)
      ((:alloc-sized-f64 :alloc-sized-sv) (first (ir-insn-args def)))
      (:call-sym
       (when (member (ir-insn-aux def) '(col::%make-sv-init col::%make-i64-init col::%make-f64-init
                                         col::%make-u32-init col::%make-u8-init))
         (second (ir-insn-args def)))))))

(defun constructor-dimensions (fn def)
  (let ((dim (vector-constructor-dimension def)))
    (cond (dim
           (cond ((and (ir-val-const-p dim) (integerp (ir-val-const-val dim)))
                  (list (ir-val-const-val dim)))
                 ((and (ir-val-def dim) (eq (ir-insn-op (ir-val-def dim)) :const-pool))
                  (let ((dims (aref (ir-func-consts fn) (ir-insn-aux (ir-val-def dim)))))
                    (and (consp dims) (ignore-errors (list-length dims)) dims)))))
          ((and def (eq (ir-insn-op def) :call-sym) (eq (ir-insn-aux def) 'col::%make-matrix))
           (let ((args (cdr (ir-insn-args def))))
             (when (and (ir-val-const-p (first args)) (ir-val-const-p (second args)))
               (list (ir-val-const-val (first args)) (ir-val-const-val (second args)))))))))

(defun bounded-simple-vector-view (def)
  ;; A non-adjustable view of fixed storage can address its source directly.
  (when (and def (eq (ir-insn-op def) :call-sym)
             (eq (ir-insn-aux def) 'col::%make-displaced-vector))
    (destructuring-bind (count source offset) (cdr (ir-insn-args def))
      (let* ((storage (ir-val-def source))
             (length (and storage (eq (ir-insn-op storage) :alloc-sized-sv)
                          (first (ir-insn-args storage)))))
        (when (and length (ir-val-const-p length)
                   (ir-val-const-p count) (typep (ir-val-const-val count) '(integer 0 *))
                   (eq (ir-val-type offset) :fixnum)
                   (ir-val-lo offset) (ir-val-hi offset)
                   (<= 0 (ir-val-lo offset))
                   (<= (+ (ir-val-hi offset) (ir-val-const-val count)) (ir-val-const-val length)))
          (list source offset (ir-val-const-val count)))))))

(defun fold-read-only-scalar (fn allocation)
  (let ((v (ir-insn-dst allocation)) (init (first (ir-insn-args allocation))) (reads nil))
    (loop for bb across (ir-func-blocks fn) do
      (loop for use across (ir-block-insns bb) for op = (ir-insn-op use)
            for args = (ir-insn-args use) do
        (when (and (eq op :phi) (rassoc v (ir-insn-aux use)))
          (return-from fold-read-only-scalar nil))
        (when (member v args)
          (cond ((and (eq op :row-major-storage) (eq (first args) v)))
                ((and (eq op :checked-vector-ref) (eq (ir-insn-aux use) 'cl:row-major-aref)
                      (eq (first args) v) (ir-val-const-p (second args))
                      (eql (ir-val-const-val (second args)) 0))
                 (push use reads))
                ((and (eq op :call-sym) (member (ir-insn-aux use) '(array-total-size array-rank))
                      (= (length args) 2)))
                (t (return-from fold-read-only-scalar nil))))))
    (dolist (read reads)
      (setf (ir-insn-op read) :copy (ir-insn-args read) (list init) (ir-insn-aux read) nil))))

(defun ir-fold-array-shapes (fn)
  (loop for bb across (ir-func-blocks fn) do
    (loop for insn across (ir-block-insns bb)
          for op = (ir-insn-op insn)
          for query = (if (eq op :length-generic) 'length
                          (when (eq op :call-sym) (ir-insn-aux insn)))
          when (and (eq op :alloc-small-array) (eq (third (ir-insn-aux insn)) :scalar))
            do (fold-read-only-scalar fn insn)
          when (member query '(length array-rank array-total-size array-dimension)) do
      (let* ((args (if (eq op :length-generic) (ir-insn-args insn) (cdr (ir-insn-args insn))))
             (def (and (first args) (ir-val-def (first args))))
             (scalar (and def (eq (ir-insn-op def) :alloc-small-array)
                          (eq (third (ir-insn-aux def)) :scalar)))
             (dims (constructor-dimensions fn def)))
        (when (and (or scalar dims) (= (length args) (if (eq query 'array-dimension) 2 1))
                   (every (lambda (d) (typep d '(integer 0 (#x40000000)))) dims))
          (let* ((size (reduce #'* dims))
                 (value (case query
                          (length (and (null (cdr dims)) (car dims)))
                          (array-rank (length dims))
                          (array-total-size size)
                          (array-dimension
                           (let ((i (and (ir-val-const-p (second args)) (ir-val-const-val (second args)))))
                             (when (and (typep i '(integer 0 *)) (< i (length dims))) (nth i dims)))))))
            (when (and value (< size #x40000000))
              (let ((dst (ir-insn-dst insn)))
                (setf (ir-insn-op insn) :const-tagged (ir-insn-aux insn) (box-fixnum value)
                      (ir-insn-args insn) nil (ir-val-type dst) :fixnum
                      (ir-val-const-p dst) t (ir-val-const-val dst) value)))))))))

(defun compared-real-p (value bb)
  ;; Either successor of an ordered numeric comparison has real operands.
  (let ((source (ir-copy-source value)))
    (loop for child = bb then parent
          for parent = (ir-block-idom child)
          while (and parent (not (eq parent child)))
          thereis (let* ((term (ir-block-last parent))
                         (cmp (and term (eq (ir-insn-op term) :cond-br)
                                   (ir-val-def (first (ir-insn-args term))))))
                    (and cmp (eq (ir-insn-op cmp) :cmp-generic)
                         (member (ir-insn-aux cmp) '(:< :> :<= :>=))
                         (some (lambda (v) (eq source (ir-copy-source v)))
                               (ir-insn-args cmp)))))))

(defun ir-propagate-types (fn)
  "Forward dataflow type & sound integer-interval inference until fixed point."
  ;; Seed constant ranges once
  (loop for bb across (ir-func-blocks fn) do
    (loop for insn across (ir-block-insns bb) do
      (let ((dst (ir-insn-dst insn)))
        (when (and dst (or (ir-val-const-p dst) (eq (ir-insn-op insn) :const-pool)))
          (let ((c (word-literal fn dst)))
            (when c
              (setf (ir-val-lo dst) c (ir-val-hi dst) c)))))))
  (let ((changed t)
        (iter 0)
        (max-vlen (ash 1 48)))
    (loop while (and changed (< iter 32)) do
      (setf changed nil)
      (incf iter)
      (loop for bb across (ir-func-blocks fn) do
        (loop for insn across (ir-block-insns bb) do
          (unless (ir-insn-dead-p insn)
            (let ((dst (ir-insn-dst insn))
                  (op (ir-insn-op insn))
                  (args (ir-insn-args insn)))
              (when dst
                (let ((old-ty (ir-val-type dst))
                      (new-ty (ir-val-type dst))
                      (new-lo (ir-val-lo dst))
                      (new-hi (ir-val-hi dst)))
                  (case op
                    (:values (setf new-ty (if args (ir-val-type (first args)) :null)))
                    (:copy
                     (let* ((s (first args))
                            (met (type-meet old-ty (ir-val-type s))))
                       (setf new-ty (if (eq met :bottom) old-ty met)
                             new-lo (ir-val-lo s)
                             new-hi (ir-val-hi s))))
                    (:phi
                     (let ((j :bottom)
                           (all-forward t)
                           (all-ranged t)
                           (bb-rpo (ir-block-rpo-num bb))
                           (plo nil) (phi nil))
                       (dolist (pair (ir-insn-aux insn))
                         (let ((pred (car pair))
                               (v (cdr pair)))
                           (when (>= (ir-block-rpo-num pred) bb-rpo)
                             (setf all-forward nil))
                           (unless (eq v dst)
                             (setf j (type-join j (ir-val-type v)))
                             (if (and (ir-val-lo v) (ir-val-hi v))
                                 (setf plo (if plo (min plo (ir-val-lo v)) (ir-val-lo v))
                                       phi (if phi (max phi (ir-val-hi v)) (ir-val-hi v)))
                                 (setf all-ranged nil)))))
                       (cond
                         ((and all-forward all-ranged plo phi)
                          (setf new-lo plo new-hi phi))
                         ((and (not all-forward) all-ranged plo phi
                               (null (ir-val-lo dst)) (null (ir-val-hi dst)))
                          ;; Sound closed invariant: all incoming edges have ranges computed
                          ;; independently of dst (e.g., 0 and (logand ... mask))!
                          (setf new-lo plo new-hi phi))
                         (t
                          (multiple-value-bind (ilo ihi) (ir-phi-induction-range bb insn)
                            (unless (or ilo all-forward)
                              (multiple-value-setq (ilo ihi) (conditional-counter-range bb insn)))
                            (when (and ilo ihi)
                              (setf new-lo ilo new-hi ihi)))))
                       (when (and (not all-forward) (member j '(:top :real :number)))
                         (setf j (or (numeric-recurrence-type insn) j)))
                       (unless (eq j :bottom)
                         ;; Only refine if current is :top or widen from :bottom
                         (when (or (eq old-ty :top) (eq old-ty :bottom)
                                   (type-subtypep j old-ty))
                           (setf new-ty j)))))
                    ((:add-generic :sub-generic :mul-generic)
                     (let* ((a0 (first args)) (a1 (second args))
                            (t0 (ir-val-type a0)) (t1 (ir-val-type a1))
                            (l0 (ir-val-lo a0)) (h0 (ir-val-hi a0))
                            (l1 (ir-val-lo a1)) (h1 (ir-val-hi a1)))
                       (when (and l0 h0 l1 h1)
                         (case op
                           (:add-generic
                            (setf new-lo (+ l0 l1) new-hi (+ h0 h1)))
                           (:sub-generic
                            (setf new-lo (- l0 h1) new-hi (- h0 l1)))
                           (:mul-generic
                            (let ((p1 (* l0 l1)) (p2 (* l0 h1)) (p3 (* h0 l1)) (p4 (* h0 h1)))
                              (setf new-lo (min p1 p2 p3 p4)
                                    new-hi (max p1 p2 p3 p4))))))
                       (cond
                         ((and (eq t0 :complex-f64) (eq t1 :complex-f64)) (setf new-ty :complex-f64))
                         ((and (eq t0 :single-float) (eq t1 :single-float))
                          (setf new-ty :single-float))
                         ((and (eq op :mul-generic)
                               (or (and (eq t0 :single-float) (eq t1 :fixnum))
                                   (and (eq t0 :fixnum) (eq t1 :single-float))))
                          (setf new-ty :single-float))
                         ((and (eq t0 :double-float)
                               (or (type-subtypep t1 :real) (compared-real-p a1 bb)))
                          (setf new-ty :double-float))
                         ((and (eq t1 :double-float)
                               (or (type-subtypep t0 :real) (compared-real-p a0 bb)))
                          (setf new-ty :double-float))
                         ((and (type-subtypep t0 :integer) (type-subtypep t1 :integer))
                          (when (not (eq old-ty :fixnum))
                            (setf new-ty :integer))))))
                    (:sqrt-generic
                     (when (and (type-subtypep (ir-val-type (first args)) :integer)
                                (ir-val-lo (first args)) (>= (ir-val-lo (first args)) 0))
                       (setf new-ty :single-float))
                     (when (and (eq (ir-val-type (first args)) :double-float)
                                (nonnegative-double-p (first args)))
                       (setf new-ty :double-float)))
                    (:div-generic
                     (let ((t0 (ir-val-type (first args)))
                           (t1 (ir-val-type (second args))))
                       (when (or (and (eq t0 :double-float)
                                      (or (type-subtypep t1 :real)
                                          (compared-real-p (second args) bb)))
                                 (and (eq t1 :double-float)
                                      (or (type-subtypep t0 :real)
                                          (compared-real-p (first args) bb))))
                         (setf new-ty :double-float))))
                    (:logand-generic
                     (let ((a0 (first args)) (a1 (second args)))
                       (let ((h0 (and (ir-val-lo a0) (>= (ir-val-lo a0) 0) (ir-val-hi a0)))
                             (h1 (and (ir-val-lo a1) (>= (ir-val-lo a1) 0) (ir-val-hi a1))))
                         (when (or h0 h1)
                           (setf new-lo 0 new-hi (if (and h0 h1) (min h0 h1) (or h0 h1)))))
                       (cond
                         ((or (and (eq (ir-val-type a0) :fixnum) (eq (ir-val-type a1) :fixnum))
                              (and (ir-val-const-p a0) (integerp (ir-val-const-val a0))
                                   (<= 0 (ir-val-const-val a0) +col-fixnum-max+))
                              (and (ir-val-const-p a1) (integerp (ir-val-const-val a1))
                                   (<= 0 (ir-val-const-val a1) +col-fixnum-max+)))
                          (setf new-ty :fixnum))
                         ((and (type-subtypep (ir-val-type a0) :integer)
                               (type-subtypep (ir-val-type a1) :integer)
                               (not (eq old-ty :fixnum)))
                          (setf new-ty :integer)))))
                    ((:logior-generic :logxor-generic)
                     (let ((a0 (first args)) (a1 (second args)))
                       (when (and (ir-val-lo a0) (>= (ir-val-lo a0) 0)
                                  (ir-val-lo a1) (>= (ir-val-lo a1) 0))
                         (let ((bits (max (integer-length (ir-val-hi a0))
                                          (integer-length (ir-val-hi a1)))))
                           (when (<= bits 62)
                             (setf new-lo 0 new-hi (1- (ash 1 bits))))))
                       (let ((t0 (ir-val-type a0)) (t1 (ir-val-type a1)))
                         (cond
                           ((and (eq t0 :fixnum) (eq t1 :fixnum))
                            (setf new-ty :fixnum))
                           ((and (type-subtypep t0 :integer) (type-subtypep t1 :integer)
                                 (not (eq old-ty :fixnum)))
                            (setf new-ty :integer))))))
                    (:ash-generic
                     (let ((a0 (first args)) (a1 (second args)))
                       (cond
                         ((and (ir-val-const-p a1) (integerp (ir-val-const-val a1)))
                          (let ((sh (ir-val-const-val a1))
                                (t0 (ir-val-type a0)))
                            (when (and (<= -62 sh 62) (ir-val-lo a0) (ir-val-hi a0))
                              (setf new-lo (ash (ir-val-lo a0) sh)
                                    new-hi (ash (ir-val-hi a0) sh)))
                            (cond
                              ((and (eq t0 :fixnum)
                                    (<= -62 sh 0))
                               (setf new-ty :fixnum))
                              ((and (type-subtypep t0 :integer) (not (eq old-ty :fixnum)))
                               (setf new-ty :integer)))))
                         ((and (type-subtypep (ir-val-type a0) :integer)
                               (type-subtypep (ir-val-type a1) :integer)
                               (not (eq old-ty :fixnum)))
                          (setf new-ty :integer)))))
                    (:aref2-generic
                     (let ((ty (ir-val-type (first args))))
                       (when (and (consp ty) (eq (car ty) :matrix))
                         (setf new-ty (specialized-vec-element-type (second ty))))
                       (let* ((def (ir-val-def (first args)))
                              (et (and def (eq (ir-insn-op def) :call-sym)
                                       (eq (ir-insn-aux def) 'cl-user::%make-known-view)
                                       (fifth (ir-insn-args def))))
                              (literal (and et (ir-val-def et))))
                         (when (and literal (eq (ir-insn-op literal) :const-pool)
                                    (eq (aref (ir-func-consts fn) (ir-insn-aux literal)) 'single-float))
                           (setf new-ty :single-float)))))
                    (:checked-vector-ref
                     (let ((ty (ir-val-type (first args))))
                       (when (and (eq (ir-insn-aux insn) 'cl:row-major-aref)
                                  (consp ty) (eq (second ty) :vec-f64))
                         (setf new-ty :double-float))))
                    (:aref-generic
                     (let* ((at (ir-val-type (first args)))
                            (def (ir-val-def (first args)))
                            (et (if (and def (eq (ir-insn-op def) :alloc-sized-f64))
                                    :double-float
                                    (specialized-vec-element-type at))))
                       (unless (or (eq et :top) (type-subtypep old-ty et))
                         (setf new-ty et))
                       (case at
                         ((:vec-u8 :checked-u8-vector) (setf new-lo 0 new-hi 255))
                         (:vec-i8  (setf new-lo -128 new-hi 127))
                         (:vec-u31-header (setf new-lo 0 new-hi #x7fffffff))
                         (:vec-u32 (setf new-lo 0 new-hi 4294967295))
                         (:vec-i32 (setf new-lo -2147483648 new-hi 2147483647))
                         (:simple-bit-vec (setf new-lo 0 new-hi 1)))))
                    ((:unbox-char :checked-unbox-char)
                     (setf new-ty :fixnum new-lo 0 new-hi 1114111))
                    ((:vlen :length-generic :vector-push-extend)
                     (setf new-ty :fixnum new-lo 0 new-hi max-vlen))
                    (:call-sym
                     (let ((sym (ir-insn-aux insn))
                           (cargs (cdr args)))
                       (when (and (symbolp sym) (not (eq sym (ir-func-name fn))))
                         (cond
                           ((and (eq sym 'col::%make-u8-init) (= (length cargs) 2)
                                 (type-subtypep (ir-val-type (first cargs)) :integer))
                            (setf new-ty :checked-u8-vector))
                           ((and (member sym '(cl:integer-length cl:logcount)) (= (length cargs) 1))
                            ;; A bignum header holds at most 51 bits of limb count.
                            (setf new-ty :fixnum new-lo 0
                                  new-hi (if (eq (ir-val-type (first cargs)) :fixnum) 62 (ash 1 57))))
                           ((float-coercion-p fn sym cargs 'single-float)
                            (setf new-ty :single-float))
                           ((float-coercion-p fn sym cargs 'double-float)
                            (setf new-ty :double-float))
                           ((and (member sym '(cl:min cl:max)) (= (length cargs) 2)
                                 (every (lambda (v) (eq (ir-val-type v) :double-float)) cargs))
                            (setf new-ty :double-float))
                           ((and (eq sym 'cl:-) (= (length cargs) 1)
                                 (eq (ir-val-type (first cargs)) :fixnum)
                                 (ir-val-lo (first cargs)) (ir-val-hi (first cargs)))
                            (setf new-ty :integer new-lo (- (ir-val-hi (first cargs)))
                                  new-hi (- (ir-val-lo (first cargs)))))
                           ((and (member sym '(cl:min cl:max)) (= (length cargs) 2)
                                 (every (lambda (v) (eq (ir-val-type v) :fixnum)) cargs))
                            (setf new-ty :fixnum)
                            (let ((a (first cargs)) (b (second cargs))
                                  (choose (if (eq sym 'cl:min) #'min #'max)))
                              (when (and (ir-val-lo a) (ir-val-lo b) (ir-val-hi a) (ir-val-hi b))
                                (setf new-lo (funcall choose (ir-val-lo a) (ir-val-lo b))
                                      new-hi (funcall choose (ir-val-hi a) (ir-val-hi b))))))
                           ((and (eq sym 'cl:signum) (= (length cargs) 1)
                                 (eq (ir-val-type (first cargs)) :fixnum))
                            (setf new-ty :fixnum new-lo -1 new-hi 1))
                           ((and (eq sym 'cl:cis) (= (length cargs) 1)
                                 (eq (ir-val-type (first cargs)) :double-float))
                            (setf new-ty :complex-f64))
                           ((and (eq sym 'cl:phase) (= (length cargs) 1)
                                 (eq (ir-val-type (first cargs)) :complex-f64))
                            (setf new-ty :double-float))
                           ((and (eq sym 'cl:complex) (= (length cargs) 2)
                                 (every (lambda (v) (eq (ir-val-type v) :double-float)) cargs))
                            (setf new-ty :complex-f64))
                           ((and (eq sym 'cl:abs) (= (length cargs) 1)
                                 (eq (ir-val-type (first cargs)) :complex-f64))
                            (setf new-ty :double-float))
                           ((and (eq sym 'cl-user::%checked-char-code) (= (length cargs) 1))
                            (setf new-ty :fixnum new-lo 0 new-hi #x10ffff))
                           ((and (eq sym 'cl:mod) (= (length cargs) 2)
                                 (type-subtypep (ir-val-type (first cargs)) :integer)
                                 (ir-val-const-p (second cargs))
                                 (typep (ir-val-const-val (second cargs)) '(integer 1)))
                            (setf new-lo 0 new-hi (1- (ir-val-const-val (second cargs)))))
                           ((and (eq sym 'cl:code-char) (= (length cargs) 1)
                                 (eq (ir-val-type (first cargs)) :fixnum)
                                 (ir-val-lo (first cargs)) (ir-val-hi (first cargs))
                                 (<= 0 (ir-val-lo (first cargs)) (ir-val-hi (first cargs)) #x10ffff))
                            (setf new-ty :character))
                           ((and (eq sym 'cl:sbit) (= (length cargs) 2)
                                 (eq (ir-val-type (first cargs)) :simple-bit-vec))
                            (setf new-ty :fixnum new-lo 0 new-hi 1))
                           ((and (eq sym 'cl:length) (= (length cargs) 1)
                                 (simple-1d-vec-type-p (ir-val-type (first cargs))))
                            (setf new-ty :fixnum new-lo 0 new-hi max-vlen))
                           ((and (eq sym 'cl:float) (= (length cargs) 2)
                                 (member (ir-val-type (second cargs)) '(:double-float :single-float)))
                            (setf new-ty (ir-val-type (second cargs))))
                           ((and (eq sym 'cl:atan) (= (length cargs) 2)
                                 (every (lambda (v) (eq (ir-val-type v) :double-float)) cargs))
                            (setf new-ty :double-float))
                           ((and (member sym '(cl:sin cl:cos)) (= (length cargs) 1)
                                 (member (ir-val-type (first cargs)) '(:double-float :single-float)))
                            (setf new-ty (ir-val-type (first cargs))))
                           ((and (eq sym 'cl:ash) (= (length cargs) 2))
                            (let ((a0 (first cargs)) (a1 (second cargs)))
                              (cond
                                ((and (ir-val-const-p a1) (integerp (ir-val-const-val a1)))
                                 (let ((sh (ir-val-const-val a1))
                                       (t0 (ir-val-type a0)))
                                   (when (and (<= -62 sh 62) (ir-val-lo a0) (ir-val-hi a0))
                                     (setf new-lo (ash (ir-val-lo a0) sh)
                                           new-hi (ash (ir-val-hi a0) sh)))
                                   (cond
                                     ((and (eq t0 :fixnum)
                                           (<= -62 sh 0))
                                      (setf new-ty :fixnum))
                                     ((and (type-subtypep t0 :integer) (not (eq old-ty :fixnum)))
                                      (setf new-ty :integer)))))
                                ((and (type-subtypep (ir-val-type a0) :integer)
                                      (type-subtypep (ir-val-type a1) :integer)
                                      (not (eq old-ty :fixnum)))
                                 (setf new-ty :integer)))))
                           ((and (eq sym 'cl:logand) (= (length cargs) 2))
                            (let ((a0 (first cargs)) (a1 (second cargs)))
                              (cond
                                ((and (ir-val-const-p a0) (integerp (ir-val-const-val a0))
                                      (>= (ir-val-const-val a0) 0))
                                 (setf new-lo 0 new-hi (ir-val-const-val a0)))
                                ((and (ir-val-const-p a1) (integerp (ir-val-const-val a1))
                                      (>= (ir-val-const-val a1) 0))
                                 (setf new-lo 0 new-hi (ir-val-const-val a1)))
                                ((and (ir-val-lo a0) (>= (ir-val-lo a0) 0)
                                      (ir-val-lo a1) (>= (ir-val-lo a1) 0))
                                 (setf new-lo 0 new-hi (min (ir-val-hi a0) (ir-val-hi a1)))))
                              (cond
                                ((or (and (eq (ir-val-type a0) :fixnum) (eq (ir-val-type a1) :fixnum))
                                     (and (ir-val-const-p a0) (integerp (ir-val-const-val a0))
                                          (<= 0 (ir-val-const-val a0) +col-fixnum-max+))
                                     (and (ir-val-const-p a1) (integerp (ir-val-const-val a1))
                                          (<= 0 (ir-val-const-val a1) +col-fixnum-max+)))
                                 (setf new-ty :fixnum))
                                ((and (type-subtypep (ir-val-type a0) :integer)
                                      (type-subtypep (ir-val-type a1) :integer)
                                      (not (eq old-ty :fixnum)))
                                 (setf new-ty :integer)))))
                           ((and (member sym '(cl:logior cl:logxor))
                                 (= (length cargs) 2))
                            (let ((a0 (first cargs)) (a1 (second cargs)))
                              (when (and (ir-val-lo a0) (>= (ir-val-lo a0) 0)
                                         (ir-val-lo a1) (>= (ir-val-lo a1) 0))
                                (let ((bits (max (integer-length (ir-val-hi a0))
                                                 (integer-length (ir-val-hi a1)))))
                                  (when (<= bits 62)
                                    (setf new-lo 0 new-hi (1- (ash 1 bits))))))
                              (let ((t0 (ir-val-type a0))
                                    (t1 (ir-val-type a1)))
                                (cond
                                  ((and (eq t0 :fixnum) (eq t1 :fixnum))
                                   (setf new-ty :fixnum))
                                  ((and (type-subtypep t0 :integer) (type-subtypep t1 :integer)
                                        (not (eq old-ty :fixnum)))
                                   (setf new-ty :integer))))))
                           ((and (member sym '(cl:lognot cl:logcount)) (= (length cargs) 1)
                                 (eq (ir-val-type (first cargs)) :fixnum))
                            (setf new-ty :fixnum))
                           ((and (member sym '(cl:- cl:abs)) (= (length cargs) 1)
                                 (eq (ir-val-type (first cargs)) :double-float))
                            (setf new-ty :double-float))
                           ((and (member sym '(cl:rem cl:mod)) (= (length cargs) 2))
                            (let ((a0 (first cargs)) (a1 (second cargs)))
                              (when (and (type-subtypep (ir-val-type a0) :integer)
                                         (ir-val-lo a1) (> (ir-val-lo a1) 0) (ir-val-hi a1))
                                (let ((h1 (1- (ir-val-hi a1))))
                                  (setf new-hi h1
                                        new-lo (if (or (eq sym 'cl:mod)
                                                       (and (ir-val-lo a0) (>= (ir-val-lo a0) 0)))
                                                   0
                                                   (- h1)))))
                              (when (and (type-subtypep (ir-val-type a0) :integer)
                                         (eq (ir-val-type a1) :fixnum))
                                (setf new-ty :fixnum))))))))
                    (:fixnum-field
                     (let ((size (ir-val-hi (first args))))
                       (when (and size (<= 0 size 62))
                         (setf new-lo 0 new-hi (1- (ash 1 size))))))
                    ((:iadd :isub :imul :idiv :irem :imod :iash :ineg :iand :ior :ixor :inot
                      :ishl :ishl-imm :ishr :ishr-imm
                      :unbox-fixnum :box-fixnum :f64->i64 :aref-i64 :aref-u8 :aref-i32 :aref-u32
                      :aref-bit :fx-mul :fx-div :fx-rem :fx-and :fx-ior :fx-xor :fx-not :fx-ash
                      :gc-count :obj-bits)
                     (setf new-ty :fixnum))
                    ((:fadd :fsub :fmul :fdiv :fmadd :fmsub :fneg :fabs :fsqrt :fsin :fcos :fatan2 :fexp :flog :fpow
                      :unbox-f64 :box-f64 :i64->f64 :aref-f64 :float-df-generic
                      :df-add :df-sub :df-mul :df-div :df-sqrt :df-abs :df-neg)
                     (setf new-ty :double-float)))
                  ;; Promote integer range fitting in 63-bit fixnum -> :fixnum!
                  (when (and new-lo new-hi (range-fits-fixnum-p new-lo new-hi)
                             (or (eq new-ty :top) (eq new-ty :number) (eq new-ty :real)
                                 (eq new-ty :integer)))
                    (setf new-ty :fixnum))
                  (when (and new-lo new-hi
                             (or (not (eql new-lo (ir-val-lo dst)))
                                 (not (eql new-hi (ir-val-hi dst)))))
                    (setf (ir-val-lo dst) new-lo
                          (ir-val-hi dst) new-hi
                          changed t))
                  (when (and (not (eq new-ty old-ty))
                             (not (eq new-ty :bottom)))
                    (setf (ir-val-type dst) new-ty
                          changed t)))))))))))

(defun word-literal (fn v)
  (let* ((def (ir-val-def v))
         (value (if (and def (eq (ir-insn-op def) :const-pool))
                    (aref (ir-func-consts fn) (ir-insn-aux def))
                    (and (ir-val-const-p v) (ir-val-const-val v)))))
    (and (integerp value) value)))

(defun rational-value-kind (fn v)
  (let ((def (ir-val-def v)) (lo (ir-val-lo v)) (hi (ir-val-hi v)))
    (cond
      ((and def (or (eq (ir-insn-op def) :alloc-ratio)
                    (and (eq (ir-insn-op def) :const-pool)
                         (typep (aref (ir-func-consts fn) (ir-insn-aux def)) 'ratio))))
       :nonzero)
      ((and (not (eq (ir-val-type v) :bottom)) (type-subtypep (ir-val-type v) :integer))
       (cond ((and (eql lo 0) (eql hi 0)) :zero)
             ((or (and lo (plusp lo)) (and hi (minusp hi))) :nonzero)
             (t :rational))))))

(defun double-absolute-bound (v &optional (depth 0))
  (let* ((def (ir-val-def v)) (args (and def (ir-insn-args def))))
    (cond
      ((and (ir-val-const-p v) (typep (ir-val-const-val v) 'double-float)
            (<= -1d18 (ir-val-const-val v) 1d18))
       (abs (ir-val-const-val v)))
      ((and def (eq (ir-insn-op def) :call-sym) (eq (ir-insn-aux def) 'cl:float)
            (= (length args) 3) (eq (ir-val-type v) :double-float)
            (eq (ir-val-type (second args)) :fixnum)
            (ir-val-lo (second args)) (ir-val-hi (second args)))
       (max (abs (ir-val-lo (second args))) (abs (ir-val-hi (second args)))))
      ((and def (< depth 4) (eq (ir-insn-op def) :call-sym)
            (eq (ir-insn-aux def) 'cl:-) (= (length args) 2))
       (double-absolute-bound (second args) (1+ depth)))
      ((and (eq (ir-val-type v) :fixnum) (ir-val-lo v) (ir-val-hi v))
       (max (abs (ir-val-lo v)) (abs (ir-val-hi v))))
      ((and def (< depth 4) (member (ir-insn-op def) '(:mul-generic :add-generic :sub-generic))
            (eq (ir-val-type v) :double-float))
       (let ((a (double-absolute-bound (first args) (1+ depth)))
             (b (double-absolute-bound (second args) (1+ depth))))
         (when (and a b (<= a 1d18) (<= b 1d18))
           (if (eq (ir-insn-op def) :mul-generic) (* a b) (+ a b)))))
      ((and def (< depth 4) (eq (ir-insn-op def) :div-generic)
            (ir-val-const-p (second args))
            (typep (ir-val-const-val (second args)) 'double-float)
            (<= 1d0 (abs (ir-val-const-val (second args)))))
       (let ((bound (double-absolute-bound (first args) (1+ depth))))
         (and bound (/ bound (abs (ir-val-const-val (second args))))))))))

(defun exact-dyadic-division (v)
  (let* ((div (ir-val-def v)) (args (and div (ir-insn-args div)))
         (convert (and args (ir-val-def (first args)))))
    (when (and div (eq (ir-insn-op div) :div-generic) convert
               (eq (ir-insn-op convert) :call-sym) (eq (ir-insn-aux convert) 'cl:float)
               (eq (ir-val-type (first args)) :double-float)
               (ir-val-const-p (second args)))
      (let ((d (ir-val-const-val (second args))) (n (second (ir-insn-args convert))))
        (when (and (typep d 'double-float) (<= 1d0 d (ash 1 61))
                   (= d (truncate d)) (= (logcount (truncate d)) 1)
                   (eq (ir-val-type n) :fixnum) (ir-val-lo n) (ir-val-hi n)
                   (<= (- (ash 1 53)) (ir-val-lo n) (ir-val-hi n) (ash 1 53)))
          (values n (truncate d)))))))

(defun ir-specialize-number-projections (fn)
  (let ((counts nil) (changed nil))
    (loop for bb across (ir-func-blocks fn) do
      (loop for use across (ir-block-insns bb)
            when (and (eq (ir-insn-op use) :call-sym)
                      (member (ir-insn-aux use) '(cl:denominator cl:imagpart))
                      (= (length (ir-insn-args use)) 2)) do
        (let* ((value (second (ir-insn-args use))) (def (ir-val-def value))
               (op (when (and def (eq bb (ir-insn-block def)))
                     (cond ((and (eq (ir-insn-aux use) 'cl:denominator)
                                 (eq (ir-insn-op def) :call-sym) (eq (ir-insn-aux def) 'cl:rational)
                                 (= (length (ir-insn-args def)) 2)
                                 (eq (ir-val-type (second (ir-insn-args def))) :double-float))
                            :denominator)
                           ((and (eq (ir-insn-aux use) 'cl:imagpart)
                                 (eq (ir-insn-op def) :sqrt-generic)
                                 (eq (ir-val-type (first (ir-insn-args def))) :double-float)
                                 (double-absolute-bound (first (ir-insn-args def))))
                            :imaginary-sqrt)))))
          (when op
            (unless counts
              (setf counts (make-array (ir-func-next-val-id fn) :initial-element 0))
              (loop for block across (ir-func-blocks fn) do
                (loop for insn across (ir-block-insns block) do
                  (dolist (v (ir-insn-args insn)) (incf (aref counts (ir-val-id v))))
                  (when (eq (ir-insn-op insn) :phi)
                    (dolist (p (ir-insn-aux insn)) (incf (aref counts (ir-val-id (cdr p)))))))))
            (when (= (aref counts (ir-val-id value)) 1)
              (if (eq op :denominator)
                  (multiple-value-bind (n d) (exact-dyadic-division (second (ir-insn-args def)))
                    (if n
                        (setf (ir-insn-op def) :dyadic-denominator (ir-insn-args def) (list n)
                              (ir-insn-aux def) d (ir-val-type value) :fixnum
                              (ir-val-lo value) 1 (ir-val-hi value) d)
                        (setf (ir-insn-aux def) 'cl-user::%double-rational-denominator
                              (ir-val-type value) :integer)))
                  (setf (ir-insn-op def) :imaginary-sqrt (ir-val-type value) :double-float))
              (setf (ir-insn-op use) :copy (ir-insn-args use) (list value)
                    (ir-insn-aux use) nil (ir-val-type (ir-insn-dst use)) (ir-val-type value)
                    changed t))))))
    changed))

(defun positive-double-lower-exponent (v &optional (depth 0))
  ;; For ordered results, prove v >= 2^e. Discard subnormal product bounds.
  (when (and (eq (ir-val-type v) :double-float) (< depth 8))
    (let* ((def (ir-val-def v)) (args (and def (ir-insn-args def))))
      (cond ((and (ir-val-const-p v) (<= least-positive-normalized-double-float
                                          (ir-val-const-val v) most-positive-double-float))
             (1- (nth-value 1 (decode-float (ir-val-const-val v)))))
            ((and def (eq (ir-insn-op def) :add-generic))
             (or (and (nonnegative-double-p (first args))
                      (positive-double-lower-exponent (second args) (1+ depth)))
                 (and (nonnegative-double-p (second args))
                      (positive-double-lower-exponent (first args) (1+ depth)))))
            ((and def (eq (ir-insn-op def) :sqrt-generic))
             (let ((e (positive-double-lower-exponent (first args) (1+ depth))))
               (and e (floor e 2))))
            ((and def (eq (ir-insn-op def) :mul-generic))
             (let ((a (positive-double-lower-exponent (first args) (1+ depth)))
                   (b (positive-double-lower-exponent (second args) (1+ depth))))
               (and a b (>= (+ a b) -1022) (+ a b))))))))

(defun ir-prove-nonzero-divisors (fn)
  (loop for bb across (ir-func-blocks fn) do
    (loop for i across (ir-block-insns bb)
          when (and (eq (ir-insn-op i) :div-generic)
                    (positive-double-lower-exponent (second (ir-insn-args i))))
          do (setf (ir-insn-aux i) :nonzero-divisor))))

(defun integer-complex-parts (fn v)
  (let* ((def (ir-val-def v))
         (args (and def (ir-insn-args def))))
    (when def
      (case (ir-insn-op def)
        (:const-pool
         (let ((x (aref (ir-func-consts fn) (ir-insn-aux def))))
           (when (and (complexp x) (integerp (realpart x)) (integerp (imagpart x)))
             (list (realpart x) (imagpart x)))))
        (:call-sym
         (when (and (eq (ir-insn-aux def) 'cl:complex) (= (length args) 3)
                    (every (lambda (a) (type-subtypep (ir-val-type a) :integer)) (cdr args)))
           (cdr args)))))))

(defun ir-project-integer-products (fn)
  (let ((changed nil))
    (loop for bb across (ir-func-blocks fn) do
      (let* ((old (ir-block-insns bb)) (out nil))
        (loop for i across old for pos from 0 do
          (let* ((sym (ir-insn-aux i))
                 (arg (and (eq (ir-insn-op i) :call-sym) (member sym '(cl:realpart cl:imagpart))
                           (= (length (ir-insn-args i)) 2) (second (ir-insn-args i))))
                 (mul (and arg (ir-val-def arg)))
                 (operands (and mul (eq (ir-insn-op mul) :mul-generic) (ir-insn-args mul)))
                 (a (and operands (integer-complex-parts fn (first operands))))
                 (b (and a (integer-complex-parts fn (second operands)))))
            (when b
              (unless out
                (setf out (make-array (length old) :adjustable t :fill-pointer 0))
                (loop for j below pos do (vector-push-extend (aref old j) out)))
              (labels ((emit (op args aux type)
                         (let* ((v (ir-new-val fn :type type))
                                (insn (%make-ir-insn op v args aux bb)))
                           (setf (ir-val-def v) insn)
                           (vector-push-extend insn out)
                           v))
                       (component (x)
                         (cond ((ir-val-p x) x)
                               ((<= +col-fixnum-min+ x +col-fixnum-max+)
                                (let ((v (emit :const-tagged nil (box-fixnum x) :fixnum)))
                                  (setf (ir-val-const-p v) t (ir-val-const-val v) x)
                                  v))
                               (t (emit :const-pool nil (ir-add-const fn x) :integer))))
                       (product (x y)
                         (emit :mul-generic (list (component x) (component y)) nil :integer)))
                (when (eq sym 'cl:imagpart) (setf b (reverse b)))
                (setf (ir-insn-op i) (if (eq sym 'cl:realpart) :sub-generic :add-generic)
                      (ir-insn-args i) (list (product (first a) (first b))
                                             (product (second a) (second b)))
                      (ir-insn-aux i) nil
                      (ir-insn-aux mul) :exact-complex-operands
                      (ir-val-type (ir-insn-dst i)) :integer
                      changed t)))
            (when out (vector-push-extend i out))))
        (when out (setf (ir-block-insns bb) out))))
    changed))

(defun bounded-real-power-p (fn base power)
  (let* ((def (ir-val-def power))
         (literal (and def (eq (ir-insn-op def) :const-pool)
                       (aref (ir-func-consts fn) (ir-insn-aux def))))
         (bound (cond ((eq (ir-val-type power) :double-float) (double-absolute-bound power))
                      ((and (typep literal 'ratio) (>= (abs literal) least-positive-normalized-double-float))
                       (abs literal))))
         (lo (and bound (positive-double-lower-exponent base)))
         (hi (and lo (double-absolute-bound base))))
    ;; A positive base and |log2(base) * power| <= 1021 guarantee a normal result.
    (and hi (<= (* (ceiling bound) (max 1 (- lo) (integer-length (ceiling hi)))) 1021))))

(defun ir-specialize-bounded-math (fn)
  (let ((changed nil))
    (loop for bb across (ir-func-blocks fn) do
      (loop for insn across (ir-block-insns bb) for index from 0 when (eq (ir-insn-op insn) :call-sym) do
        (let* ((args (cdr (ir-insn-args insn))) (v (first args))
               (op
                 (case (ir-insn-aux insn)
                   ((cl:fround cl:ftruncate)
                    (when (and (= (length args) 1) (eq (ir-val-type v) :double-float)
                               (double-absolute-bound v)
                               (loop for j from (1+ index) below (length (ir-block-insns bb))
                                     for next = (ir-insn-op (aref (ir-block-insns bb) j))
                                     unless (member next '(:copy :const-tagged :const-pool :sym-fn))
                                       return (member next '(:mul-generic :add-generic :sub-generic
                                                             :div-generic :call-sym))))
                      (if (eq (ir-insn-aux insn) 'cl:fround) :frintn :frintz)))
                   (cl:float-sign
                    (when (and (= (length args) 2)
                               (every (lambda (a) (eq (ir-val-type a) :double-float)) args))
                      :fcopysign))
                   (cl:scale-float
                    (when (and (= (length args) 2) (ir-val-const-p v)
                               (typep (ir-val-const-val v) 'double-float)
                               (eq (ir-val-type (second args)) :fixnum)
                               (ir-val-lo (second args)) (ir-val-hi (second args)))
                      (let ((exp (ldb (byte 11 52) (double-to-ieee64 (ir-val-const-val v)))))
                        (cond ((and (< 0 exp 2047)
                                    (<= 1 (+ exp (ir-val-lo (second args)))
                                        (+ exp (ir-val-hi (second args))) 2046))
                               :fscale-normal)
                              ((and (< exp 2047) (<= -1022 (ir-val-lo (second args)))
                                    (<= (ir-val-hi (second args)) 1023)
                                    (< (+ (max exp 1) (ir-val-hi (second args))) 2047))
                               :fscale-product)))))
                   (cl:exp
                    (when (and (= (length args) 1) (eq (ir-val-type v) :double-float))
                      (let ((bound (double-absolute-bound v)))
                        (when (and bound (<= bound 700)) :fexp))))
                   (cl:log
                    (when (and (= (length args) 1) (ir-val-def v)
                               (eq (ir-insn-op (ir-val-def v)) :bounded-math)
                               (eq (ir-insn-aux (ir-val-def v)) :fexp))
                      :flog))
                   (cl:expt
                    (or (and (= (length args) 2) (bounded-real-power-p fn v (second args)) :fpow)
                        (when (and (= (length args) 2) (ir-val-const-p v)
                               (typep (ir-val-const-val v) 'double-float)
                               (<= 0.5d0 (ir-val-const-val v) 2d0)
                               (member (ir-val-type (second args)) '(:double-float :fixnum))
                               (or (eq (ir-val-type (second args)) :double-float)
                                   (and (ir-val-lo (second args)) (ir-val-hi (second args))
                                        (<= (- (ash 1 53)) (ir-val-lo (second args))
                                            (ir-val-hi (second args)) (ash 1 53)))))
                      ;; |log(b)| <= 2 |b-1| on [1/2,2].
                      (let ((bound (double-absolute-bound (second args))))
                        (when (and bound (< (* bound (abs (- (ir-val-const-val v) 1d0))) 340d0))
                          :fpow))))))))
          (when op
            (setf (ir-insn-op insn) :bounded-math (ir-insn-aux insn) op
                  (ir-insn-args insn) args (ir-val-type (ir-insn-dst insn)) :double-float
                  changed t)))))
    changed))

(defun ir-specialize-truncate-pair (fn)
  (let ((changed nil))
    (loop for bb across (ir-func-blocks fn) do
      (let ((insns (ir-block-insns bb)))
        (loop for i below (1- (length insns))
              for call = (aref insns i) for rem = (aref insns (1+ i)) do
          (when (and (eq (ir-insn-op call) :call-sym) (eq (ir-insn-aux call) 'cl:truncate)
                     (= (length (ir-insn-args call)) 3)
                     (eq (ir-insn-op rem) :mv-ref) (eql (ir-insn-aux rem) 1)
                     (< (+ i 2) (length insns))
                     (not (member (ir-insn-op (aref insns (+ i 2))) '(:mv-ref :mv-save-all :mv-count :br))))
            (let* ((args (cdr (ir-insn-args call))) (a (first args)) (b (second args)))
              (when (and (eq (ir-val-type a) :fixnum) (eq (ir-val-type b) :fixnum)
                         (ir-val-const-p b) (not (member (ir-val-const-val b) '(-1 0))))
                (setf (ir-insn-op call) :fx-div (ir-insn-args call) args (ir-insn-aux call) nil
                      (ir-insn-op rem) :fx-rem (ir-insn-args rem) args (ir-insn-aux rem) nil
                      changed t)))))))
    changed))

(defun ir-fold-exact-literals (fn)
  (loop for bb across (ir-func-blocks fn) do
    (loop for insn across (ir-block-insns bb)
          for op = (ir-insn-op insn)
          for args = (ir-insn-args insn)
          for result =
            (case op
              ((:add-generic :sub-generic)
               (let ((a (word-literal fn (first args))) (b (word-literal fn (second args))))
                 (when (and a b) (if (eq op :add-generic) (+ a b) (- a b)))))
              (:ash-generic
               (let ((a (word-literal fn (first args))) (b (word-literal fn (second args))))
                 (when (and a b (<= -4096 b 4096)) (ash a b))))
              (:call-sym
               (when (second args)
                 (let ((n (word-literal fn (second args))))
                   (when n
                     (case (ir-insn-aux insn)
                       (cl-user::%sxhash-depth (when *jit-runtime-mode* (sxhash n)))
                       (cl:expt
                        (when (= (length args) 3)
                          (let ((e (word-literal fn (third args))))
                            (when (and e (>= e 0) (< (* e (max 1 (integer-length (abs n)))) 4096))
                              (expt n e)))))
                       (cl:logcount (when (= (length args) 2) (logcount n)))
                       (cl:integer-length (when (= (length args) 2) (integer-length n))))))))
              (:call-c
               (when (and *jit-runtime-mode* (eql (ir-insn-aux insn) 132))
                 (let ((n (word-literal fn (first args))))
                   (when (and n (not (<= +col-fixnum-min+ n +col-fixnum-max+)))
                     (sxhash n))))))
          when result do
            (let* ((v (ir-insn-dst insn))
                   (fixnum-p (<= +col-fixnum-min+ result +col-fixnum-max+)))
              (setf (ir-insn-op insn) (if fixnum-p :const-tagged :const-pool)
                    (ir-insn-args insn) nil
                    (ir-insn-aux insn) (if fixnum-p (box-fixnum result) (ir-add-const fn result))
                    (ir-val-type v) (if fixnum-p :fixnum :integer)
                    (ir-val-const-p v) fixnum-p
                    (ir-val-const-val v) result
                    (ir-val-lo v) result (ir-val-hi v) result)))))

(defun ir-lower-masked-arithmetic (fn)
  ;; Only discard high bits along single-use integer expressions. A right
  ;; shift needs the original high bits, so its input is always a leaf.
  (let ((counts nil))
    (labels ((unsigned-word-p (v)
               (or (eq (ir-val-type v) :u64)
                   (and (type-subtypep (ir-val-type v) :integer)
                        (ir-val-lo v) (ir-val-hi v)
                        (<= 0 (ir-val-lo v) (ir-val-hi v) #xffffffffffffffff))
                   (typep (word-literal fn v) '(unsigned-byte 64))))
             (count-uses ()
               (setf counts (make-array (ir-func-next-val-id fn) :initial-element 0))
               (loop for bb across (ir-func-blocks fn) do
                 (loop for insn across (ir-block-insns bb) do
                   (dolist (v (ir-insn-args insn)) (incf (aref counts (ir-val-id v))))
                   (when (eq (ir-insn-op insn) :phi)
                     (dolist (pair (ir-insn-aux insn)) (incf (aref counts (ir-val-id (cdr pair)))))))))
             (combine-product-shift (def bb shift)
               ;; A power-of-two multiplier contributes only a shift.
               (let* ((v (first (ir-insn-args def)))
                      (mul (ir-val-def v)))
                 (when (and mul (eq (ir-insn-op mul) :mul-generic)
                            (eq (ir-insn-block mul) bb) (= (aref counts (ir-val-id v)) 1))
                   (let* ((a (first (ir-insn-args mul))) (b (second (ir-insn-args mul)))
                          (left (word-literal fn a)) (right (word-literal fn b))
                          (la (and left (power-of-two-shift left)))
                          (lb (and right (power-of-two-shift right)))
                          (x (if la b a))
                          (net (+ shift (or la lb 0))))
                     (when (and (or la lb) (type-subtypep (ir-val-type x) :integer)
                                (or (>= net 0) (member (ir-val-type x) '(:fixnum :s64 :u64))))
                       (setf (ir-insn-dead-p mul) t
                             (ir-insn-op def) :word-shift (ir-insn-aux def) net
                             (ir-insn-args def) (list x (second (ir-insn-args def))))
                       t)))))
             (mark-tree (v bb)
               (let* ((def (ir-val-def v)) (args (and def (ir-insn-args def)))
                      (op (and def (case (ir-insn-op def)
                                         (:add-generic :iadd) (:sub-generic :isub) (:mul-generic :imul)
                                         (:logxor-generic :ixor) (:logior-generic :ior) (:logand-generic :iand)
                                         (:ash-generic :shift)))))
                 (when (and op (eq bb (ir-insn-block def)) (= (aref counts (ir-val-id v)) 1)
                            (every (lambda (arg) (type-subtypep (ir-val-type arg) :integer)) args))
                   (cond ((eq op :shift)
                          (let ((n (word-literal fn (second args))) (ty (ir-val-type (first args))))
                            (cond ((and n (minusp n) (combine-product-shift def bb n)))
                                  ((and n (or (>= n 0) (member ty '(:fixnum :s64 :u64))))
                                   (when (plusp n) (mark-tree (first args) bb))
                                   (setf (ir-insn-op def) :word-shift (ir-insn-aux def) n))
                                  ((and (member ty '(:fixnum :s64 :u64))
                                        (eq (ir-val-type (second args)) :fixnum))
                                   (setf (ir-insn-op def) :word-shift (ir-insn-aux def) nil)))))
                         (t
                          (dolist (arg args) (mark-tree arg bb))
                          (setf (ir-insn-op def) :word-binary (ir-insn-aux def) op)))))))
      (loop for bb across (ir-func-blocks fn) do
        (loop for insn across (ir-block-insns bb)
              for op = (ir-insn-op insn)
              for args = (ir-insn-args insn)
              for index from 0
              for previous = (and (> index 0) (aref (ir-block-insns bb) (1- index)))
              do (cond
                   ((and (eq op :add-generic) previous
                         (eq (ir-insn-op previous) :call-sym)
                         (eq (ir-insn-aux previous) 'cl:rational)
                         (= (length (ir-insn-args previous)) 2)
                         (eq (ir-insn-dst previous) (second args))
                         (eq (ir-val-type (second (ir-insn-args previous))) :double-float))
                    (unless counts (count-uses))
                    (when (= (aref counts (ir-val-id (second args))) 1)
                      (let ((f (second (ir-insn-args previous)))
                            (helper 'cl-user::%add-rational-double))
                        (setf (ir-insn-op previous) :const-pool
                              (ir-insn-aux previous) (ir-add-const fn helper)
                              (ir-insn-args previous) nil
                              (ir-val-type (ir-insn-dst previous)) :symbol
                              (ir-insn-op insn) :call-sym (ir-insn-aux insn) helper
                              (ir-insn-args insn) (list (ir-insn-dst previous) (first args) f)))))
                   ((and (member op '(:logior-generic :logxor-generic))
                         (not (eq (ir-val-type (ir-insn-dst insn)) :fixnum))
                         (every #'unsigned-word-p args))
                    (setf (ir-val-type (ir-insn-dst insn)) :u64 (ir-insn-aux insn) :unsigned-word))
                   ((and (eq op :ash-generic) (eq (ir-val-type (first args)) :u64)
                         (typep (word-literal fn (second args)) '(integer * 0)))
                    (setf (ir-val-type (ir-insn-dst insn)) :u64)))
              when (or (eq op :ash-generic)
                       (and (eq op :call-sym) (eq (ir-insn-aux insn) 'cl:ash) (= (length args) 3))) do
                (let* ((operands (if (eq op :ash-generic) args (cdr args)))
                       (v (first operands)) (def (ir-val-def v)))
                  (when (and (typep (word-literal fn (second operands)) '(integer * -1))
                             def (member (ir-insn-op def) '(:add-generic :sub-generic))
                             (not (eq (ir-val-type v) :fixnum))
                             (every (lambda (a) (eq (ir-val-type a) :fixnum)) (ir-insn-args def)))
                    (setf (ir-val-type v) :s64)))
              when (eq op :logand-generic) do
                (let* ((args (ir-insn-args insn)) (a (first args)) (b (second args))
                       (ma (word-literal fn a)) (mb (word-literal fn b))
                       (mask (if (and ma (<= 0 ma #xffffffffffffffff)) ma mb))
                       (v (if (eql mask ma) b a)))
                  (when (and mask (<= 0 mask #xffffffffffffffff)
                             (type-subtypep (ir-val-type v) :integer)
                             (or (> mask +col-fixnum-max+) (not (eq (ir-val-type v) :fixnum))))
                    (unless counts (count-uses))
                    (mark-tree v bb)
                    (setf (ir-insn-op insn) :word-mask (ir-insn-aux insn) mask
                          (ir-insn-args insn) (list v))
                    (when (> mask +col-fixnum-max+) (setf (ir-val-type (ir-insn-dst insn)) :u64)))))))))

(defun complex-phi-consumed-as-number-p (fn value)
  ;; A phi forwarded to a multiple-value consumer also represents its secondary values.
  (loop for bb across (ir-func-blocks fn) always
    (loop for i across (ir-block-insns bb) always
      (or (ir-insn-dead-p i)
          (if (eq (ir-insn-op i) :phi)
              (not (rassoc value (ir-insn-aux i)))
              (or (not (member value (ir-insn-args i)))
                  (member (ir-insn-op i) '(:add-generic :sub-generic :mul-generic :complex-part))
                  (and (eq (ir-insn-op i) :call-sym)
                       (eq (ir-insn-aux i) 'cl:abs))))))))

(defun ir-split-complex-phis (fn)
  (loop for bb across (ir-func-blocks fn) do
    (let ((phis (loop for i across (ir-block-insns bb)
                      when (and (eq (ir-insn-op i) :phi)
                                (eq (ir-val-type (ir-insn-dst i)) :complex-f64)
                                (complex-phi-consumed-as-number-p fn (ir-insn-dst i)))
                      collect i)))
      (dolist (phi phis)
        (let ((dst (ir-insn-dst phi)) (parts nil))
          (dotimes (k 2)
            (let* ((part (ir-new-val fn :type :double-float))
                   (pairs
                     (loop for (pred . v) in (ir-insn-aux phi) collect
                       (let* ((x (ir-new-val fn :type :double-float))
                              (read (%make-ir-insn :complex-part x (list v) k pred)))
                         (setf (ir-val-def x) read)
                         (ir-insert-before-term pred read)
                         (cons pred x))))
                   (join (%make-ir-insn :phi part nil pairs bb)))
              (setf (ir-val-def part) join)
              (ir-insert-at-front bb join)
              (push part parts)))
          (setf (ir-insn-op phi) :alloc-complex (ir-insn-args phi) (nreverse parts)
                (ir-insn-aux phi) nil (ir-val-def dst) phi)
          ;; Keep all phi instructions at the start of the block.
          (let* ((insns (ir-block-insns bb)) (pos (position phi insns)))
            (loop while (and (< (1+ pos) (length insns))
                             (eq (ir-insn-op (aref insns (1+ pos))) :phi))
                  do (rotatef (aref insns pos) (aref insns (1+ pos))) (incf pos))))))))

(defun ir-expand-complex-doubles (fn)
  (loop for bb across (ir-func-blocks fn) do
    (let ((old (ir-block-insns bb)))
      (when (loop for i across old thereis
              (or (and (ir-insn-dst i) (eq (ir-val-type (ir-insn-dst i)) :complex-f64))
                  (some (lambda (v) (eq (ir-val-type v) :complex-f64)) (ir-insn-args i))))
        (let ((new (make-array (length old) :adjustable t :fill-pointer 0)))
          (labels ((emit (op args &optional aux (dst (ir-new-val fn :type :double-float)))
                     (let ((i (%make-ir-insn op dst args aux bb)))
                       (setf (ir-val-def dst) i)
                       (vector-push-extend i new)
                       dst))
                   (part (v index)
                     (emit :complex-part (list v) index)))
            (loop for i across old for op = (ir-insn-op i) for args = (ir-insn-args i)
                  for dst = (ir-insn-dst i) do
              (cond
                ((and (member op '(:add-generic :sub-generic :mul-generic))
                      (every (lambda (v) (eq (ir-val-type v) :complex-f64)) args))
                 (let* ((a (first args)) (b (second args))
                        (ar (part a 0)) (ai (part a 1))
                        (br (if (eq a b) ar (part b 0))) (bi (if (eq a b) ai (part b 1))))
                   (if (eq op :mul-generic)
                       (let* ((rr (emit op (list ar br))) (ii (emit op (list ai bi)))
                              (re (emit :sub-generic (list rr ii)))
                              (ri (emit op (list ar bi))) (ir (emit op (list ai br))))
                         (emit :alloc-complex (list re (emit :add-generic (list ri ir))) nil dst))
                       (emit :alloc-complex (list (emit op (list ar br)) (emit op (list ai bi))) nil dst))))
                ((and (eq op :call-sym) (eq (ir-insn-aux i) 'cl:cis)
                      (eq (ir-val-type dst) :complex-f64))
                 (emit :alloc-complex (list (emit :bounded-math (cdr args) :fcos)
                                            (emit :bounded-math (cdr args) :fsin)) nil dst))
                ((and (eq op :call-sym) (eq (ir-insn-aux i) 'cl:phase) (= (length args) 2)
                      (eq (ir-val-type (second args)) :complex-f64))
                 (emit :bounded-math (list (part (second args) 1) (part (second args) 0)) :fatan2 dst))
                ((and (eq op :call-sym) (eq (ir-insn-aux i) 'cl:complex) (= (length args) 3)
                      (every (lambda (v) (eq (ir-val-type v) :double-float)) (cdr args)))
                 (emit :alloc-complex (cdr args) nil dst))
                ((and (eq op :call-sym) (eq (ir-insn-aux i) 'cl:abs) (= (length args) 2)
                      (eq (ir-val-type (second args)) :complex-f64))
                 (emit :complex-magnitude (list (part (second args) 0) (part (second args) 1)) nil dst))
                (t (vector-push-extend i new)))))
          (setf (ir-block-insns bb) new))))))

(defun index-below-on-path-p (index bb bound &optional array)
  (or (and (integerp bound) (ir-val-hi index) (< (ir-val-hi index) bound))
      (loop for child = bb then parent
            for parent = (ir-block-idom child)
            while (and parent (not (eq parent child)))
            thereis
            (when (equal (ir-block-preds child) (list parent))
              (let* ((term (ir-block-last parent))
                     (def (and term (eq (ir-insn-op term) :cond-br)
                               (ir-val-def (first (ir-insn-args term))))))
                (when (and def (eq (ir-insn-op def) :cmp-generic)
                           (not (eq (car (ir-insn-aux term)) (cdr (ir-insn-aux term)))))
                  (let* ((args (ir-insn-args def))
                         (rhs (second args))
                         (hi (or (ir-val-hi rhs) (and (eq (ir-val-type rhs) :fixnum) +col-fixnum-max+)))
                         (yes (eq child (car (ir-insn-aux term))))
                         (op (ir-insn-aux def)))
                    (and (type-subtypep (ir-val-type rhs) :integer)
                         (eq (ir-copy-source (first args)) (ir-copy-source index))
                         (or (and (if yes (eq op :<) (eq op :>=)) (ir-val-p bound)
                                  (eq (ir-copy-source rhs) (ir-copy-source bound)))
                             (and (integerp bound) hi
                                  (case op
                                    (:< (and yes (<= hi bound)))
                                    (:<= (and yes (< hi bound)))
                                    (:>= (and (not yes) (<= hi bound)))
                                    (:> (and (not yes) (< hi bound)))))
                             (and array (if yes (eq op :<) (eq op :>=))
                                  (let ((limit (ir-val-def (ir-copy-source (second args)))))
                                    (and limit (eq (ir-insn-op limit) :length-generic)
                                         (eq (ir-copy-source (first (ir-insn-args limit)))
                                             (ir-copy-source array))))))))))))))

(defun ir-refine-index-operations (fn)
  (loop for bb across (ir-func-blocks fn) do
    (loop for insn across (ir-block-insns bb)
          when (and (member (ir-insn-op insn) '(:add-generic :sub-generic))
                    (not (eq (ir-val-type (ir-insn-dst insn)) :fixnum))) do
            (let* ((args (ir-insn-args insn)) (x (first args)) (y (second args))
                   (n (ir-val-const-val y)))
              (when (and (eq (ir-val-type x) :fixnum) (ir-val-const-p y) (typep n '(signed-byte 62)))
                (let ((step (if (eq (ir-insn-op insn) :add-generic) n (- n))))
                  (when (and (plusp step) (index-below-on-path-p x bb (- (1+ +col-fixnum-max+) step)))
                    (setf (ir-val-type (ir-insn-dst insn)) :fixnum)))))
          when (member (ir-insn-op insn) '(:aref-generic :aset-generic)) do
            (destructuring-bind (array index &optional value) (ir-insn-args insn)
              (let* ((def (ir-val-def (ir-copy-source array)))
                     (op (and def (ir-insn-op def)))
                     (f64 (eq op :alloc-sized-f64))
                     (dim (cond (f64 (first (ir-insn-args def)))
                                ((and (eq op :call-sym) (eq (ir-insn-aux def) 'col::%make-u32-init))
                                 (second (ir-insn-args def)))))
                     (n (and dim (ir-val-const-p dim) (ir-val-const-val dim))))
                (when (and def (eq (ir-insn-op def) :call-sym)
                           (member (ir-insn-aux def) '(col::%make-u8-init col::%make-i64-init))
                           (member (ir-val-type array) '(:checked-u8-vector :checked-i64-vector))
                           (eq (ir-val-type index) :fixnum)
                           (ir-val-lo index) (<= 0 (ir-val-lo index))
                           (eq (ir-val-type (second (ir-insn-args def))) :fixnum)
                           (index-below-on-path-p index bb (second (ir-insn-args def))))
                  (setf (ir-insn-aux insn) :in-bounds))
                (when (and (integerp n) (eq (ir-val-type index) :fixnum)
                           (ir-val-lo index) (<= 0 (ir-val-lo index))
                           (index-below-on-path-p index bb n)
                           (or f64 (null value)
                               (and (ir-val-lo value) (ir-val-hi value)
                                    (<= 0 (ir-val-lo value) (ir-val-hi value) #xffffffff))))
                  (setf (ir-insn-aux insn) (if f64 :bounded-f64 :bounded-u32))))))))

(defun direct-f64-libm-op (index)
  (case index
    (#.+rt-math-sin+ :fsin) (#.+rt-math-cos+ :fcos) (#.+rt-math-atan2+ :fatan2)
    (#.+rt-math-exp+ :fexp) (#.+rt-math-log+ :flog) (#.+rt-math-pow+ :fpow) (#.+rt-math-sinh+ :fsinh)
    (#.col-abi::+rt-math-log1p+ :flog1p)))

(defun prefer-bignum-arithmetic-p (args)
  (and (every (lambda (v) (type-subtypep (ir-val-type v) :integer)) args)
       (some (lambda (v)
               (let ((def (ir-val-def (ir-copy-source v))))
                 (or (and (ir-val-lo v) (> (ir-val-lo v) +col-fixnum-max+))
                     (and (ir-val-hi v) (< (ir-val-hi v) +col-fixnum-min+))
                     (and def (eq (ir-insn-op def) :call-c)
                          (member (ir-insn-aux def) '(#.+rt-bignum-add+ #.+rt-bignum-sub+ #.+rt-bignum-mul+))))))
             args)))

(defun constant-double-from-integer-range (v)
  ;; Integer-to-double conversion is monotone. Avoid host overflow at the endpoints.
  (let ((lo (ir-val-lo v)) (hi (ir-val-hi v)))
    (when (and (type-subtypep (ir-val-type v) :integer) lo hi
               (<= (max (integer-length lo) (integer-length hi)) 1023))
      (let ((d (float lo 1d0)))
        (when (= d (float hi 1d0)) d)))))

(defun ir-specialize-ops (fn)
  "Lower generic arithmetic/array ops into unboxed i64/f64 ops whenever types allow!"
  (declare (optimize (speed 3) (safety 0)))
  (flet ((unbox-shift-p (value count result)
           (and (eq (ir-val-type value) :fixnum)
                (eq (ir-val-type count) :fixnum)
                (or (eq (ir-val-type result) :fixnum)
                    (and (ir-val-const-p count) (<= (ir-val-const-val count) 0))))))
    (loop for bb across (ir-func-blocks fn) do
      (let* ((old (ir-block-insns bb))
             (needs-rewrite nil))
        (loop for insn across old do
          (when (or (ir-insn-dead-p insn)
                    (case (ir-insn-op insn)
                      ((:add-generic :sub-generic :mul-generic :div-generic
                        :cmp-generic :sqrt-generic :checked-vector-ref :complex-magnitude :word-binary :word-shift :word-mask
                        :logand-generic :logior-generic :logxor-generic :ash-generic
                        :imaginary-sqrt :bounded-math :df-add :df-sub :df-mul :df-div :df-sqrt :df-abs :df-neg
                        :fixnum->dfloat :dfloat->fixnum :fixnum->sfloat
                        :fx-mul :fx-div :fx-rem :fx-and :fx-ior :fx-xor :fx-not :fx-ash
                        :length-generic :aref-generic :aset-generic :aref-f64 :aset-f64 :integer-range-p :aref2-generic :checked-char)
                       t)
                      (:call (let ((def (ir-val-def (first (ir-insn-args insn)))))
                               (and def (eq (ir-insn-op def) :sym-setf-fn)
                                    (equal (ir-insn-aux def) '(setf sbit)))))
                      (:call-c-f64 (direct-f64-libm-op (ir-insn-aux insn)))
                      (:call-sym
                       (case (ir-insn-aux insn)
                         ((cl:- cl:integer-length cl:coerce cl:min cl:max cl:signum cl:sbit cl:eql cl:length cl:float cl:sin cl:cos cl:atan cl:ash
                           cl:logand cl:logior cl:logxor cl:lognot cl:logcount cl:abs cl:rem cl:mod cl:complex col::%aset2 cl:bit col::%make-matrix col::%make-i64-init)
                          t)
                         (otherwise nil)))
                      (otherwise nil)))
            (setf needs-rewrite t)
            (return)))
        (when needs-rewrite
          (let ((new (make-array (+ (length old) 4) :adjustable t :fill-pointer 0)))
            (labels ((push-i (op dst args aux)
                       (let ((i (%make-ir-insn op dst args aux bb)))
                         (when dst (setf (ir-val-def dst) i))
                         (vector-push-extend i new)
                         i))
                 (ensure-i64 (v)
                   (if (eq (ir-val-rep v) :i64)
                       v
                       (if (and (ir-val-const-p v) (integerp (ir-val-const-val v)))
                           (let ((cv (ir-new-val fn :rep :i64 :type :fixnum)))
                             (setf (ir-val-const-p cv) t (ir-val-const-val cv) (ir-val-const-val v))
                             (push-i :const-i64 cv nil (ir-val-const-val v))
                             cv)
                           (let ((uv (ir-new-val fn :rep :i64 :type :fixnum)))
                             (push-i :unbox-fixnum uv (list v) nil)
                             uv))))
                 (checked-index (idx size known-size)
                   (let ((fixnum-p (eq (ir-val-type idx) :fixnum)))
                     (unless (and known-size fixnum-p (ir-val-lo idx) (ir-val-hi idx)
                                  (<= 0 (ir-val-lo idx)) (< (ir-val-hi idx) known-size))
                       (push-i :check-array-axis nil
                               (list (if fixnum-p (ensure-i64 idx) idx) size)
                               (and fixnum-p :raw)))
                     (ensure-i64 idx)))
                 (vector-index (arr idx aux)
                   (if (member aux '(:unchecked :bounded-u32 :in-bounds :bounded-f64))
                       (ensure-i64 idx)
                       (let* ((def (ir-val-def (ir-copy-source arr)))
                              (dim (vector-constructor-dimension def))
                              (bound (if (and dim (eq (ir-val-type dim) :fixnum))
                                         (if (ir-val-const-p dim) (ir-val-const-val dim) dim)
                                         (let ((dims (and dim (constructor-dimensions fn def))))
                                           (and (null (cdr dims)) (integerp (car dims)) (car dims))))))
                         (if (and (eq (ir-val-type idx) :fixnum) (ir-val-lo idx) (<= 0 (ir-val-lo idx))
                                  (index-below-on-path-p idx bb bound arr))
                             (ensure-i64 idx)
                             (let ((size (cond ((integerp bound) (word-constant bound))
                                               (bound (ensure-i64 bound))
                                               (t (let ((v (ir-new-val fn :rep :i64 :type :fixnum)))
                                                    (push-i :vlen v (list arr) nil)
                                                    v)))))
                               (checked-index idx size nil))))))
                 (call-array-helper (name dst args)
                   (let ((sym (ir-new-val fn :type :symbol)))
                     (push-i :const-pool sym nil (ir-add-const fn name))
                     (push-i :call-sym dst (cons sym args) name)))
                 (sbit-args (args)
                   (let* ((allocation (ir-val-def (first args)))
                          (dim (and allocation (eq (ir-insn-op allocation) :call-sym)
                                    (eq (ir-insn-aux allocation) 'cl:make-array)
                                    (second (ir-insn-args allocation)))))
                     (if (and dim (type-subtypep (ir-val-type dim) :number))
                         (append args (list dim))
                         args)))
                 (read-double (dst storage index)
                   (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                     (push-i :aref-f64-raw raw (list storage index) nil)
                     (push-i :box-f64 dst (list raw) nil)))
                 (word-constant (n)
                   (let* ((bits (ldb (byte 64 0) n))
                          (v (ir-new-val fn :rep :i64 :type :integer)))
                     (push-i :const-i64 v nil bits)
                     v))
                 (matrix-access (args dst storep)
                   (let* ((arr (first args)) (ty (ir-val-type arr)) (value (fourth args)))
                     (when (and (consp ty) (eq (car ty) :matrix)
                                (member (second ty) '(:simple-vector :vec-f64 :vec-u8 :simple-bit-vec
                                                      :simple-string :simple-bstring))
                                (or (not storep) (eq (second ty) :simple-vector)
                                    (and (eq (second ty) :vec-f64) (eq (ir-val-type value) :double-float))
                                    (and (eq (second ty) :simple-string) (eq (ir-val-type value) :character))))
                       (let ((sizes nil) (indices (cdr args))
                             (data (ir-new-val fn :type (second ty))))
                         (loop for dim in (list (fourth ty) (third ty))
                               for axis-op in '(:matrix-rows :matrix-columns)
                               for idx in indices do
                           (let ((size (if (integerp dim) (word-constant dim)
                                           (let ((v (ir-new-val fn :type :fixnum)))
                                             (push-i axis-op v (list arr) nil)
                                             (ensure-i64 v)))))
                             (unless (and (integerp dim) (eq (ir-val-type idx) :fixnum)
                                          (ir-val-lo idx) (ir-val-hi idx)
                                          (<= 0 (ir-val-lo idx)) (< (ir-val-hi idx) dim))
                               (if (eq (ir-val-type idx) :fixnum)
                                   (push-i :check-array-axis nil (list (ensure-i64 idx) size) :raw)
                                   (push-i :check-array-axis nil (list idx size) nil)))
                             (push size sizes)))
                         (let ((row (ir-new-val fn :rep :i64 :type :fixnum))
                               (off (ir-new-val fn :rep :i64 :type :fixnum)))
                           (push-i :imul row (list (ensure-i64 (second args)) (first sizes)) nil)
                           (push-i :iadd off (list row (ensure-i64 (third args))) nil)
                           (push-i :matrix-storage data (list arr) nil)
                           (if storep
                               (progn
                                 (ecase (second ty)
                                   (:simple-vector (push-i :svset-raw nil (list data off value) nil))
                                   (:vec-f64 (push-i :aset-f64-raw nil (list data off (ensure-f64 value)) nil))
                                   (:simple-string
                                    (let ((code (ir-new-val fn :type :fixnum)))
                                      (push-i :unbox-char code (list value) nil)
                                      (push-i :aset-u32-raw nil (list data off (ensure-i64 code)) nil))))
                                 (push-i :copy dst (list value) nil))
                               (case (second ty)
                                 (:simple-vector (push-i :svref-raw dst (list data off) nil))
                                 (:simple-bstring (push-i :aref-bchar-raw dst (list data off) nil))
                                 (:simple-string
                                  (let ((raw (ir-new-val fn :rep :i64 :type :fixnum))
                                        (code (ir-new-val fn :type :fixnum)))
                                    (push-i :aref-u32-raw raw (list data off) nil)
                                    (push-i :box-fixnum code (list raw) nil)
                                    (push-i :box-char dst (list code) nil)))
                                 (:simple-bit-vec
                                  (let ((boxed (ir-new-val fn :type :fixnum)))
                                    (push-i :box-fixnum boxed (list off) nil)
                                    (push-i :sbit-ref dst (list data boxed) nil)))
                                 (:vec-u8
                                  (let ((v (ir-new-val fn :rep :i64 :type :fixnum)))
                                    (push-i :aref-u8-raw v (list data off) nil)
                                    (push-i :box-fixnum dst (list v) nil)))
                                 (:vec-f64
                                  (let ((v (ir-new-val fn :rep :f64 :type :double-float)))
                                    (push-i :aref-f64-raw v (list data off) nil)
                                    (push-i :box-f64 dst (list v) nil))))))
                         t))))
                 (ensure-word (v)
                   (cond ((eq (ir-val-rep v) :i64) v)
                         ((word-literal fn v) (word-constant (word-literal fn v)))
                         ((eq (ir-val-type v) :fixnum) (ensure-i64 v))
                         (t (let ((raw (ir-new-val fn :rep :i64 :type :integer)))
                              (push-i :integer-low-word raw (list v) nil)
                              raw))))
                 (signed-right-shift (value count dst)
                   (let ((shift (word-literal fn count)))
                     (when (and shift (minusp shift) (eq (ir-val-type value) :s64))
                       (let ((raw (ir-new-val fn :rep :i64 :type :fixnum)))
                         (push-i :ishr-imm raw (list (ensure-word value)) (min 63 (- shift)))
                         (push-i :box-fixnum dst (list raw) nil)))))
                 (ensure-f32 (v)
                   (let ((raw (ir-new-val fn :rep :f32 :type :single-float)))
                     (cond ((eq (ir-val-type v) :fixnum)
                            (push-i :i64->f32 raw (list (ensure-i64 v)) nil))
                           ((ir-val-const-p v)
                            (push-i :const-f32 raw nil (ir-val-const-val v)))
                           (t (push-i :unbox-f32 raw (list v) nil)))
                     raw))
                 (ensure-f64 (v)
                   (cond
                     ((eq (ir-val-type v) :single-float)
                      (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                        (push-i :f32->f64 raw (list (ensure-f32 v)) nil)
                        raw))
                     ((mixed-extremum-p v)
                      (let* ((def (ir-val-def v))
                             (raw (ir-new-val fn :rep :f64 :type :double-float)))
                        (push-i :fextremum raw (mapcar #'ensure-f64 (cdr (ir-insn-args def)))
                                (ir-insn-aux def))
                        raw))
                     ((eq (ir-val-rep v) :f64) v)
                     ((and (ir-val-const-p v) (typep (ir-val-const-val v) 'double-float))
                      (let ((cv (ir-new-val fn :rep :f64 :type :double-float)))
                        (setf (ir-val-const-p cv) t (ir-val-const-val cv) (ir-val-const-val v))
                        (push-i :const-f64 cv nil (ir-val-const-val v))
                        cv))
                     ((and (ir-val-const-p v) (integerp (ir-val-const-val v)))
                      (let* ((dv (float (ir-val-const-val v) 1.0d0))
                             (cv (ir-new-val fn :rep :f64 :type :double-float)))
                        (setf (ir-val-const-p cv) t (ir-val-const-val cv) dv)
                        (push-i :const-f64 cv nil dv)
                        cv))
                     ((eq (ir-val-type v) :fixnum)
                      (let* ((iv (ensure-i64 v))
                             (fv (ir-new-val fn :rep :f64 :type :double-float)))
                        (push-i :i64->f64 fv (list iv) nil)
                        fv))
                     (t
                      (let ((uv (ir-new-val fn :rep :f64 :type :double-float)))
                        (push-i :unbox-f64 uv (list v) nil)
                        uv)))))
          (loop for insn across old do
            (if (ir-insn-dead-p insn)
                nil
                (let ((op (ir-insn-op insn))
                      (dst (ir-insn-dst insn))
                      (args (ir-insn-args insn))
                      (aux (ir-insn-aux insn)))
                  (case op
                    (:checked-char
                     (let* ((str (first args)) (idx (second args)) (def (ir-val-def str))
                            (literal (and def (eq (ir-insn-op def) :const-pool)
                                          (aref (ir-func-consts fn) (ir-insn-aux def)))))
                       (if (typep literal 'simple-base-string)
                           (let ((len (length literal)))
                             (push-i :aref-bchar-raw dst
                                     (list str (checked-index idx (word-constant len) len)) nil))
                           (vector-push-extend insn new))))
                    (:checked-vector-ref
                     (let* ((vec (first args)) (idx (second args)) (def (ir-val-def vec))
                            (size (and def
                                       (case (ir-insn-op def)
                                         (:call-sym
                                          (when (eq (ir-insn-aux def) 'cl:vector)
                                            (length (cdr (ir-insn-args def)))))
                                         (:alloc-vec
                                          (destructuring-bind (wt len width) (ir-insn-args def)
                                            (declare (ignore width))
                                            (when (and (ir-val-const-p wt) (eql (ir-val-const-val wt) 8)
                                                       (ir-val-const-p len) (integerp (ir-val-const-val len)))
                                              (ir-val-const-val len))))))))
                       (let ((ty (ir-val-type vec)))
                         (cond
                           ((and (eq aux 'cl:row-major-aref)
                                 (consp ty) (eq (second ty) :vec-f64))
                            (let* ((storage (ir-new-val fn :type :vec-f64))
                                   (len (and (integerp (third ty)) (integerp (fourth ty))
                                             (* (third ty) (fourth ty))))
                                   (bound (if len (word-constant len)
                                              (ir-new-val fn :rep :i64 :type :fixnum))))
                              (push-i :matrix-storage storage (list vec) nil)
                              (unless len (push-i :vlen bound (list storage) nil))
                              (read-double dst storage (checked-index idx bound len))))
                           ((and size (eq (ir-val-type idx) :fixnum) (ir-val-lo idx) (ir-val-hi idx)
                                 (<= 0 (ir-val-lo idx)) (< (ir-val-hi idx) size))
                            (push-i :svref-raw dst (list vec (ensure-i64 idx)) nil))
                           (t (vector-push-extend insn new))))))
                    (:complex-magnitude
                     (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                       (push-i :fhypot raw (mapcar #'ensure-f64 args) nil)
                       (push-i :box-f64 dst (list raw) nil)))
                    (:word-binary
                     (setf (ir-val-rep dst) :i64)
                     (push-i aux dst (mapcar #'ensure-word args) nil))
                    (:word-shift
                     (let ((raw (ensure-word (first args))))
                       (setf (ir-val-rep dst) :i64)
                       (cond ((null aux)
                              (push-i :word-ash dst (list raw (ensure-i64 (second args)))
                                      (eq (ir-val-type (first args)) :u64)))
                             ((or (>= aux 64) (and (<= aux -64) (eq (ir-val-type (first args)) :u64)))
                              (push-i :const-i64 dst nil 0))
                             ((minusp aux)
                              (push-i (if (eq (ir-val-type (first args)) :u64) :iushr-imm :ishr-imm)
                                      dst (list raw) (min 63 (- aux))))
                             (t (push-i :ishl-imm dst (list raw) aux)))))
                    (:imaginary-sqrt
                     (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                       (push-i :fsqrt-imag raw (list (ensure-f64 (first args))) nil)
                       (push-i :box-f64 dst (list raw) nil)))
                    (:bounded-math
                     (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                       (case aux
                         (:fscale-normal
                          (push-i aux raw (list (ensure-f64 (first args)) (ensure-i64 (second args))) nil))
                         (:fscale-product
                          (let ((one (ir-new-val fn :rep :f64 :type :double-float))
                                (factor (ir-new-val fn :rep :f64 :type :double-float)))
                            (push-i :const-f64 one nil 1d0)
                            (push-i :fscale-normal factor (list one (ensure-i64 (second args))) nil)
                            (push-i :fmul-rounded raw (list (ensure-f64 (first args)) factor) nil)))
                         (:fpow
                          (let* ((power (second args)) (def (ir-val-def power))
                                 (literal (and def (eq (ir-insn-op def) :const-pool)
                                               (aref (ir-func-consts fn) (ir-insn-aux def)))))
                            (push-i aux raw
                                    (list (ensure-f64 (first args))
                                          (if (typep literal 'ratio)
                                              (let ((p (ir-new-val fn :rep :f64 :type :double-float)))
                                                (push-i :const-f64 p nil (float literal 1d0))
                                                p)
                                              (ensure-f64 power))) nil)))
                         (t (push-i aux raw (mapcar #'ensure-f64 args) nil)))
                       (push-i :box-f64 dst (list raw) nil)))
                    (:call-c-f64
                     (let ((op (direct-f64-libm-op aux)))
                       (if op
                           (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                             (push-i op raw (mapcar #'ensure-f64 args) nil)
                             (push-i :box-f64 dst (list raw) nil))
                           (vector-push-extend insn new))))
                    (:word-mask
                     (let ((raw (ensure-word (first args))))
                       (unless (= aux #xffffffffffffffff)
                         (let ((masked (ir-new-val fn :rep :i64 :type :integer)))
                           (push-i :iand masked (list raw (word-constant aux)) nil)
                           (setf raw masked)))
                       (push-i (if (<= aux +col-fixnum-max+) :box-fixnum :box-u64) dst (list raw) nil)))
                    ((:add-generic :sub-generic :mul-generic :div-generic)
                     (let* ((a (first args)) (b (second args))
                            (ta (ir-val-type a)) (tb (ir-val-type b))
                            (td (ir-val-type dst)))
                        (cond
                         ;; Double-float arithmetic -> unboxed f64! (Only when BOTH operands are proven f64 or fixnum!)
                         ((and (or (member op '(:add-generic :sub-generic :mul-generic))
                                   (and (eq ta :double-float) (eq tb :double-float))
                                   (and (eq op :div-generic) (ir-val-const-p b)
                                        (realp (ir-val-const-val b)) (not (zerop (ir-val-const-val b)))))
                               (or (eq ta :double-float) (eq tb :double-float) (eq td :double-float))
                               (or (member ta '(:double-float :single-float :fixnum))
                                   (and (eq tb :double-float) (mixed-extremum-p a)))
                               (or (member tb '(:double-float :single-float :fixnum))
                                   (and (eq ta :double-float) (mixed-extremum-p b))))
                          (let* ((fa (ensure-f64 a))
                                 (fb (ensure-f64 b))
                                 (fop (ecase op
                                        (:add-generic :fadd)
                                        (:sub-generic :fsub)
                                        (:mul-generic
                                         (if (some (lambda (v)
                                                     (and (ir-val-const-p v)
                                                          (<= -1 (ir-val-const-val v) 1)))
                                                   args)
                                             :fmul-rounded :fmul-checked))
                                        (:div-generic
                                         (if (or (eq aux :nonzero-divisor)
                                                 (and (ir-val-const-p b) (not (zerop (ir-val-const-val b)))))
                                             :fdiv :fdiv-checked))))
                                 (fres (ir-new-val fn :rep :f64 :type :double-float)))
                            (push-i fop fres (list fa fb) nil)
                            (push-i :box-f64 dst (list fres) nil)))
                         ((and (eq td :single-float)
                               (or (and (eq ta :single-float) (eq tb :single-float)
                                        (member op '(:add-generic :sub-generic :mul-generic)))
                                   (and (eq op :mul-generic)
                                        (or (and (eq ta :single-float) (eq tb :fixnum))
                                            (and (eq ta :fixnum) (eq tb :single-float))))))
                          (let ((raw (ir-new-val fn :rep :f32 :type :single-float)))
                            (push-i (ecase op (:add-generic :f32-add) (:sub-generic :f32-sub)
                                              (:mul-generic :f32-mul))
                                    raw (list (ensure-f32 a) (ensure-f32 b)) nil)
                            (push-i :box-f32 dst (list raw) nil)))
                         ((and (not (eq op :div-generic)) (prefer-bignum-arithmetic-p args))
                          (push-i :call-c dst args (ecase op (:add-generic +rt-bignum-add+)
                                                          (:sub-generic +rt-bignum-sub+)
                                                          (:mul-generic +rt-bignum-mul+))))
                         ;; A pair of fixnums can always be added or subtracted in
                         ;; a signed word. Keep literal offsets in the immediate path.
                         ((and (member op '(:add-generic :sub-generic)) (not (eq td :fixnum))
                               (eq ta :fixnum) (eq tb :fixnum)
                               (or (eq td :s64) (and (not (ir-val-const-p a)) (not (ir-val-const-p b)))))
                          (let ((raw (ir-new-val fn :rep :i64 :type :s64)))
                            (push-i (if (eq op :add-generic) :iadd :isub)
                                    raw (list (ensure-i64 a) (ensure-i64 b)) nil)
                            (push-i :box-s64 dst (list raw) nil)))
                         ((and (eq op :mul-generic) (eq ta :fixnum) (eq tb :fixnum)
                               (not (eq td :fixnum)) (ir-val-lo dst) (ir-val-hi dst)
                               (<= (- (ash 1 63)) (ir-val-lo dst) (ir-val-hi dst) (1- (ash 1 63))))
                          (let ((raw (ir-new-val fn :rep :i64 :type :s64)))
                            (push-i :imul raw (list (ensure-i64 a) (ensure-i64 b)) nil)
                            (push-i :box-s64 dst (list raw) nil)
                            (setf (ir-val-type dst) :s64)))
                         ;; A known fixnum result is exact in a signed word.
                         ((and (not (eq op :div-generic))
                               (member ta '(:fixnum :s64)) (member tb '(:fixnum :s64))
                               (eq td :fixnum))
                          (let* ((ia (if (eq ta :fixnum) (ensure-i64 a) (ensure-word a)))
                                 (ib (if (eq tb :fixnum) (ensure-i64 b) (ensure-word b)))
                                 (iop (ecase op
                                        (:add-generic :iadd)
                                        (:sub-generic :isub)
                                        (:mul-generic :imul)))
                                 (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i iop ires (list ia ib) nil)
                            (push-i :box-fixnum dst (list ires) nil)))
                         (t (vector-push-extend insn new)))))

                    (:sqrt-generic
                     (let* ((x (first args)) (lo (ir-val-lo x)) (hi (ir-val-hi x)))
                       (cond ((and (eq (ir-val-type x) :double-float) (eq (ir-val-type dst) :double-float))
                              (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                                (push-i :fsqrt raw (list (ensure-f64 x)) nil)
                                (push-i :box-f64 dst (list raw) nil)))
                             ((and (type-subtypep (ir-val-type x) :integer) lo hi
                                   (> lo +col-fixnum-max+) (<= (integer-length hi) 254))
                              ;; The square root fits binary32.
                              (let ((d (constant-double-from-integer-range x)))
                                (if d
                                    (push-i :const-tagged dst nil (box-sfloat (single-to-ieee32 (float (sqrt d) 1f0))))
                                    (push-i :call-c dst args 323))))
                             (t (vector-push-extend insn new)))))
                    (:cmp-generic
                     (let* ((a (first args)) (b (second args))
                            (ta (ir-val-type a)) (tb (ir-val-type b)))
                       (cond
                         ((and (or (member ta '(:single-float :double-float))
                                   (member tb '(:single-float :double-float)))
                               (every (lambda (v)
                                        (or (member (ir-val-type v) '(:single-float :double-float))
                                            (and (eq (ir-val-type v) :fixnum)
                                                 (ir-val-lo v) (ir-val-hi v)
                                                 (<= (- (ash 1 53)) (ir-val-lo v)
                                                     (ir-val-hi v) (ash 1 53)))))
                                      args))
                          (let ((fa (ensure-f64 a)) (fb (ensure-f64 b)))
                            (push-i :fcmp-bool dst (list fa fb) aux)))
                         ((and (member ta '(:fixnum :s64)) (member tb '(:fixnum :s64)))
                          (let ((ia (if (eq ta :fixnum) (ensure-i64 a) (ensure-word a)))
                                (ib (if (eq tb :fixnum) (ensure-i64 b) (ensure-word b))))
                            (push-i :icmp-bool dst (list ia ib) aux)))
                         (t (vector-push-extend insn new)))))

                    ((:logand-generic :logior-generic :logxor-generic)
                     (let ((a (first args)) (b (second args)))
                       (cond
                         ((and (eq aux :unsigned-word) (member op '(:logior-generic :logxor-generic)))
                          (let ((raw (ir-new-val fn :rep :i64 :type :integer)))
                            (push-i (if (eq op :logior-generic) :ior :ixor) raw (mapcar #'ensure-word args) nil)
                            (push-i :box-u64 dst (list raw) nil)))
                         ((and (eq (ir-val-type a) :fixnum)
                                (eq (ir-val-type b) :fixnum))
                           (let* ((ia (ensure-i64 a))
                                  (ib (ensure-i64 b))
                                  (iop (ecase op
                                         (:logand-generic :iand)
                                         (:logior-generic :ior)
                                         (:logxor-generic :ixor)))
                                  (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                             (push-i iop ires (list ia ib) nil)
                             (push-i :box-fixnum dst (list ires) nil)))
                         ((prefer-bignum-arithmetic-p args)
                          (push-i :call-c dst args (ecase op (:logand-generic +rt-bignum-logand+)
                                                          (:logior-generic +rt-bignum-logior+)
                                                          (:logxor-generic +rt-bignum-logxor+))))
                         (t (vector-push-extend insn new)))))

                    (:ash-generic
                     (let ((a (first args)) (b (second args)))
                       (cond
                         ((signed-right-shift a b dst))
                         ((and (eq (ir-val-type a) :u64)
                               (typep (word-literal fn b) '(integer * 0)))
                          (let ((shift (- (word-literal fn b)))
                                (raw (ir-new-val fn :rep :i64 :type :integer)))
                            (if (>= shift 64)
                                (push-i :const-tagged dst nil 0)
                                (progn
                                  (push-i :iushr-imm raw (list (ensure-word a)) shift)
                                  (push-i :box-u64 dst (list raw) nil)))))
                         ((and (ir-val-const-p b)
                               (integerp (ir-val-const-val b))
                               (<= -62 (ir-val-const-val b) 62))
                          (let ((sh (ir-val-const-val b)))
                            (if (unbox-shift-p a b dst)
                                (let ((ia (ensure-i64 a)))
                                  (cond
                                    ((= sh 0) (push-i :box-fixnum dst (list ia) nil))
                                    ((< sh 0)
                                     (let ((ires (ir-new-val fn :rep :i64 :type :fixnum)))
                                       (push-i :ishr-imm ires (list ia) (- sh))
                                       (push-i :box-fixnum dst (list ires) nil)))
                                    (t
                                     (let ((ires (ir-new-val fn :rep :i64 :type :fixnum)))
                                       (push-i :ishl-imm ires (list ia) sh)
                                       (push-i :box-fixnum dst (list ires) nil)))))
                                (if (= sh 0)
                                    (vector-push-extend insn new)
                                    (push-i :ash-imm-generic dst (list a) sh)))))
                         ((unbox-shift-p a b dst)
                          (let* ((ia (ensure-i64 a))
                                 (ib (ensure-i64 b))
                                 (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :iash ires (list ia ib) nil)
                            (push-i :box-fixnum dst (list ires) nil)))
                         (t (vector-push-extend insn new)))))

                    ;; Low-level explicit df/fx intrinsics -> unboxed f64/i64!
                    ((:df-add :df-sub :df-mul :df-div)
                     (let* ((fa (ensure-f64 (first args)))
                            (fb (ensure-f64 (second args)))
                            (fop (ecase op (:df-add :fadd) (:df-sub :fsub)
                                           (:df-mul :fmul) (:df-div :fdiv)))
                            (fres (ir-new-val fn :rep :f64 :type :double-float)))
                       (push-i fop fres (list fa fb) nil)
                       (push-i :box-f64 dst (list fres) nil)))
                    ((:df-sqrt :df-abs :df-neg)
                     (let* ((fa (ensure-f64 (first args)))
                            (fop (ecase op (:df-sqrt :fsqrt) (:df-abs :fabs) (:df-neg :fneg)))
                            (fres (ir-new-val fn :rep :f64 :type :double-float)))
                       (push-i fop fres (list fa) nil)
                       (push-i :box-f64 dst (list fres) nil)))
                    (:fixnum->sfloat
                     (let ((raw (ir-new-val fn :rep :f32 :type :single-float)))
                       (push-i :i64->f32 raw (list (ensure-i64 (first args))) nil)
                       (push-i :box-f32 dst (list raw) nil)))
                    (:fixnum->dfloat
                     (let* ((ia (ensure-i64 (first args)))
                            (fres (ir-new-val fn :rep :f64 :type :double-float)))
                       (push-i :i64->f64 fres (list ia) nil)
                       (push-i :box-f64 dst (list fres) nil)))
                    (:dfloat->fixnum
                     (let* ((fa (ensure-f64 (first args)))
                            (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                       (push-i :f64->i64 ires (list fa) (ir-insn-aux insn))
                       (push-i :box-fixnum dst (list ires) nil)))
                    ((:fx-mul :fx-div :fx-rem :fx-and :fx-ior :fx-xor)
                     (let* ((ia (ensure-i64 (first args)))
                            (ib (ensure-i64 (second args)))
                            (iop (ecase op (:fx-mul :imul) (:fx-div :idiv) (:fx-rem :irem)
                                           (:fx-and :iand) (:fx-ior :ior) (:fx-xor :ixor)))
                            (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                       (push-i iop ires (list ia ib) nil)
                       (push-i :box-fixnum dst (list ires) nil)))
                    (:fx-not
                     (let* ((ia (ensure-i64 (first args)))
                            (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                       (push-i :inot ires (list ia) nil)
                       (push-i :box-fixnum dst (list ires) nil)))
                    (:fx-ash
                     (let ((a (first args)) (s (second args)))
                       (if (and (ir-val-const-p s) (integerp (ir-val-const-val s))
                                (<= -62 (ir-val-const-val s) 62))
                           (let ((sh (ir-val-const-val s))
                                 (ia (ensure-i64 a)))
                             (cond
                               ((= sh 0) (push-i :box-fixnum dst (list ia) nil))
                               ((< sh 0)
                                (let ((ires (ir-new-val fn :rep :i64 :type :fixnum)))
                                  (push-i :ishr-imm ires (list ia) (- sh))
                                  (push-i :box-fixnum dst (list ires) nil)))
                               (t
                                (let ((ires (ir-new-val fn :rep :i64 :type :fixnum)))
                                  (push-i :ishl-imm ires (list ia) sh)
                                  (push-i :box-fixnum dst (list ires) nil)))))
                           (vector-push-extend insn new))))

                    (:integer-range-p
                     (let ((x (first args)) (lo (first aux)) (hi (second aux)))
                       (if (eq (ir-val-type x) :fixnum)
                           (let* ((raw (ensure-i64 x))
                                  (offset (if (= lo 0) raw
                                              (let ((v (ir-new-val fn :rep :i64 :type :integer)))
                                                (push-i :isub v (list raw (word-constant lo)) nil)
                                                v))))
                             (push-i :icmp-bool dst (list offset (word-constant (- hi lo))) :unsigned<=))
                           (vector-push-extend insn new))))
                    (:length-generic
                     (if (simple-1d-vec-type-p (ir-val-type (first args)))
                         (let ((ires (ir-new-val fn :rep :i64 :type :fixnum)))
                           (push-i :vlen ires (list (first args)) nil)
                           (push-i :box-fixnum dst (list ires) nil))
                         (vector-push-extend insn new)))

                    (:call
                     (let ((def (ir-val-def (first args))))
                       (if (and def (eq (ir-insn-op def) :sym-setf-fn)
                                (equal (ir-insn-aux def) '(setf sbit)) (= (length args) 4)
                                (eq (ir-val-type (third args)) :simple-bit-vec)
                                (ir-val-lo (second args)) (ir-val-hi (second args))
                                (<= 0 (ir-val-lo (second args)) (ir-val-hi (second args)) 1))
                           (progn
                             (push-i :sbit-set nil (sbit-args (list (third args) (fourth args) (second args))) nil)
                             (push-i :copy dst (list (second args)) nil))
                           (vector-push-extend insn new))))
                    ;; Standard CL function specializations (LENGTH, FLOAT, SIN/COS, ASH, LOGAND/IOR/XOR/NOT, ABS, REM/MOD)
                    (:call-sym
                     (let ((sym aux)
                           (cargs (cdr args)))
                       (cond
                         ((and (eq sym 'col::%make-i64-init) (= (length cargs) 2)
                               (ir-val-const-p (first cargs))
                               (typep (ir-val-const-val (first cargs)) '(integer 0 32))
                               (eq (ir-val-type (second cargs)) :fixnum))
                          (push-i :alloc-small-array dst (list (second cargs))
                                  (list 14 (ir-val-const-val (first cargs)) nil)))
                         ((and (eq sym 'col::%make-matrix) (= (length cargs) 5)
                               (every (lambda (v) (and (ir-val-const-p v)
                                                       (typep (ir-val-const-val v) '(integer 0 32))))
                                      (subseq cargs 0 2))
                               (<= (* (ir-val-const-val (first cargs)) (ir-val-const-val (second cargs))) 32)
                               (ir-val-const-p (third cargs)) (eql (ir-val-const-val (third cargs)) 8))
                          (push-i :alloc-small-array dst (list (fourth cargs))
                                  (list 8 (ir-val-const-val (first cargs)) (ir-val-const-val (second cargs)))))
                         ((and (eq sym 'col::%aset2) (= (length cargs) 4)
                               (matrix-access cargs dst t)))
                         ((and (member sym '(cl:bit cl:sbit)) (= (length cargs) 3)
                               (consp (ir-val-type (first cargs)))
                               (eq (second (ir-val-type (first cargs))) :simple-bit-vec)
                               (matrix-access cargs dst nil)))
                         ((and (eq sym 'cl:integer-length) (= (length cargs) 1)
                               (eq (ir-val-type (first cargs)) :fixnum))
                          (push-i :fixnum-length dst cargs nil))
                         ((and (eq sym 'cl:complex) (= (length cargs) 2)
                               (rational-value-kind fn (first cargs)))
                          (case (rational-value-kind fn (second cargs))
                            (:zero (push-i :copy dst (list (first cargs)) nil))
                            (:nonzero (push-i :alloc-complex dst cargs nil))
                            (otherwise (vector-push-extend insn new))))
                         ((and (float-coercion-p fn sym cargs 'double-float)
                               (exact-double-quotient-operands (first cargs)))
                          (let* ((v (first cargs))
                                 (inputs (ir-insn-args (ir-val-def v)))
                                 (raw (ir-new-val fn :rep :f64 :type :double-float)))
                            (setf (ir-insn-aux (ir-val-def v)) :exact-double-operands)
                            (push-i :fdiv raw (mapcar #'ensure-f64 inputs) nil)
                            (push-i :box-f64 dst (list raw) nil)))
                         ((and (member sym '(cl:min cl:max)) (= (length cargs) 2)
                               (every (lambda (v) (eq (ir-val-type v) :double-float)) cargs))
                          (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                            (push-i :fextremum raw (mapcar #'ensure-f64 cargs) sym)
                            (push-i :box-f64 dst (list raw) nil)))
                         ((and (eq sym 'cl:-) (= (length cargs) 1)
                               (eq (ir-val-type (first cargs)) :fixnum)
                               (ir-val-lo (first cargs)) (> (ir-val-lo (first cargs)) +col-fixnum-min+))
                          (let ((raw (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :ineg raw (list (ensure-i64 (first cargs))) nil)
                            (push-i :box-fixnum dst (list raw) nil)))
                         ((and (member sym '(cl:min cl:max)) (= (length cargs) 2)
                               (every (lambda (v) (eq (ir-val-type v) :fixnum)) cargs))
                          (push-i :fixnum-minmax dst cargs sym))
                         ((and (member sym '(cl:min cl:max)) (= (length cargs) 2)
                               (not (mixed-extremum-p dst)) (not (eq sym (ir-func-name fn))))
                          (push-i :generic-minmax dst cargs sym))
                         ((and (eq sym 'cl:signum) (= (length cargs) 1)
                               (eq (ir-val-type (first cargs)) :fixnum))
                          (push-i :fixnum-signum dst cargs nil))
                         ((and (eq sym 'cl-user::%checked-char-code) (= (length cargs) 1))
                          (let ((arg (first cargs)))
                            (push-i (if (or (eq (ir-val-type arg) :character)
                                            (and (ir-val-const-p arg) (characterp (ir-val-const-val arg))))
                                        :unbox-char :checked-unbox-char)
                                    dst cargs nil)))
                         ((and (eq sym 'cl:code-char) (= (length cargs) 1)
                               (eq (ir-val-type (first cargs)) :fixnum)
                               (ir-val-lo (first cargs)) (ir-val-hi (first cargs))
                               (<= 0 (ir-val-lo (first cargs)) (ir-val-hi (first cargs)) #x10ffff))
                          (push-i :box-char dst cargs nil))
                         ((and (eq sym 'cl:sbit) (= (length cargs) 2)
                               (eq (ir-val-type (first cargs)) :simple-bit-vec))
                          (push-i :sbit-ref dst (sbit-args cargs) nil))
                         ((and (eq sym 'cl:eql) (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 2)
                               (or (member (ir-val-type (first cargs))
                                           '(:fixnum :character :symbol :null :cons :function :simple-bstring :simple-vector))
                                   (member (ir-val-type (second cargs))
                                           '(:fixnum :character :symbol :null :cons :function :simple-bstring :simple-vector))))
                          (push-i :eq dst cargs nil))
                         ((and (eq sym 'cl:eql) (= (length cargs) 2))
                          (push-i :call-c dst cargs col-abi::+rt-eql+))
                         ((and (eq sym 'cl:length) (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 1)
                               (simple-1d-vec-type-p (ir-val-type (first cargs))))
                          (let ((ires (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :vlen ires (list (first cargs)) nil)
                            (push-i :box-fixnum dst (list ires) nil)))
                         ((and (or (float-coercion-p fn sym cargs 'double-float)
                                   (and (eq sym 'cl:float) (= (length cargs) 2)
                                        (eq (ir-val-type (second cargs)) :double-float)))
                               (constant-double-from-integer-range (first cargs)))
                          (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                            (push-i :const-f64 raw nil (float (ir-val-lo (first cargs)) 1d0))
                            (push-i :box-f64 dst (list raw) nil)))
                         ((and (or (float-coercion-p fn sym cargs 'single-float)
                                   (and (eq sym 'cl:float) (= (length cargs) 2)
                                        (eq (ir-val-type (second cargs)) :single-float)))
                               (eq (ir-val-type (first cargs)) :fixnum))
                          (let ((raw (ir-new-val fn :rep :f32 :type :single-float)))
                            (push-i :i64->f32 raw (list (ensure-i64 (first cargs))) nil)
                            (push-i :box-f32 dst (list raw) nil)))
                         ((and (not (eq sym (ir-func-name fn)))
                               (or (and (float-coercion-p fn sym cargs 'double-float)
                                        (member (ir-val-type (first cargs)) '(:fixnum :single-float :double-float)))
                                   (and (eq sym 'cl:float) (= (length cargs) 2)
                                        (eq (ir-val-type (second cargs)) :double-float))))
                          (if (or (member (ir-val-type (first cargs)) '(:fixnum :double-float))
                                  (let* ((v (first cargs)) (def (ir-val-def v)))
                                    (and def (eq (ir-insn-op def) :box-f32)
                                         (eq (ir-insn-op (ir-val-def (first (ir-insn-args def)))) :i64->f32))))
                              (let ((fv (ensure-f64 (first cargs))))
                                (push-i :box-f64 dst (list fv) nil))
                              (let ((fres (ir-new-val fn :rep :f64 :type :double-float)))
                                (push-i :float-df-generic fres (list (first cargs)) nil)
                                (push-i :box-f64 dst (list fres) nil))))
                         ((and (eq sym 'cl:atan) (= (length cargs) 2)
                               (every (lambda (v) (eq (ir-val-type v) :double-float)) cargs))
                          (let ((raw (ir-new-val fn :rep :f64 :type :double-float)))
                            (push-i :fatan2 raw (mapcar #'ensure-f64 cargs) nil)
                            (push-i :box-f64 dst (list raw) nil)))
                         ((and (member sym '(cl:sin cl:cos)) (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 1)
                               (eq (ir-val-type (first cargs)) :single-float))
                          (let ((raw (ir-new-val fn :rep :f32 :type :single-float)))
                            (push-i (if (eq sym 'cl:sin) :fsinf :fcosf)
                                    raw (list (ensure-f32 (first cargs))) nil)
                            (push-i :box-f32 dst (list raw) nil)))
                         ((and (member sym '(cl:sin cl:cos)) (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 1)
                               (eq (ir-val-type (first cargs)) :double-float))
                          (let* ((fa (ensure-f64 (first cargs)))
                                 (fop (if (eq sym 'cl:sin) :fsin :fcos))
                                 (fres (ir-new-val fn :rep :f64 :type :double-float)))
                            (push-i fop fres (list fa) nil)
                            (push-i :box-f64 dst (list fres) nil)))
                         ((and (eq sym 'cl:ash) (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 2))
                          (cond
                            ((signed-right-shift (first cargs) (second cargs) dst))
                            ((and (ir-val-const-p (second cargs))
                                  (integerp (ir-val-const-val (second cargs)))
                                  (<= -62 (ir-val-const-val (second cargs)) 62))
                             (let ((sh (ir-val-const-val (second cargs))))
                               (if (unbox-shift-p (first cargs) (second cargs) dst)
                                   (let ((ia (ensure-i64 (first cargs))))
                                     (cond
                                       ((= sh 0) (push-i :box-fixnum dst (list ia) nil))
                                       ((< sh 0)
                                        (let ((ires (ir-new-val fn :rep :i64 :type :fixnum)))
                                          (push-i :ishr-imm ires (list ia) (- sh))
                                          (push-i :box-fixnum dst (list ires) nil)))
                                       (t
                                        (let ((ires (ir-new-val fn :rep :i64 :type :fixnum)))
                                          (push-i :ishl-imm ires (list ia) sh)
                                          (push-i :box-fixnum dst (list ires) nil)))))
                                   (if (= sh 0)
                                       (vector-push-extend insn new)
                                       (push-i :ash-imm-generic dst (list (first cargs)) sh)))))
                            ((unbox-shift-p (first cargs) (second cargs) dst)
                             (let* ((ia (ensure-i64 (first cargs)))
                                    (ib (ensure-i64 (second cargs)))
                                    (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                               (push-i :iash ires (list ia ib) nil)
                               (push-i :box-fixnum dst (list ires) nil)))
                            (t (vector-push-extend insn new))))
                         ((and (member sym '(cl:logand cl:logior cl:logxor))
                               (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 2))
                          (if (and (eq (ir-val-type (first cargs)) :fixnum)
                                   (eq (ir-val-type (second cargs)) :fixnum))
                              (let* ((ia (ensure-i64 (first cargs)))
                                     (ib (ensure-i64 (second cargs)))
                                     (iop (ecase sym
                                            (cl:logand :iand)
                                            (cl:logior :ior)
                                            (cl:logxor :ixor)))
                                     (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                                (push-i iop ires (list ia ib) nil)
                                (push-i :box-fixnum dst (list ires) nil))
                              (let ((gop (ecase sym
                                           (cl:logand :logand-generic)
                                           (cl:logior :logior-generic)
                                           (cl:logxor :logxor-generic))))
                                (push-i gop dst cargs nil))))
                         ((and (eq sym 'cl:logcount) (= (length cargs) 1)
                               (eq (ir-val-type (first cargs)) :fixnum))
                          (let ((raw (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :ilogcount raw (list (ensure-i64 (first cargs))) nil)
                            (push-i :box-fixnum dst (list raw) nil)))
                         ((and (eq sym 'cl:lognot) (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 1)
                               (eq (ir-val-type (first cargs)) :fixnum))
                          (let* ((ia (ensure-i64 (first cargs)))
                                 (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :inot ires (list ia) nil)
                            (push-i :box-fixnum dst (list ires) nil)))
                         ((and (member sym '(cl:- cl:abs)) (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 1)
                               (eq (ir-val-type (first cargs)) :double-float))
                          (let* ((fa (ensure-f64 (first cargs)))
                                 (fres (ir-new-val fn :rep :f64 :type :double-float)))
                            (push-i (if (eq sym 'cl:-) :fneg :fabs) fres (list fa) nil)
                            (push-i :box-f64 dst (list fres) nil)))
                         ((and (eq sym 'cl:abs) (= (length cargs) 1) (not (eq sym (ir-func-name fn))))
                          (push-i :abs-generic dst cargs nil))
                         ((and (member sym '(cl:mod cl:rem)) (= (length cargs) 2)
                               (eq (ir-val-type (first cargs)) :fixnum)
                               (ir-val-lo (first cargs)) (>= (ir-val-lo (first cargs)) 0)
                               (ir-val-hi (first cargs)) (ir-val-const-p (second cargs))
                               (eq (ir-val-type (second cargs)) :fixnum)
                               (> (ir-val-const-val (second cargs)) 1)
                               (< (* (ir-val-hi (first cargs)) (ir-val-const-val (second cargs)))
                                  (ash 1 64)))
                          (let* ((a (ensure-i64 (first cargs)))
                                 (d (ir-val-const-val (second cargs)))
                                 (inv (word-constant (ceiling (ash 1 64) d)))
                                 (q (ir-new-val fn :rep :i64 :type :fixnum))
                                 (r (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :umulh q (list a inv) nil)
                            (push-i :imsub r (list q (ensure-i64 (second cargs)) a) nil)
                            (push-i :box-fixnum dst (list r) nil)))
                         ((and (eq sym 'cl:rem) (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 2))
                          (let ((b (second cargs)))
                            (if (and (eq (ir-val-type (first cargs)) :fixnum)
                                     (eq (ir-val-type b) :fixnum)
                                     (or (and (ir-val-const-p b)
                                              (integerp (ir-val-const-val b))
                                              (/= (ir-val-const-val b) 0))
                                         (and (ir-val-lo b) (> (ir-val-lo b) 0))))
                                (let* ((ia (ensure-i64 (first cargs)))
                                       (ires (ir-new-val fn :rep :i64 :type :fixnum))
                                       (d (and (ir-val-const-p b) (abs (ir-val-const-val b)))))
                                  (if (and d (not (zerop (logand d (1- d)))))
                                      (let* ((shift (- (integer-length d) 2))
                                             (magic (ceiling (ash 1 (+ 64 shift)) d)))
                                        (push-i :irem ires (list ia (word-constant d) (word-constant magic)) shift))
                                      (push-i :irem ires (list ia (ensure-i64 b)) nil))
                                  (push-i :box-fixnum dst (list ires) nil))
                                (push-i :rem-generic dst cargs nil))))
                         ((and (eq sym 'cl:mod) (not (eq sym (ir-func-name fn)))
                               (= (length cargs) 2))
                          (let ((b (second cargs)))
                            (if (and (eq (ir-val-type (first cargs)) :fixnum)
                                     (eq (ir-val-type b) :fixnum)
                                     (or (and (ir-val-const-p b)
                                              (integerp (ir-val-const-val b))
                                              (/= (ir-val-const-val b) 0))
                                         (and (ir-val-lo b) (> (ir-val-lo b) 0))))
                                (let* ((ia (ensure-i64 (first cargs)))
                                       (ib (ensure-i64 b))
                                       (ires (ir-new-val fn :rep :i64 :type :fixnum)))
                                  (let ((d (and (ir-val-lo (first cargs))
                                                (>= (ir-val-lo (first cargs)) 0)
                                                (ir-val-const-p b) (plusp (ir-val-const-val b))
                                                (ir-val-const-val b))))
                                    (if (and d (not (zerop (logand d (1- d)))))
                                        (let* ((shift (1- (integer-length d)))
                                               (magic (ceiling (ash 1 (+ 64 shift)) d)))
                                          (push-i :imod ires (list ia ib (word-constant magic)) d))
                                        (push-i :imod ires (list ia ib) d)))
                                  (push-i :box-fixnum dst (list ires) nil))
                                (push-i :mod-generic dst cargs nil))))
                         (t (vector-push-extend insn new)))))

                    (:aref2-generic
                     (unless (matrix-access args dst nil) (vector-push-extend insn new)))

                    ;; Specialized array access!
                    (:aref-generic
                     (let* ((arr (first args)) (idx (second args))
                            (at (ir-val-type arr))
                            (def (ir-val-def arr))
                            (view (bounded-simple-vector-view def)))
                       (case (cond ((eq aux :bounded-u32) :vec-u32)
                                   ((and def (eq (ir-insn-op def) :alloc-sized-f64))
                                    :allocated-f64)
                                   ((and def (eq (ir-insn-op def) :alloc-list-vector))
                                    :allocated-list-vector)
                                   (view :bounded-view)
                                   (t at))
                         (:bounded-view
                          (destructuring-bind (source offset count) view
                            (let ((index (ir-new-val fn :rep :i64 :type :fixnum)))
                              (push-i :iadd index (list (checked-index idx (word-constant count) count)
                                                       (ensure-i64 offset)) nil)
                              (push-i :svref-raw dst (list source index) nil))))
                         (:allocated-f64
                          (let ((len (ir-val-const-val (first (ir-insn-args def)))))
                            (read-double dst arr
                                         (if (or (eq aux :bounded-f64) (and (eq aux :unchecked) (eq at :vec-f64)))
                                             (ensure-i64 idx)
                                             (checked-index idx (word-constant len) len)))))
                         (:allocated-list-vector
                          (let ((len (ir-insn-aux def)))
                            (push-i :svref-raw dst (list arr (checked-index idx (word-constant len) len)) nil)))
                         (:vector
                          (if (and (ir-val-def arr) (eq (ir-insn-op (ir-val-def arr)) :call-sym)
                                   (eq (ir-insn-aux (ir-val-def arr)) 'col::%make-sv-init))
                              (let ((limit (ir-new-val fn :type :fixnum)))
                                (push-i :simple-vector-limit limit (list arr) nil)
                                (push-i :checked-vector-ref dst (list arr idx arr limit) 'cl:aref))
                              (vector-push-extend insn new)))
                         (:vec-f32
                          (let ((fv (ir-new-val fn :rep :f32 :type :single-float)))
                            (push-i :aref-f32-raw fv (list arr (vector-index arr idx aux)) nil)
                            (push-i :box-f32 dst (list fv) nil)))
                         (:vec-f64
                          (let* ((ii (vector-index arr idx aux))
                                 (fv (ir-new-val fn :rep :f64 :type :double-float)))
                            (push-i :aref-f64-raw fv (list arr ii) nil)
                            (push-i :box-f64 dst (list fv) nil)))
                         ((:vec-i64 :checked-i64-vector)
                          (let* ((ii (vector-index arr idx aux))
                                 (iv (ir-new-val fn :rep :i64 :type :s64)))
                            (push-i :aref-i64-raw iv (list (ir-copy-source arr) ii) nil)
                            (push-i (if (eq (ir-val-type dst) :fixnum) :box-fixnum :box-s64)
                                    dst (list iv) nil)))
                         ((:vec-u8 :checked-u8-vector)
                          (let* ((ii (vector-index arr idx aux))
                                 (iv (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :aref-u8-raw iv (list arr ii) nil)
                            (push-i :box-fixnum dst (list iv) nil)))
                         (:vec-i32
                          (let* ((ii (vector-index arr idx aux))
                                 (iv (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :aref-i32-raw iv (list arr ii) nil)
                            (push-i :box-fixnum dst (list iv) nil)))
                         (:vec-u31-header
                          (let ((data (ir-new-val fn :type :vec-u32))
                                (iv (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :matrix-storage data (list arr) nil)
                            (push-i :aref-u32-raw iv (list data (vector-index data idx aux)) nil)
                            (push-i :box-fixnum dst (list iv) nil)))
                         (:vec-u32
                          (let* ((ii (vector-index arr idx aux))
                                 (iv (ir-new-val fn :rep :i64 :type :fixnum)))
                            (push-i :aref-u32-raw iv (list arr ii) nil)
                            (push-i :box-fixnum dst (list iv) nil)))
                         (:simple-vector
                          (let ((ii (vector-index arr idx aux)))
                            (push-i :svref-raw dst (list arr ii) nil)))
                         (:simple-bstring
                          (let ((ii (vector-index arr idx aux)))
                            (push-i :aref-bchar-raw dst (list arr ii) nil)))
                         ((:vec-u64 :vec-i8 :simple-bit-vec :simple-string)
                          (call-array-helper 'cl:aref dst args))
                         (t (vector-push-extend insn new)))))

                    (:aset-generic
                     (let* ((arr (first args)) (idx (second args)) (val (third args))
                            (at (ir-val-type arr)))
                       (case (if (eq aux :bounded-u32) :vec-u32 at)
                         (:simple-vector
                          (push-i :svset-raw nil (list arr (vector-index arr idx aux) val) nil))
                         ((:vec-u8 :checked-u8-vector :vec-u32)
                          (let* ((bytep (member at '(:vec-u8 :checked-u8-vector)))
                                 (size (if bytep 256 (ash 1 32)))
                                 (ii (vector-index arr idx aux))
                                 (iv (if (eq aux :bounded-u32) (ensure-i64 val)
                                         (checked-index val (word-constant size) size))))
                            (push-i (if bytep :aset-u8-raw :aset-u32-raw) nil (list arr ii iv) nil)))
                         ((:vec-f32 :vec-f64 :vec-i64 :checked-i64-vector :vec-i32)
                          (let ((ii (vector-index arr idx aux)))
                            (cond
                              ((and (eq at :vec-f32) (eq (ir-val-type val) :single-float))
                               (push-i :aset-f32-raw nil (list arr ii (ensure-f32 val)) nil))
                              ((and (eq at :vec-f64) (eq (ir-val-type val) :double-float))
                               (push-i :aset-f64-raw nil (list arr ii (ensure-f64 val)) nil))
                              ((and (member at '(:vec-i64 :checked-i64-vector))
                                    (type-subtypep (ir-val-type val) :s64))
                               (push-i :aset-i64-raw nil (list (ir-copy-source arr) ii (ensure-word val)) nil))
                              ((and (eq at :vec-i32) (ir-val-lo val) (ir-val-hi val)
                                    (<= (- (ash 1 31)) (ir-val-lo val) (ir-val-hi val) #x7fffffff))
                               (push-i :aset-i32-raw nil (list arr ii (ensure-i64 val)) nil))
                              (t (call-array-helper 'cl-user::%checked-vector-set nil args)))))
                         ((:vec-u31-header :vec-i8 :vec-u64 :simple-bit-vec :simple-string :simple-bstring)
                          (call-array-helper 'cl-user::%checked-vector-set nil args))
                         (t (vector-push-extend insn new)))))

                    ;; Low-level raw-f64-ref/set also unbox cleanly!
                    (:aref-f64
                     (let* ((ii (ensure-i64 (second args)))
                            (fv (ir-new-val fn :rep :f64 :type :double-float)))
                       (push-i :aref-f64-raw fv (list (first args) ii) nil)
                       (push-i :box-f64 dst (list fv) nil)))
                    (:aset-f64
                     (let ((ii (ensure-i64 (second args)))
                           (fv (ensure-f64 (third args))))
                       (push-i :aset-f64-raw nil (list (first args) ii fv) nil)))

                    (t (vector-push-extend insn new)))))))
            (setf (ir-block-insns bb) new)))))))

;;; ============================================================================
;;; Pass 5: Unbox Loop Phis + Box/Unbox Cancellation!
;;; ============================================================================

(defun ir-integer-phi-fits-p (dst type)
  ;; Traverse nested joins until every external input has a known representation.
  (let ((todo (list dst)) (seen nil))
    (loop while todo for value = (pop todo)
          unless (or (type-subtypep (ir-val-type value) type) (member value seen)) do
            (let ((def (ir-val-def value)))
              (unless (and (eq type :s64) def (eq (ir-insn-op def) :box-s64))
                (unless (and def (eq (ir-insn-op def) :phi)) (return-from ir-integer-phi-fits-p nil))
                (push value seen)
                (dolist (edge (ir-insn-aux def)) (push (cdr edge) todo)))))
    t))

(defun matching-box-p (v box-op)
  (let ((def (ir-val-def v)))
    (and def (or (eq (ir-insn-op def) box-op)
                 (and (eq box-op :box-fixnum) (eq (ir-val-type v) :fixnum)
                      (member (ir-insn-op def) '(:box-s64 :box-u64)))))))

(defun ir-unbox-phis (fn)
  "Promote numeric phis with a raw incoming value, including nested loop joins."
  (let ((changed t))
    (loop while changed do
      (setf changed nil)
      (loop for bb across (ir-func-blocks fn) do
        (let ((phis nil))
          (loop for insn across (ir-block-insns bb) do
            (when (and (not (ir-insn-dead-p insn))
                       (eq (ir-insn-op insn) :phi))
              (push insn phis)))
          (dolist (insn (nreverse phis))
            (let* ((dst (ir-insn-dst insn))
                   (ty (ir-val-type dst)))
              (when (and (eq ty :integer) (eq (ir-val-rep dst) :tagged))
                (cond ((ir-integer-phi-fits-p dst :fixnum) (setf ty :fixnum))
                      ((and (some (lambda (pred) (>= (ir-block-rpo-num pred) (ir-block-rpo-num bb)))
                                  (ir-block-preds bb))
                            (ir-integer-phi-fits-p dst :s64))
                       (setf ty :s64)))
                (setf (ir-val-type dst) ty))
              (when (and (eq (ir-val-rep dst) :tagged)
                         (or (member ty '(:fixnum :double-float :single-float :u64 :s64))
                             (and (eq ty :integer)
                                  (every (lambda (p)
                                           (let ((v (cdr p)))
                                             (or (eq (ir-val-type v) :u64)
                                                 (and (word-literal fn v)
                                                      (<= 0 (word-literal fn v) #xffffffffffffffff)))))
                                         (ir-insn-aux insn)))))
                (let* ((ty (if (eq ty :integer) :u64 ty))
                       (target-rep (type-preferred-rep ty))
                       (unbox-op   (ecase ty ((:s64 :u64) :integer-low-word) (:fixnum :unbox-fixnum) (:double-float :unbox-f64) (:single-float :unbox-f32)))
                       (box-op     (ecase ty (:s64 :box-s64) (:u64 :box-u64) (:fixnum :box-fixnum) (:double-float :box-f64) (:single-float :box-f32)))
                       (beneficial nil))
                  ;; Beneficial if any incoming edge comes from a box-op
                  (dolist (pair (ir-insn-aux insn))
                    (when (matching-box-p (cdr pair) box-op)
                      (setf beneficial t)))
                  (when beneficial
                    (setf changed t)
                    ;; Create unboxed phi + boxed proxy right after phis in bb
                    (let* ((u-dst (ir-new-val fn :rep target-rep :type ty))
                           (new-pairs nil))
                      (when (eq ty :fixnum)
                        (setf (ir-val-lo u-dst) (ir-val-lo dst)
                              (ir-val-hi u-dst) (ir-val-hi dst)))
                      (dolist (pair (ir-insn-aux insn))
                        (let* ((pred (car pair))
                               (v (cdr pair)))
                          (cond
                            ((eq v dst)
                             (push (cons pred u-dst) new-pairs))
                            ((matching-box-p v box-op)
                             (push (cons pred (first (ir-insn-args (ir-val-def v)))) new-pairs))
                            ((and (ir-val-const-p v) (eq target-rep :i64) (integerp (ir-val-const-val v)))
                             (let* ((cv (ir-new-val fn :rep :i64 :type :fixnum))
                                    (ci (%make-ir-insn :const-i64 cv nil (ir-val-const-val v) pred)))
                               (setf (ir-val-def cv) ci (ir-val-const-p cv) t
                                     (ir-val-const-val cv) (ir-val-const-val v))
                               (ir-insert-before-term pred ci)
                               (push (cons pred cv) new-pairs)))
                            ((and (ir-val-const-p v) (eq target-rep :f64) (numberp (ir-val-const-val v)))
                             (let* ((dv (float (ir-val-const-val v) 1.0d0))
                                    (cv (ir-new-val fn :rep :f64 :type :double-float))
                                    (ci (%make-ir-insn :const-f64 cv nil dv pred)))
                               (setf (ir-val-def cv) ci (ir-val-const-p cv) t
                                     (ir-val-const-val cv) dv)
                               (ir-insert-before-term pred ci)
                               (push (cons pred cv) new-pairs)))
                            (t
                             (let* ((uv (ir-new-val fn :rep target-rep :type ty))
                                    (ui (%make-ir-insn unbox-op uv (list v) nil pred)))
                               (setf (ir-val-def uv) ui)
                               (ir-insert-before-term pred ui)
                               (push (cons pred uv) new-pairs))))))
                      ;; Mutate phi in place to produce u-dst, and insert a box-op producing dst right after all phis!
                      (setf (ir-insn-dst insn) u-dst
                            (ir-val-def u-dst) insn
                            (ir-insn-aux insn) (nreverse new-pairs))
                      (let ((box-insn (%make-ir-insn box-op dst (list u-dst) nil bb))
                            (vec (ir-block-insns bb))
                            (pos 0))
                        ;; Find index right after all :phi instructions in bb
                        (loop while (and (< pos (length vec))
                                         (eq (ir-insn-op (aref vec pos)) :phi))
                              do (incf pos))
                        (setf (ir-val-def dst) box-insn)
                        ;; Insert box-insn at pos
                        (vector-push-extend nil vec)
                        (loop for i from (1- (length vec)) downto (1+ pos) do
                          (setf (aref vec i) (aref vec (1- i))))
                        (setf (aref vec pos) box-insn))))))))))
      (when changed
        (ir-cancel-box-unbox fn))))
  ;; Always run a final box/unbox cancellation pass
  (ir-cancel-box-unbox fn))

(defun ir-cancel-box-unbox (fn)
  "Eliminate redundant (unbox (box x)) -> x and (unbox (const ...)) -> const-raw."
  (let ((changed t))
    (loop while changed do
      (setf changed nil)
      (let ((repl (make-array (ir-func-next-val-id fn) :initial-element nil))
            (has-repl nil))
        (loop for bb across (ir-func-blocks fn) do
          (loop for insn across (ir-block-insns bb) do
            (unless (ir-insn-dead-p insn)
              (let ((op (ir-insn-op insn))
                    (dst (ir-insn-dst insn))
                    (args (ir-insn-args insn)))
                (case op
                  (:copy
                   (let ((source (first args)))
                     (when (and (ir-val-def source)
                                (member (ir-insn-op (ir-val-def source))
                                        '(:box-fixnum :box-s64 :box-u64 :box-f64 :box-f32))
                                (eq (ir-val-rep dst) (ir-val-rep source))
                                (type-subtypep (ir-val-type source) (ir-val-type dst)))
                       (setf (svref repl (ir-val-id dst)) source
                             (ir-insn-dead-p insn) t has-repl t changed t))))
                  (:complex-part
                   (let ((def (ir-val-def (first args))))
                     (when (and def (eq (ir-insn-op def) :alloc-complex))
                       (setf (svref repl (ir-val-id dst)) (nth (ir-insn-aux insn) (ir-insn-args def))
                             (ir-insn-dead-p insn) t has-repl t changed t))))
                  (:fixnump
                   ;; Flow-local declarations may also annotate the shared SSA
                   ;; input. A fixnum box or literal guarantees the tag at its definition.
                   (let* ((val (first args)) (def (ir-val-def val)))
                     (when (and def (or (eq (ir-insn-op def) :box-fixnum)
                                        (and (eq (ir-insn-op def) :const-tagged)
                                             (integerp (ir-val-const-val val)))))
                       (setf (ir-insn-op insn) :const-t (ir-insn-args insn) nil
                             (ir-val-const-p dst) t (ir-val-const-val dst) t))))
                  (:unbox-char
                   (let ((def (ir-val-def (first args))))
                     (when (and def (eq (ir-insn-op def) :box-char))
                       (setf (svref repl (ir-val-id dst)) (first (ir-insn-args def))
                             (ir-insn-dead-p insn) t has-repl t changed t))))
                  ((:integer-low-word :unbox-f32)
                   (let ((def (ir-val-def (ir-copy-source (first args)))))
                     (when (and def (if (eq op :integer-low-word)
                                        (member (ir-insn-op def) '(:box-s64 :box-u64 :box-fixnum))
                                        (eq (ir-insn-op def) :box-f32)))
                       (setf (svref repl (ir-val-id dst)) (first (ir-insn-args def))
                             (ir-insn-dead-p insn) t has-repl t changed t))))
                  (:unbox-fixnum
                   (let* ((src (first args)) (def (ir-val-def (ir-copy-source src))))
                     (cond
                       ((and def (or (eq (ir-insn-op def) :box-fixnum)
                                     (and (eq (ir-val-type src) :fixnum)
                                          (member (ir-insn-op def) '(:box-s64 :box-u64)))))
                        (setf (svref repl (ir-val-id dst)) (first (ir-insn-args def))
                              (ir-insn-dead-p insn) t has-repl t changed t))
                       ((and (ir-val-const-p src) (integerp (ir-val-const-val src)))
                        (setf (ir-insn-op insn) :const-i64
                              (ir-insn-args insn) nil
                              (ir-insn-aux insn) (ir-val-const-val src)
                              (ir-val-const-p dst) t
                              (ir-val-const-val dst) (ir-val-const-val src)
                              changed t)))))
                  (:unbox-f64
                   (let* ((src (first args)) (def (ir-val-def src)))
                     (cond
                       ((and def (not (ir-insn-dead-p def)) (eq (ir-insn-op def) :box-f64))
                        (setf (svref repl (ir-val-id dst)) (first (ir-insn-args def))
                              (ir-insn-dead-p insn) t has-repl t changed t))
                       ((and (ir-val-const-p src) (numberp (ir-val-const-val src)))
                        (let ((dv (float (ir-val-const-val src) 1.0d0)))
                          (setf (ir-insn-op insn) :const-f64
                                (ir-insn-args insn) nil
                                (ir-insn-aux insn) dv
                                (ir-val-const-p dst) t
                                (ir-val-const-val dst) dv
                                changed t))))))
                  (:box-fixnum
                   (let* ((src (first args)) (def (ir-val-def src)))
                     (when (and def (not (ir-insn-dead-p def)) (eq (ir-insn-op def) :unbox-fixnum))
                       (setf (svref repl (ir-val-id dst)) (first (ir-insn-args def))
                             (ir-insn-dead-p insn) t has-repl t changed t))))
                  (:box-f64
                   (let* ((src (first args)) (def (ir-val-def src)))
                     (when (and def (not (ir-insn-dead-p def)) (eq (ir-insn-op def) :unbox-f64))
                       (setf (svref repl (ir-val-id dst)) (first (ir-insn-args def))
                             (ir-insn-dead-p insn) t has-repl t changed t))))
                  (:svref
                   (let* ((idx (second args)) (def (and idx (ir-val-def idx))))
                     (when (and def (not (ir-insn-dead-p def)) (eq (ir-insn-op def) :box-fixnum))
                       (setf (ir-insn-op insn) :svref-raw
                             (ir-insn-args insn) (list (first args) (first (ir-insn-args def)))
                             changed t))))
                  (:svset
                   (let* ((idx (second args)) (def (and idx (ir-val-def idx))))
                     (when (and def (not (ir-insn-dead-p def)) (eq (ir-insn-op def) :box-fixnum))
                       (setf (ir-insn-op insn) :svset-raw
                             (ir-insn-args insn) (list (first args) (first (ir-insn-args def)) (third args))
                             changed t)))))))))
        (when has-repl
          (ir-apply-replacements fn repl)))))
  (loop for bb across (ir-func-blocks fn) do (ir-compact-block bb)))

;;; ============================================================================
;;; Pass 6: Constant Folding, Strength Reduction, FMA & Compare-Branch Fusion
;;; ============================================================================

(defun power-of-two-shift (n)
  (when (and (integerp n) (> n 0) (= (logand n (1- n)) 0))
    (1- (integer-length n))))

(defun shifted-add-multiply-shift (value)
  (when (and (ir-val-const-p value)
             (typep (ir-val-const-val value) '(integer 3 #x7fffffffffffffff)))
    (power-of-two-shift (1- (ir-val-const-val value)))))

(defun ir-block-last (bb)
  (let ((insns (ir-block-insns bb)))
    (when (plusp (length insns)) (aref insns (1- (length insns))))))

(defun branch-on-value (term value yes no &optional pred)
  (let* ((def (ir-val-def value))
         (parent (and pred (null (cdr (ir-block-preds pred))) (car (ir-block-preds pred))))
         (test (and parent (ir-block-last parent)))
         (target
           (cond ((and def (eq (ir-insn-op def) :const-t)) yes)
                 ((and def (eq (ir-insn-op def) :const-nil)) no)
                 ;; OR can forward the value just tested on its true edge.
                 ((and test (eq (ir-insn-op test) :cond-br)
                       (eq value (first (ir-insn-args test)))
                       (= (length (ir-block-succs parent)) 2)
                       (not (find :unwind-push (ir-block-insns parent) :key #'ir-insn-op)))
                  (cond ((eq pred (car (ir-insn-aux test))) yes)
                        ((eq pred (cdr (ir-insn-aux test))) no))))))
    (if target
        (setf (ir-insn-op term) :br (ir-insn-args term) nil (ir-insn-aux term) target)
        (setf (ir-insn-op term) :cond-br
              (ir-insn-args term) (list value)
              (ir-insn-aux term) (cons yes no)))))

(defun thread-boolean-branches (fn use-counts)
  (let ((changed nil))
    ;; A join containing only a single-use phi and its branch can dispatch on
    ;; each incoming value in its predecessor, after any side effects there.
    (loop for index downfrom (1- (length (ir-func-blocks fn))) to 0
          for bb = (aref (ir-func-blocks fn) index)
          for insns = (ir-block-insns bb)
          for term = (ir-block-last bb)
          when (and term (eq (ir-insn-op term) :cond-br)) do
      (let* ((value (first (ir-insn-args term))) (def (ir-val-def value))
             (yes (car (ir-insn-aux term))) (no (cdr (ir-insn-aux term)))
             (pos (- (length insns) 2)))
        (loop while (and (>= pos 0) (eq def (aref insns pos)) (eq (ir-insn-op def) :nullp)
                         (= (aref use-counts (ir-val-id value)) 1)) do
          (setf value (first (ir-insn-args def)) def (ir-val-def value))
          (rotatef yes no)
          (decf pos))
        (cond ((and def (member (ir-insn-op def) '(:const-t :const-nil)))
               (branch-on-value term value yes no)
               (setf changed t))
              ((and (= pos 0) (eq def (aref insns 0))
                    (eq (ir-insn-op def) :phi) (= (aref use-counts (ir-val-id value)) 1)
                    (not (eq (ir-insn-op (aref (ir-block-insns yes) 0)) :phi))
                    (not (eq (ir-insn-op (aref (ir-block-insns no) 0)) :phi)))
               (dolist (pair (ir-insn-aux def))
                 (let ((pred (car pair)))
                   (when (and (block-ends-with-br-to-p pred bb)
                              (not (find :unwind-push (ir-block-insns pred) :key #'ir-insn-op)))
                     (branch-on-value (ir-block-last pred) (cdr pair) yes no pred)
                     (setf changed t))))))))
    (when changed
      (ir-compute-dominators fn)
      (loop for bb across (ir-func-blocks fn) do
        (loop for phi across (ir-block-insns bb) while (eq (ir-insn-op phi) :phi) do
          (setf (ir-insn-aux phi)
                (delete-if-not (lambda (p) (member (car p) (ir-block-preds bb))) (ir-insn-aux phi))))))))

(defun ir-use-counts (fn)
  (let ((counts (make-array (ir-func-next-val-id fn) :element-type '(signed-byte 64) :initial-element 0)))
    (declare (type (simple-array (signed-byte 64) (*)) counts))
    ;; Precompute exact use counts in one O(N) pass!
    (loop for bb across (ir-func-blocks fn) do
      (loop for insn across (ir-block-insns bb) do
        (unless (ir-insn-dead-p insn)
          (if (eq (ir-insn-op insn) :phi)
              (dolist (pair (ir-insn-aux insn))
                (let ((id (ir-val-id (cdr pair))))
                  (incf (aref counts id))))
              (dolist (a (ir-insn-args insn))
                (let ((id (ir-val-id a)))
                  (incf (aref counts id))))))))
    counts))

(defun ir-select-word-adds (fn)
  (declare (optimize (speed 3) (safety 0)))
  (let ((counts nil))
    (loop for bb across (ir-func-blocks fn) do
      (loop for add across (ir-block-insns bb) when (eq (ir-insn-op add) :iadd) do
        (destructuring-bind (a b) (ir-insn-args add)
          (dolist (v (ir-insn-args add))
            (let* ((def (ir-val-def v)) (op (and def (ir-insn-op def))))
              (when (and (member op '(:imul :ishl-imm :ishr-imm :iushr-imm))
                         ;; An immediate ADD already folds the other operand.
                         (not (let ((other (if (eq v a) b a)))
                                (and (ir-val-const-p other)
                                     (typep (ir-val-const-val other) '(unsigned-byte 12)))))
                         (eq (ir-insn-block def) bb)
                         (or (eq op :imul) (typep (ir-insn-aux def) '(unsigned-byte 6))))
                (unless counts (setf counts (ir-use-counts fn)))
                (when (= (aref counts (ir-val-id v)) 1)
                  (let ((other (if (eq v a) b a)))
                    (if (eq op :imul)
                        (setf (ir-insn-op add) :imadd
                              (ir-insn-args add) (append (ir-insn-args def) (list other)))
                        (setf (ir-insn-op add) :iadd-shifted
                              (ir-insn-args add) (cons other (ir-insn-args def))
                              (ir-insn-aux add) (list (ecase op (:ishl-imm 0) (:iushr-imm 1) (:ishr-imm 2))
                                                      (ir-insn-aux def)))))
                  (return))))))))))

(defun ir-const-fold-and-peephole (fn)
  (let* ((nvals (ir-func-next-val-id fn))
         (use-counts (ir-use-counts fn))
         (repl (make-array nvals :initial-element nil))
         (has-repl nil))
    (declare (type (simple-array (signed-byte 64) (*)) use-counts))
    (thread-boolean-branches fn use-counts)
    (loop for bb across (ir-func-blocks fn) do
      (loop for insn across (ir-block-insns bb) do
        (unless (ir-insn-dead-p insn)
          (let ((op (ir-insn-op insn))
                (dst (ir-insn-dst insn))
                (args (ir-insn-args insn)))
            (case op
              (:length-generic
               (let* ((arg (first args)) (def (ir-val-def arg)))
                 ;; A rest list observed only by LENGTH cannot have been mutated.
                 (when (and def (eq (ir-insn-op def) :rest-list)
                            (= (aref use-counts (ir-val-id arg)) 1))
                   (setf (ir-insn-op insn) :rest-length
                         (ir-insn-aux insn) (ir-insn-aux def)
                         (ir-insn-args insn) nil))))
              ((:add-generic :sub-generic)
               ;; Combine successive constant offsets only in exact integer arithmetic.
               (let* ((inner (ir-val-def (first args)))
                      (offset (word-literal fn (second args))))
                 (when (and offset inner (not (ir-insn-dead-p inner))
                            (member (ir-insn-op inner) '(:add-generic :sub-generic))
                            (= (aref use-counts (ir-val-id (first args))) 1))
                   (let* ((terms (ir-insn-args inner))
                          (swap (and (eq (ir-insn-op inner) :add-generic)
                                     (null (word-literal fn (second terms)))))
                          (base (if swap (second terms) (first terms)))
                          (prior (word-literal fn (if swap (first terms) (second terms))))
                          (sum (and prior (+ (if (eq (ir-insn-op inner) :sub-generic) (- prior) prior)
                                             (if (eq op :sub-generic) (- offset) offset)))))
                     (when (and sum (type-subtypep (ir-val-type base) :integer)
                                (<= +col-fixnum-min+ sum +col-fixnum-max+))
                       (if (zerop sum)
                           (setf (svref repl (ir-val-id dst)) base
                                 (ir-insn-dead-p inner) t (ir-insn-dead-p insn) t has-repl t)
                           (let ((literal (ir-insn-dst inner)))
                             (setf (ir-insn-op inner) :const-tagged (ir-insn-args inner) nil
                                   (ir-insn-aux inner) (box-fixnum sum)
                                   (ir-val-type literal) :fixnum (ir-val-const-p literal) t
                                   (ir-val-const-val literal) sum (ir-val-lo literal) sum (ir-val-hi literal) sum
                                   (ir-insn-op insn) :add-generic
                                   (ir-insn-args insn) (list base literal)))))))))
              ;; Constant fold unboxed i64 ops & strength reduction
              ((:iadd :isub :imul :iand :ior :ixor)
               (let ((a (first args)) (b (second args)))
                 (cond
                   ((and (ir-val-const-p a) (ir-val-const-p b)
                         (integerp (ir-val-const-val a)) (integerp (ir-val-const-val b)))
                    (let* ((va (ir-val-const-val a)) (vb (ir-val-const-val b))
                           (res (ecase op
                                  (:iadd (+ va vb)) (:isub (- va vb)) (:imul (* va vb))
                                  (:iand (logand va vb)) (:ior (logior va vb)) (:ixor (logxor va vb)))))
                      (setf (ir-insn-op insn) :const-i64
                            (ir-insn-args insn) nil
                            (ir-insn-aux insn) res
                            (ir-val-const-p dst) t
                            (ir-val-const-val dst) res)))
                   ((and (eq op :iadd) (ir-val-const-p b) (eql (ir-val-const-val b) 0))
                    (setf (svref repl (ir-val-id dst)) a (ir-insn-dead-p insn) t has-repl t))
                   ((and (eq op :isub) (ir-val-const-p b) (eql (ir-val-const-val b) 0))
                    (setf (svref repl (ir-val-id dst)) a (ir-insn-dead-p insn) t has-repl t))
                   ((and (eq op :imul) (ir-val-const-p b) (eql (ir-val-const-val b) 1))
                    (setf (svref repl (ir-val-id dst)) a (ir-insn-dead-p insn) t has-repl t))
                   ((and (eq op :imul) (ir-val-const-p b) (power-of-two-shift (ir-val-const-val b)))
                    (let ((sh (power-of-two-shift (ir-val-const-val b))))
                      (setf (ir-insn-op insn) :ishl-imm
                            (ir-insn-args insn) (list a)
                            (ir-insn-aux insn) sh))))))

              ;; Constant fold unboxed f64 ops + single-use FMA fusion!
              ((:fadd :fsub :fmul :fdiv)
               (let ((a (first args)) (b (second args)))
                 (cond
                   ((and (ir-val-const-p a) (ir-val-const-p b)
                         (floatp (ir-val-const-val a)) (floatp (ir-val-const-val b))
                         (not (and (eq op :fdiv) (= (ir-val-const-val b) 0.0d0))))
                    (let* ((va (ir-val-const-val a)) (vb (ir-val-const-val b))
                           (res (ecase op (:fadd (+ va vb)) (:fsub (- va vb))
                                          (:fmul (* va vb)) (:fdiv (/ va vb)))))
                      (setf (ir-insn-op insn) :const-f64
                            (ir-insn-args insn) nil
                            (ir-insn-aux insn) res
                            (ir-val-const-p dst) t
                            (ir-val-const-val dst) res)))
                   ;; Exact IEEE-754 strength reduction: 2.0d0 * x -> x + x (avoids const-pool load & 2-cycle fadd)
                   ((and (eq op :fmul) (ir-val-const-p a) (eql (ir-val-const-val a) 2.0d0))
                    (setf (ir-insn-op insn) :fadd
                          (ir-insn-args insn) (list b b)))
                   ((and (eq op :fmul) (ir-val-const-p b) (eql (ir-val-const-val b) 2.0d0))
                    (setf (ir-insn-op insn) :fadd
                          (ir-insn-args insn) (list a a)))
                   ;; FMA fusion ONLY when the fmul result has a single use (avoids redundant mul + longer latency)!
                   ((and (eq op :fadd) (ir-val-def a) (eq (ir-insn-op (ir-val-def a)) :fmul)
                         (= (aref use-counts (ir-val-id a)) 1))
                    (let ((ma (ir-insn-args (ir-val-def a))))
                      (setf (ir-insn-op insn) :fmadd
                            (ir-insn-args insn) (list (first ma) (second ma) b))))
                   ((and (eq op :fadd) (ir-val-def b) (eq (ir-insn-op (ir-val-def b)) :fmul)
                         (= (aref use-counts (ir-val-id b)) 1))
                    (let ((mb (ir-insn-args (ir-val-def b))))
                      (setf (ir-insn-op insn) :fmadd
                            (ir-insn-args insn) (list (first mb) (second mb) a))))
                   ;; FMSUB fusion: fsub(z, fmul(x, y)) -> fmsub(x, y, z) (z - x*y)
                   ((and (eq op :fsub) (ir-val-def b) (eq (ir-insn-op (ir-val-def b)) :fmul)
                         (= (aref use-counts (ir-val-id b)) 1))
                    (let ((mb (ir-insn-args (ir-val-def b))))
                      (setf (ir-insn-op insn) :fmsub
                            (ir-insn-args insn) (list (first mb) (second mb) a)))))))

              ;; Compare + Branch Fusion! (Huge win: zero T/NIL materialization in branches!)
              (:cond-br
               (let ((cond-v (first args))
                     (then-bb (car (ir-insn-aux insn)))
                     (else-bb (cdr (ir-insn-aux insn)))
                     (flipped nil)
                     (can-kill t)
                     (nullp-chain nil))
                 (loop
                   (let ((d (ir-val-def cond-v)))
                     (if (and d (not (ir-insn-dead-p d)) (eq (ir-insn-op d) :nullp))
                         (progn
                           (unless (= (aref use-counts (ir-val-id cond-v)) 1)
                             (setf can-kill nil))
                           (push d nullp-chain)
                           (setf cond-v (first (ir-insn-args d))
                                 flipped t)
                           (rotatef then-bb else-bb))
                         (return))))
                 (when flipped
                   (setf (ir-insn-args insn) (list cond-v)
                         (ir-insn-aux insn) (cons then-bb else-bb)))
                 (let ((def (ir-val-def cond-v)))
                   (when (and def (not (ir-insn-dead-p def)))
                     (case (ir-insn-op def)
                       ((:icmp-bool :icmp)
                        (let* ((operands (ir-insn-args def))
                               (a (first operands)) (b (second operands))
                               (bits (cond ((and (ir-val-const-p b) (eql (ir-val-const-val b) 0)) a)
                                           ((and (ir-val-const-p a) (eql (ir-val-const-val a) 0)) b)))
                               (mask (and bits (ir-val-def bits)))
                               (test (ir-insn-aux def))
                               (masked (and mask (eq (ir-insn-op mask) :iand)
                                            (= (aref use-counts (ir-val-id bits)) 1)
                                            (member test '(:= :/=)))))
                          (when masked
                            (setf operands (ir-insn-args mask))
                            (when (ir-val-const-p (first operands))
                              (setf operands (reverse operands))))
                          (setf (ir-insn-op insn) (if masked :br-mask :br-cmp)
                                (ir-insn-args insn) operands
                                (ir-insn-aux insn) (list test then-bb else-bb))))
                       (:fcmp-bool
                        (setf (ir-insn-op insn) :br-fcmp
                              (ir-insn-args insn) (ir-insn-args def)
                              (ir-insn-aux insn) (list (ir-insn-aux def) then-bb else-bb)))
                       (:eq
                        (setf (ir-insn-op insn) :br-cmp
                              (ir-insn-args insn) (ir-insn-args def)
                              (ir-insn-aux insn) (list := then-bb else-bb)))
                       (:fixnump
                        (setf (ir-insn-op insn) :br-tag
                              (ir-insn-args insn) (ir-insn-args def)
                              (ir-insn-aux insn) (list :fixnum then-bb else-bb)))
                       (:consp
                        (setf (ir-insn-op insn) :br-tag
                              (ir-insn-args insn) (ir-insn-args def)
                              (ir-insn-aux insn) (list :cons then-bb else-bb)))
                       (:listp
                        (setf (ir-insn-op insn) :br-tag
                              (ir-insn-args insn) (ir-insn-args def)
                              (ir-insn-aux insn) (list :list then-bb else-bb)))
                       (:symbolp
                        (setf (ir-insn-op insn) :br-tag
                              (ir-insn-args insn) (ir-insn-args def)
                              (ir-insn-aux insn) (list :symbol then-bb else-bb)))
                       ((:funcp :instancep :otherp)
                        (setf (ir-insn-op insn) :br-tag
                              (ir-insn-args insn) (ir-insn-args def)
                              (ir-insn-aux insn) (list (ecase (ir-insn-op def)
                                                         (:funcp :func)
                                                         (:instancep :instance)
                                                         (:otherp :other))
                                                       then-bb else-bb)))
                       ((:subtag-eq :other-widetag-p)
                        (setf (ir-insn-op insn) :br-tag (ir-insn-args insn) (ir-insn-args def)
                              (ir-insn-aux insn) (list (if (eq (ir-insn-op def) :subtag-eq) :subtag :widetag)
                                                       then-bb else-bb (ir-insn-aux def))))
                       (:cmp-generic
                        (when (and can-kill (= (aref use-counts (ir-val-id cond-v)) 1)
                                   (eq (ir-insn-block def) bb)
                                   (let ((pos (- (length (ir-block-insns bb)) (length nullp-chain) 2)))
                                     (and (>= pos 0) (eq (aref (ir-block-insns bb) pos) def))))
                          (setf (ir-insn-op insn) :br-cmp-generic
                                (ir-insn-args insn) (ir-insn-args def)
                                (ir-insn-aux insn) (list (ir-insn-aux def) then-bb else-bb)
                                (ir-insn-dead-p def) t)
                          (dolist (np nullp-chain)
                            (setf (ir-insn-dead-p np) t))))))))))))))
    (when has-repl
      (ir-apply-replacements fn repl)))
  (loop for bb across (ir-func-blocks fn) do (ir-compact-block bb)))

;;; ============================================================================
;;; Pass 6b: Dominator-Based Loop-Invariant Code Motion (LICM)
;;; ============================================================================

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
          ((member op '(:cond-br :br-cmp :br-cmp-generic :br-fcmp :br-tag :br-mask))
           (cond
             ((and (consp aux) (ir-block-p (car aux)))
              (when (eq (car aux) old-tgt) (setf (car aux) new-tgt))
              (when (eq (cdr aux) old-tgt) (setf (cdr aux) new-tgt)))
             ((and (consp aux) (listp aux) (>= (length aux) 3))
              (when (eq (second aux) old-tgt) (setf (second aux) new-tgt))
              (when (eq (third aux) old-tgt) (setf (third aux) new-tgt))))))))))

(defun ir-licm-hoistable-p (insn bb hdr)
  (let ((op (ir-insn-op insn))
        (aux (ir-insn-aux insn)))
    (cond
      ((member op '(:simple-vector-limit :const-f64 :const-f32 :unbox-fixnum :i64->f64
                    :fneg :fabs :ineg :inot
                    :iadd :isub :imul :iand :ior :ixor :ishl-imm :ishr-imm
                    :fadd :fsub :fmul :matrix-rows :matrix-columns :structure-match))
       t)
      ((eq op :const-i64)
       (not (and (integerp aux) (<= 0 aux 4095))))
      ((eq op :matrix-storage)
       (let ((type (ir-val-type (first (ir-insn-args insn)))))
         (or (consp type) (eq type :vec-u31-header) (eq bb hdr))))
      ((and (eq bb hdr) (member op '(:complex-part :unbox-f64 :vlen :hdr-data)))
       t)
      (t nil))))

(defun ir-licm (fn)
  "Hoist loop-invariant pure, non-trapping instructions out of natural loops into preheaders."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((blocks (ir-func-blocks fn))
         (entry (ir-func-entry-block fn)))
    (when (< (length blocks) 2) (return-from ir-licm))
    (let ((has-loop nil))
      (loop for bb across blocks do
        (when (> (the fixnum (ir-block-loop-depth bb)) 0)
          (setf has-loop t)
          (return)))
      (unless has-loop (return-from ir-licm)))
    (let ((loops (make-hash-table :test 'eq)))
      (labels ((dom-p (a b)
                 (let ((cur b))
                   (loop
                     (when (eq cur a) (return t))
                     (when (or (null cur) (eq cur (ir-block-idom cur))) (return nil))
                     (setf cur (ir-block-idom cur))))))
        ;; Discover natural loops
        (loop for tail across blocks do
          (dolist (hdr (ir-block-succs tail))
            (when (dom-p hdr tail)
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
                            (push p wl))))))))))))
      (when (= (hash-table-count loops) 0) (return-from ir-licm))
      ;; Process innermost loops first so invariants hoist across nested loops
      (let ((loop-list nil)
            (modified nil))
        (maphash (lambda (hdr body)
                   (unless (eq hdr entry)
                     (push (cons hdr body) loop-list)))
                 loops)
        (setf loop-list (sort loop-list #'< :key (lambda (lp) (hash-table-count (cdr lp)))))
        (dolist (lp loop-list)
          (let* ((hdr (car lp))
                 (body (cdr lp))
                 (out-preds (remove-if (lambda (p) (gethash p body))
                                       (ir-block-preds hdr))))
            (when (and out-preds
                       (not (some (lambda (p)
                                    (let ((found nil))
                                      (loop for in across (ir-block-insns p) do
                                        (when (and (eq (ir-insn-op in) :unwind-push)
                                                   (consp (ir-insn-aux in))
                                                   (eq (second (ir-insn-aux in)) hdr))
                                          (setf found t)))
                                      found))
                                  out-preds)))
              ;; Collect loop blocks in RPO order
              (let ((body-blocks nil))
                (maphash (lambda (b _) (declare (ignore _)) (push b body-blocks)) body)
                (setf body-blocks (sort body-blocks #'< :key #'ir-block-rpo-num))
                (let ((pre nil)
                      (changed t))
                  (labels ((ensure-preheader ()
                             (or pre
                                 (let ((p0 (and (= (length out-preds) 1) (car out-preds))))
                                   (if (and p0
                                            (let* ((ins (ir-block-insns p0))
                                                   (n (length ins)))
                                              (and (> n 0)
                                                   (eq (ir-insn-op (aref ins (1- n))) :br)
                                                   (eq (ir-insn-aux (aref ins (1- n))) hdr))))
                                       (setf pre p0)
                                       (let ((new-pre (ir-new-block fn :licm-pre)))
                                         (dolist (p out-preds)
                                           (ir-rewrite-block-target p hdr new-pre))
                                         (loop for insn across (ir-block-insns hdr)
                                               while (eq (ir-insn-op insn) :phi) do
                                                 (let ((opairs nil) (ipairs nil))
                                                   (dolist (pair (ir-insn-aux insn))
                                                     (if (gethash (car pair) body)
                                                         (push pair ipairs)
                                                         (push pair opairs)))
                                                   (cond
                                                     ((= (length opairs) 1)
                                                      (setf (ir-insn-aux insn)
                                                            (cons (cons new-pre (cdar opairs))
                                                                  (nreverse ipairs))))
                                                     ((> (length opairs) 1)
                                                      (let* ((dst (ir-insn-dst insn))
                                                             (mv (ir-new-val fn :rep (ir-val-rep dst)
                                                                             :type (ir-val-type dst)))
                                                             (mphi (%make-ir-insn :phi mv nil
                                                                                  (nreverse opairs) new-pre)))
                                                        (setf (ir-val-def mv) mphi)
                                                        (ir-insert-at-front new-pre mphi)
                                                        (setf (ir-insn-aux insn)
                                                              (cons (cons new-pre mv)
                                                                    (nreverse ipairs))))))))
                                         (ir-emit fn new-pre :br :aux hdr :has-dst nil)
                                         (setf modified t
                                               pre new-pre)))))))
                    (loop while changed do
                      (setf changed nil)
                      (dolist (bb body-blocks)
                        (loop for insn across (ir-block-insns bb) do
                          ;; Test invariant receivers before the loop, signal only on an executed access.
                          (when (and (eq (ir-insn-op insn) :check-structure)
                                     (not (ir-insn-dead-p insn)))
                            (let* ((args (ir-insn-args insn)) (object (first args))
                                   (layout (ir-val-def (second args))) (def (ir-val-def object)))
                              (when (and layout (eq (ir-insn-op layout) :const-pool)
                                         (or (null def) (not (gethash (ir-insn-block def) body))))
                                (let* ((target (ensure-preheader)) (value (ir-new-val fn :type :symbol))
                                       (test (%make-ir-insn :structure-match value (list object)
                                                            (append (ir-insn-aux insn) (list (ir-insn-aux layout)))
                                                            target)))
                                  (setf (ir-val-def value) test (ir-insn-op insn) :require-structure-match
                                        (ir-insn-args insn) (list value object) modified t)
                                  (ir-insert-before-term target test)))))
                          (when (and (not (ir-insn-dead-p insn))
                                     (ir-insn-dst insn)
                                     (ir-licm-hoistable-p insn bb hdr)
                                     (every (lambda (a)
                                              (let ((d (ir-val-def a)))
                                                (or (null d)
                                                    (not (gethash (ir-insn-block d) body)))))
                                            (ir-insn-args insn)))
                            (let* ((target-pre (ensure-preheader))
                                   (dst (ir-insn-dst insn))
                                   (hoisted (%make-ir-insn (ir-insn-op insn) dst
                                                           (ir-insn-args insn)
                                                           (ir-insn-aux insn)
                                                           target-pre)))
                              (setf (ir-val-def dst) hoisted
                                    (ir-insn-dead-p insn) t
                                    changed t
                                    modified t)
                              (ir-insert-before-term target-pre hoisted))))))
                    (when pre
                      (dolist (bb body-blocks) (ir-compact-block bb)))))))))
        (when modified
          (ir-compute-dominators fn))))))

;;; ============================================================================
;;; Pass 7a: Dominator-Tree GVN (CSE for unbox, conversion, length, pure ops)
;;; ============================================================================

(defun ir-gvn (fn)
  "Eliminate redundant pure instructions (especially :unbox-fixnum, :unbox-f64,
   :i64->f64, :vlen, non-zero :const-f64, arithmetic) dominated by an identical computation."
  (declare (optimize (speed 3) (safety 0)))
  (let ((table nil)       ; lazy eql ht: packed fixnum key -> ir-val
        (f64-table nil)   ; lazy eql ht: non-zero double-float -> ir-val
        (repl (make-array (ir-func-next-val-id fn) :initial-element nil))
        (has-repl nil))
    (declare (type simple-vector repl))
    (labels ((canon-id (v)
               (let ((cur v))
                 (loop
                   (let* ((id (ir-val-id cur))
                          (nxt (svref repl id)))
                     (declare (type fixnum id))
                     (if (and nxt (not (eq nxt cur)))
                         (setf cur nxt)
                         (return id))))))
             (pack1 (code a)
               (declare (type fixnum code a))
               (when (typep a '(unsigned-byte 48)) (logior (ash code 48) a)))
             (pack2 (code a b)
               (declare (type fixnum code a b))
               (when (and (typep a '(unsigned-byte 24)) (typep b '(unsigned-byte 24)))
                 (logior (ash code 48) (ash a 24) b)))
             (gvn-key (insn)
               (let ((op (ir-insn-op insn))
                     (args (ir-insn-args insn)))
                 (case op
                   (:simple-vector-limit (pack1 25 (canon-id (car args))))
                   (:check-list (pack1 24 (canon-id (car args))))
                   (:integer-low-word (pack1 26 (canon-id (car args))))
                   (:unbox-fixnum (pack1 1 (canon-id (car args))))
                   (:unbox-f64    (pack1 2 (canon-id (car args))))
                   (:i64->f64     (pack1 3 (canon-id (car args))))
                   (:f64->i64     (pack1 (ecase (ir-insn-aux insn) ((nil) 4) (:floor 27) (:round 28))
                                         (canon-id (car args))))
                   (:vlen         (pack1 5 (canon-id (car args))))
                   (:ineg         (pack1 6 (canon-id (car args))))
                   (:inot         (pack1 7 (canon-id (car args))))
                   (:fneg         (pack1 8 (canon-id (car args))))
                   (:fabs         (pack1 9 (canon-id (car args))))
                   (:fsqrt        (pack1 10 (canon-id (car args))))
                   (:ishl-imm     (pack2 11 (canon-id (car args)) (ir-insn-aux insn)))
                   (:ishr-imm     (pack2 12 (canon-id (car args)) (ir-insn-aux insn)))
                   (:iadd (let ((a (canon-id (car args))) (b (canon-id (cadr args))))
                            (declare (type fixnum a b))
                            (if (<= a b) (pack2 13 a b) (pack2 13 b a))))
                   (:imul (let ((a (canon-id (car args))) (b (canon-id (cadr args))))
                            (declare (type fixnum a b))
                            (if (<= a b) (pack2 14 a b) (pack2 14 b a))))
                   (:iand (let ((a (canon-id (car args))) (b (canon-id (cadr args))))
                            (declare (type fixnum a b))
                            (if (<= a b) (pack2 15 a b) (pack2 15 b a))))
                   (:ior  (let ((a (canon-id (car args))) (b (canon-id (cadr args))))
                            (declare (type fixnum a b))
                            (if (<= a b) (pack2 16 a b) (pack2 16 b a))))
                   (:ixor (let ((a (canon-id (car args))) (b (canon-id (cadr args))))
                            (declare (type fixnum a b))
                            (if (<= a b) (pack2 17 a b) (pack2 17 b a))))
                   (:fadd (let ((a (canon-id (car args))) (b (canon-id (cadr args))))
                            (declare (type fixnum a b))
                            (if (<= a b) (pack2 18 a b) (pack2 18 b a))))
                   (:fmul (let ((a (canon-id (car args))) (b (canon-id (cadr args))))
                            (declare (type fixnum a b))
                            (if (<= a b) (pack2 19 a b) (pack2 19 b a))))
                   (:isub (pack2 20 (canon-id (car args)) (canon-id (cadr args))))
                   (:idiv (pack2 21 (canon-id (car args)) (canon-id (cadr args))))
                   (:fsub (pack2 22 (canon-id (car args)) (canon-id (cadr args))))
                   (:fdiv (pack2 23 (canon-id (car args)) (canon-id (cadr args))))
                   (t nil))))
             (walk (bb mem-in known-lists)
               (let ((added nil)
                     (f64-added nil)
                     (local-cp nil)
                     (mem-alist mem-in))
                 (loop for insn across (ir-block-insns bb) do
                   (unless (ir-insn-dead-p insn)
                     (let ((op (ir-insn-op insn))
                           (dst (ir-insn-dst insn)))
                       (when local-cp
                         (case op
                           ((:call :call-sym :call-self :call-local :call-c :call-c-f64
                             :fsin :fcos :fatan2 :fexp :flog :fpow
                             :apply-vec :tail-apply-vec :mv-call :mv-save-all :mv-restore-all
                             :div-generic :sqrt-generic :float-df-generic :rem-generic
                             :alloc-sized-sv :alloc-small-string :alloc-vec :alloc-instance :alloc-symbol :alloc-ratio
                             :alloc-complex :alloc-func :rest-list :key-lookup :values
                             :progv-bind :unwind-push :cons :box-f64 :cell-make :make-closure)
                            (setf local-cp nil))))
                       (when mem-alist
                         (case op
                           ((:rplaca :rplacd :checked-svset :aset-generic :vector-push-extend :vector-push :vector-pop
                             :call :call-sym :call-self :call-local :call-c :call-c-f64
                             :apply-vec :tail-apply-vec :mv-call :mv-save-all :mv-restore-all
                             :div-generic :sqrt-generic :float-df-generic :rem-generic
                             :key-lookup :progv-bind :unwind-push :checked-char-set)
                            (setf mem-alist nil))))
                       (when (eq op :check-array-axis)
                         (let* ((args (ir-insn-args insn))
                                (raw (eq (ir-insn-aux insn) :raw))
                                (n (ir-val-const-val (first args)))
                                (key (if (and raw (typep n '(unsigned-byte 24)))
                                         (pack2 29 n (canon-id (second args)))
                                         (pack2 (if raw 27 28) (canon-id (first args)) (canon-id (second args))))))
                           (if (and table (gethash key table))
                               (setf (ir-insn-dead-p insn) t)
                               (progn
                                 (unless table (setf table (make-hash-table :test 'eql)))
                                 (setf (gethash key table) t)
                                 (push key added)))))
                       (when dst
                         (cond
                           ((and (eq op :check-list)
                                 (member (canon-id (car (ir-insn-args insn))) known-lists))
                            (setf (svref repl (ir-val-id dst)) (car (ir-insn-args insn))
                                  (ir-insn-dead-p insn) t has-repl t))
                           ((eq op :const-pool)
                            (let ((idx (ir-insn-aux insn))
                                  (prev nil))
                              (declare (type fixnum idx))
                              (dolist (p local-cp)
                                (when (= (the fixnum (car p)) idx)
                                  (setf prev (cdr p))
                                  (return)))
                              (if prev
                                  (setf (svref repl (ir-val-id dst)) prev
                                        (ir-insn-dead-p insn) t
                                        has-repl t)
                                  (push (cons idx dst) local-cp))))
                           ((or (eq op :car) (eq op :cdr))
                            (let* ((cid (canon-id (car (ir-insn-args insn))))
                                   (mkey (if (eq op :cdr) (logior (ash cid 1) 1) (ash cid 1)))
                                   (prev nil))
                              (declare (type fixnum cid mkey))
                              (dolist (p mem-alist)
                                (when (= (the fixnum (car p)) mkey)
                                  (setf prev (cdr p))
                                  (return)))
                              (if prev
                                  (setf (svref repl (ir-val-id dst)) prev
                                        (ir-insn-dead-p insn) t
                                        has-repl t)
                                  (push (cons mkey dst) mem-alist))))
                           ((eq op :const-f64)
                            (let ((v (ir-insn-aux insn)))
                              (when (and (floatp v) (/= v 0.0d0))
                                (let ((existing (and f64-table (gethash v f64-table))))
                                  (if existing
                                      (setf (svref repl (ir-val-id dst)) existing
                                            (ir-insn-dead-p insn) t
                                            has-repl t)
                                      (progn
                                        (unless f64-table (setf f64-table (make-hash-table :test 'eql)))
                                        (setf (gethash v f64-table) dst)
                                        (push v f64-added)))))))
                           (t
                            (let ((key (gvn-key insn)))
                              (when key
                                (let ((existing (and table (gethash key table))))
                                  (if existing
                                      (setf (svref repl (ir-val-id dst)) existing
                                            (ir-insn-dead-p insn) t
                                            has-repl t)
                                      (progn
                                        (unless table (setf table (make-hash-table :test 'eql)))
                                        (setf (gethash key table) dst)
                                        (push key added))))))))))))
                 (dolist (child (ir-block-dom-children bb))
                   (let* ((preds (ir-block-preds child))
                          (sole-pred-p (and (consp preds) (null (cdr preds)) (eq (car preds) bb))))
                     (let* ((vec (ir-block-insns bb))
                            (term (and sole-pred-p (plusp (length vec)) (aref vec (1- (length vec)))))
                            (aux (and term (ir-insn-aux term))))
                       (walk child (if sole-pred-p mem-alist nil)
                             (if (and term (eq (ir-insn-op term) :br-tag)
                                      (member (first aux) '(:list :cons)) (eq child (second aux)))
                                 (cons (canon-id (car (ir-insn-args term))) known-lists)
                                 known-lists)))))
                 (when added
                   (dolist (key added)
                     (remhash key table)))
                 (when f64-added
                   (dolist (key f64-added)
                     (remhash key f64-table))))))
      (walk (ir-func-entry-block fn) nil nil))
    (when has-repl
      (ir-apply-replacements fn repl)
      (loop for bb across (ir-func-blocks fn) do (ir-compact-block bb)))))

;;; ============================================================================
;;; Pass 7: Mark-and-Sweep Aggressive Dead Code Elimination (ADCE)
;;; ============================================================================

(defun ir-dce (fn)
  "Mark-and-sweep ADCE: eliminates dead cyclic :phi webs and all dead pure
   instructions (including dead :box-f64 / :box-fixnum / :const-* / :mv-ref)."
  (declare (optimize (speed 3) (safety 0)))
  (let ((blocks (ir-func-blocks fn))
        (ninsns 0))
    (declare (type fixnum ninsns))
    ;; Assign dense IDs 0..ninsns-1 to all non-dead instructions
    (loop for bb across blocks do
      (loop for insn across (ir-block-insns bb) do
        (unless (ir-insn-dead-p insn)
          (setf (ir-insn-id insn) ninsns)
          (incf ninsns))))
    (when (= ninsns 0)
      (return-from ir-dce nil))
    (let ((live (make-array ninsns :element-type '(unsigned-byte 8) :initial-element 0))
          (wl nil))
      (declare (type (simple-array (unsigned-byte 8) (*)) live))
      (labels ((mark (insn)
                 (when (and insn (not (ir-insn-dead-p insn)))
                   (let ((id (ir-insn-id insn)))
                     (declare (type fixnum id))
                     (when (= (aref live id) 0)
                       (setf (aref live id) 1)
                       (push insn wl))))))
        ;; Seed roots: all side-effecting instructions and terminators (dst=nil or non-pure)
        (loop for bb across blocks do
          (loop for insn across (ir-block-insns bb) do
            (when (and (not (ir-insn-dead-p insn))
                       (or (null (ir-insn-dst insn))
                           (and (not (ir-insn-pure-p (ir-insn-op insn)))
                                (not (mixed-extremum-p (ir-insn-dst insn)))
                                (not (and (eq (ir-insn-op insn) :mul-generic)
                                          (eq (ir-insn-aux insn) :exact-complex-operands)))
                                (not (and (eq (ir-insn-op insn) :div-generic)
                                          (eq (ir-insn-aux insn) :exact-double-operands))))))
              (mark insn))))
        ;; Propagate liveness backwards through operands
        (loop while wl do
          (let* ((insn (pop wl))
                 (op (ir-insn-op insn)))
            (cond
              ((eq op :phi)
               (dolist (pair (ir-insn-aux insn))
                 (let ((v (cdr pair)))
                   (when v (mark (ir-val-def v))))))
              ((or (eq op :call-sym) (eq op :tail-call-sym))
               ;; First arg (sym-v) is unused by codegen (uses aux symbol directly)
               (dolist (a (cdr (ir-insn-args insn)))
                 (when a (mark (ir-val-def a)))))
              (t
               (dolist (a (ir-insn-args insn))
                 (when a (mark (ir-val-def a))))))))
        ;; Sweep unmarked instructions
        (loop for bb across blocks do
          (loop for insn across (ir-block-insns bb) do
            (when (and (not (ir-insn-dead-p insn))
                       (= (aref live (ir-insn-id insn)) 0))
              (if (member (ir-insn-op insn) '(:mv-save-all :mv-restore-all))
                  ;; Retain the boundary between an earlier call and a single-value use.
                  (setf (ir-insn-op insn) :discard-values (ir-insn-args insn) nil
                        (ir-insn-aux insn) nil (ir-insn-dst insn) nil)
                  (setf (ir-insn-dead-p insn) t))))
          (ir-compact-block bb))))))

;;; ============================================================================
;;; Pass 7c: Single-Value Call Specialization (e.g. 2-arg TRUNCATE -> %TRUNCATE2-Q)
;;; ============================================================================

(defun ir-specialize-single-value-calls (fn)
  "When a 2-arg CL:TRUNCATE call's secondary value is unused (no following :mv-ref/:mv-save-all),
   route to fixed-arity CL-USER::%TRUNCATE2-Q to skip remainder computation and consing."
  (declare (optimize (speed 3) (safety 0)))
  (let ((q-sym (intern "%TRUNCATE2-Q" "CL-USER")))
    (when (or (eq (ir-func-name fn) 'cl:truncate)
              (eq (ir-func-name fn) q-sym))
      (return-from ir-specialize-single-value-calls))
    (loop for bb across (ir-func-blocks fn) do
      (let* ((insns (ir-block-insns bb))
             (len (length insns)))
        (declare (type fixnum len))
        (dotimes (i len)
          (let ((insn (aref insns i)))
            (when (and (not (ir-insn-dead-p insn))
                       (eq (ir-insn-op insn) :call-sym)
                       (eq (ir-insn-aux insn) 'cl:truncate)
                       (= (length (cdr (ir-insn-args insn))) 2)
                       (< (+ i 1) len))
              (let ((next (ir-insn-op (aref insns (1+ i)))))
                (unless (or (mv-preserving-op-p next)
                            (member next '(:br :mv-ref :mv-save-all :mv-count :ret :throw)))
                  (setf (ir-insn-aux insn) q-sym))))))))))

;;; ============================================================================
;;; Master Optimization Pipeline Driver
;;; ============================================================================

(defun ir-save-values-on-edges (fn)
  ;; Save before parallel phi moves and representation changes can clobber
  ;; the secondary-value registers. Merge the saved vectors at the join.
  (loop for bb across (ir-func-blocks fn) do
    (let* ((save (find-if (lambda (insn) (not (eq (ir-insn-op insn) :phi)))
                          (ir-block-insns bb)))
           (phi (and save (eq (ir-insn-op save) :mv-save-all)
                     (ir-val-def (first (ir-insn-args save))))))
      (when (and phi (eq (ir-insn-op phi) :phi) (eq (ir-insn-block phi) bb)
                 (every (lambda (pair) (block-ends-with-br-to-p (car pair) bb))
                        (ir-insn-aux phi)))
        (let ((inputs nil))
          (dolist (pair (ir-insn-aux phi))
            (let* ((pred (car pair))
                   (vec (ir-new-val fn :type (ir-val-type (ir-insn-dst save))))
                   (insn (%make-ir-insn :mv-save-all vec (list (cdr pair)) (ir-insn-aux save) pred)))
              (setf (ir-val-def vec) insn)
              (ir-insert-before-term pred insn)
              (push (cons pred vec) inputs)))
          (setf (ir-insn-op save) :phi
                (ir-insn-args save) nil
                (ir-insn-aux save) (nreverse inputs)))))))

(defun ir-sink-exit-boxes (fn)
  ;; Move a box used only in a shallower block to its first use there.
  ;; Phi operands are edge uses and must stay available to the predecessor.
  (unless (some (lambda (bb) (plusp (ir-block-loop-depth bb))) (ir-func-blocks fn))
    (return-from ir-sink-exit-boxes))
  (let ((uses (make-array (ir-func-next-val-id fn) :initial-element nil)))
    (loop for bb across (ir-func-blocks fn) do
      (loop for insn across (ir-block-insns bb) do
        (dolist (pair (and (eq (ir-insn-op insn) :phi) (ir-insn-aux insn)))
          (setf (aref uses (ir-val-id (cdr pair))) :multiple))
        (dolist (arg (ir-insn-args insn))
          (let* ((id (ir-val-id arg)) (old (aref uses id)))
            (cond ((null old) (setf (aref uses id) insn))
                  ((and (not (eq old :multiple)) (not (eq (ir-insn-block old) bb)))
                   (setf (aref uses id) :multiple)))))))
    (loop for bb across (ir-func-blocks fn) do
      (loop for insn across (ir-block-insns bb)
            when (member (ir-insn-op insn) '(:box-f64 :box-f32 :box-s64 :box-u64 :box-fixnum)) do
              (let* ((dst (ir-insn-dst insn)) (use (aref uses (ir-val-id dst))))
                (when (and use (not (eq use :multiple))
                           (< (ir-block-loop-depth (ir-insn-block use)) (ir-block-loop-depth bb)))
                  (let* ((target (ir-insn-block use)) (vec (ir-block-insns target))
                         (pos (position use vec)) (n (length vec))
                         (box (%make-ir-insn (ir-insn-op insn) dst (ir-insn-args insn) nil target)))
                    (vector-push-extend nil vec)
                    (loop for i downfrom n above pos do (setf (aref vec i) (aref vec (1- i))))
                    (setf (aref vec pos) box (ir-val-def dst) box (ir-insn-dead-p insn) t)))))
      (ir-compact-block bb))))

(defun share-vector-bases (fn bb)
  ;; Keep derived addresses in one block, across instructions whose continuing
  ;; path cannot run GC. A failing axis check exits through %ARRAY-INDEX-ERROR.
  (let ((groups nil) (starts nil) (insns (ir-block-insns bb)))
    (labels ((finish ()
               (dolist (group groups)
                 (when (cddr group)
                   (let* ((array (first group)) (uses (nreverse (cdr group)))
                          (base (ir-new-val fn :rep :i64 :type :integer))
                          (address (%make-ir-insn :vector-data-address base (list array) nil bb)))
                     (setf (ir-val-def base) address)
                     (push (cons (car uses) address) starts)
                     (dolist (use uses)
                       (setf (ir-insn-args use) (cons base (cdr (ir-insn-args use)))
                             (ir-insn-aux use) :scaled
                             (ir-insn-op use) (if (ir-insn-dst use) :word-ref-indexed :word-set-indexed))))))
               (setf groups nil)))
      (loop for i across insns for op = (ir-insn-op i) for args = (ir-insn-args i) do
        (cond ((member op '(:svref-raw :aref-f64-raw :aref-i64-raw :svset-raw :aset-f64-raw :aset-i64-raw))
               (unless (ir-val-const-p (second args))
                 (let ((g (assoc (first args) groups)))
                   (if g (push i (cdr g)) (push (list (first args) i) groups)))))
              ((and groups (not (member op '(:const-i64 :iadd :isub :imul :box-fixnum :unbox-fixnum
                                             :iand :ior :ixor :ishl-imm :ishr-imm :copy :check-array-axis))))
               (finish))))
      (finish))
    (when starts
      (let ((out (make-array (+ (length starts) (length insns)) :fill-pointer 0 :adjustable t)))
        (loop for i across insns for addr = (cdr (assoc i starts)) do
          (when addr (vector-push-extend addr out))
          (vector-push-extend i out))
        (setf (ir-block-insns bb) out)))))

(defun share-vector-offsets (fn bb &optional single-float-p)
  ;; An index into multiple word vectors has the same byte offset from every
  ;; tagged base. Keep the offset unboxed so GC can still relocate each vector.
  (let ((insns (ir-block-insns bb)) (groups nil))
    (loop for insn across insns
          when (member (ir-insn-op insn) (if single-float-p '(:aref-f32-raw :aset-f32-raw)
                                          '(:svref-raw :svset-raw :aref-f64-raw :aset-f64-raw
                                            :aref-i64-raw :aset-i64-raw))) do
            (let ((idx (second (ir-insn-args insn))))
              (unless (ir-val-const-p idx)
                (let ((group (assoc idx groups)))
                  (if group (push insn (cdr group))
                      (push (list idx insn) groups))))))
    (dolist (group groups)
      (when (cdddr group)
        (let* ((idx (first group)) (offset (ir-new-val fn :rep :i64 :type :integer))
               (def (%make-ir-insn :vector-word-offset offset (list idx) (if single-float-p 2 3) bb))
               (first-use (car (last group))) (pos (position first-use insns)))
          (setf (ir-val-def offset) def)
          (vector-push-extend nil insns)
          (loop for i downfrom (1- (length insns)) above pos do
            (setf (aref insns i) (aref insns (1- i))))
          (setf (aref insns pos) def)
          (dolist (insn (cdr group))
            (setf (ir-insn-args insn) (list* (first (ir-insn-args insn)) offset (cddr (ir-insn-args insn)))
                  (ir-insn-op insn) (if (ir-insn-dst insn) :word-ref-indexed :word-set-indexed))))))
    (when (and (not single-float-p) (or (cdr groups) (cddar groups)))
      (share-vector-bases fn bb))))

(defun ir-select-integer-diamonds (fn)
  (loop with changed = nil for bb across (ir-func-blocks fn) for term = (ir-block-last bb)
        when (and term (eq (ir-insn-op term) :br-cmp)) do
    (destructuring-bind (test yes no) (ir-insn-aux term)
      (let* ((end (ir-block-last yes)) (join (and end (ir-insn-aux end))))
        (when (and (ir-block-p join) (not (eq yes no))
                   (every (lambda (arm)
                            (and (equal (ir-block-preds arm) (list bb))
                                 (block-ends-with-br-to-p arm join)
                                 (<= (length (ir-block-insns arm)) 3)
                                 (loop for i across (ir-block-insns arm) always
                                   (member (ir-insn-op i) '(:br :const-i64 :iadd :isub)))))
                          (list yes no))
                   (= (length (ir-block-preds join)) 2))
          (let* ((joins (ir-block-insns join))
                 (phi (aref joins 0)))
            (when (and (eq (ir-insn-op phi) :phi) (eq (ir-val-rep (ir-insn-dst phi)) :i64)
                       (not (loop for j from 1 below (length joins) thereis
                              (eq (ir-insn-op (aref joins j)) :phi))))
              (dolist (arm (list yes no))
                (let ((insns (ir-block-insns arm)))
                  (loop for j below (1- (length insns)) for i = (aref insns j) do
                    (setf (ir-insn-block i) bb)
                    (ir-insert-before-term bb i))
                  (setf (fill-pointer insns) 0)))
              (let* ((a (cdr (assoc yes (ir-insn-aux phi))))
                     (b (cdr (assoc no (ir-insn-aux phi))))
                     (def (ir-val-def a))
                     (inc-p (and def (eq (ir-insn-op def) :iadd)
                                 (eq b (first (ir-insn-args def)))
                                 (let ((step (second (ir-insn-args def))))
                                   (and (ir-val-const-p step) (eql (ir-val-const-val step) 1)))))
                     (args (append (ir-insn-args term) (if inc-p (list b) (list a b)))))
                (setf (ir-insn-op phi) (if inc-p :inc-if-i64 :select-i64)
                      (ir-insn-args phi) args (ir-insn-aux phi) test))
              (setf (ir-insn-op term) :br (ir-insn-args term) nil (ir-insn-aux term) join
                    (ir-block-succs bb) (list join) (ir-block-preds join) (list bb)
                    (ir-block-succs yes) nil (ir-block-preds yes) nil
                    (ir-block-succs no) nil (ir-block-preds no) nil changed t))))))
        finally (when changed (ir-compute-rpo fn))))

(defun product-exponent-bound (v arrays &optional known (depth 0))
  ;; Bound |v| by an integral power of two whenever v is finite. Keeping
  ;; exponents nonnegative also covers rounding into the subnormal range.
  (or (cdr (assoc v known))
      (let* ((def (ir-val-def v)) (op (and def (ir-insn-op def)))
             (args (and def (ir-insn-args def))))
        (cond
          ((and (ir-val-const-p v) (typep (ir-val-const-val v) 'double-float))
           (let ((x (ir-val-const-val v)))
             (when (ignore-errors (<= (- most-positive-double-float) x most-positive-double-float))
               (max 0 (nth-value 1 (decode-float x))))))
          ((eq op :i64->f64) 63)
          ((eq op :f32->f64) 128)
          ;; A nonzero converted integer has magnitude at least one.
          ((and (< depth 8) (member op '(:fdiv :fdiv-checked))
                (let ((d (ir-val-def (second args)))) (and d (eq (ir-insn-op d) :i64->f64))))
           (product-exponent-bound (first args) arrays known (1+ depth)))
          ((member op '(:aref-f64-raw :word-ref-indexed)) (and arrays (gethash (first args) arrays)))
          ((and (< depth 8) (member op '(:fmul-checked :fmul-rounded :fadd :fsub)))
           (let ((a (product-exponent-bound (first args) arrays known (1+ depth)))
                 (b (product-exponent-bound (second args) arrays known (1+ depth))))
             (and a b (if (member op '(:fadd :fsub)) (1+ (max a b)) (+ a b)))))))))

(defun private-double-vector-bounds (fn)
  (let ((writes (make-hash-table :test 'eq)) (bounds (make-hash-table :test 'eq)))
    (loop for bb across (ir-func-blocks fn) do
      (loop for i across (ir-block-insns bb) for args = (ir-insn-args i) do
        (when (or (eq (ir-insn-op i) :alloc-sized-f64)
                  (and (eq (ir-insn-op i) :call-sym) (eq (ir-insn-aux i) 'col::%make-f64-init)))
          (setf (gethash (ir-insn-dst i) writes) (last args)))))
    (when (plusp (hash-table-count writes))
      (loop for bb across (ir-func-blocks fn) do
        (loop for i across (ir-block-insns bb) for op = (ir-insn-op i) for args = (ir-insn-args i) do
          (when (eq op :phi)
            (dolist (p (ir-insn-aux i)) (remhash (cdr p) writes)))
          (loop for tail on args for v = (car tail) when (gethash v writes) do
            (cond ((and (eq tail args) (member op '(:aset-f64-raw :word-set-indexed)))
                   (push (third args) (gethash v writes)))
                  ((and (eq tail args) (member op '(:aref-f64-raw :word-ref-indexed :vlen))))
                  (t (remhash v writes))))))
      (maphash (lambda (array values)
                 (let ((max 0))
                   (dolist (v values (setf (gethash array bounds) max))
                     (let ((e (product-exponent-bound v nil)))
                       (unless e (return))
                       (setf max (max max e))))))
               writes))
    bounds))

;; Guard a broad exponent range around unity so one test covers several products.
(defconstant +product-guard-min-exponent+ -255)
(defconstant +product-guard-max-exponent+ 257)

(defun guard-product-run (insns start arrays known)
  ;; Specialize a straight-line region on one operand's magnitude. A large
  ;; operand takes the original region, including every store and error check.
  (let* ((first (aref insns start)) (args (ir-insn-args first))
         (a (first args)) (b (second args))
         (ea (product-exponent-bound a arrays known))
         (eb (product-exponent-bound b arrays known))
         (division (eq (ir-insn-op first) :fdiv-checked))
         (guard (cond (division (and ea 1)) ((and ea (not eb)) 1) ((and eb (not ea)) 0))))
    (when guard
      (let ((facts (if division
                       (acons (ir-insn-dst first) (- ea +product-guard-min-exponent+) known)
                       (acons (nth guard args) +product-guard-max-exponent+ known)))
            (checks nil) (end nil))
        (loop for j from start below (min (+ start 64) (length insns))
              for i = (aref insns j) for op = (ir-insn-op i)
              while (or (eq i first)
                        (member op '(:fmul-checked :fmul-rounded :fadd :fsub :aref-f64-raw :aset-f64-raw
                                     :word-ref-indexed :word-set-indexed :vector-word-offset :const-i64 :const-f64)))
              when (eq op :fmul-checked) do
                (let* ((args (ir-insn-args i))
                       (x (product-exponent-bound (first args) arrays facts))
                       (y (product-exponent-bound (second args) arrays facts)))
                  (when (and x y (<= (+ x y) 1023)) (push i checks) (setf end j))))
        (when (and (>= (length checks) 3) (or division (member first checks)))
          (setf (ir-insn-aux first) (cons guard (remove first (nreverse checks))))
          end)))))

(defun group-product-checks (bb)
  ;; A nonfinite operand stays nonfinite through IEEE add, subtract, multiply and square root.
  ;; One finite result can therefore certify several preceding products.
  (let ((insns (ir-block-insns bb)) (output nil) (i 0))
    (loop while (< i (length insns)) do
      (let ((end nil) (checks nil))
        (when (eq (ir-insn-op (aref insns i)) :fmul-checked)
          (let ((deps nil) (products nil))
            (loop for j from i below (length insns)
                  for insn = (aref insns j) for op = (ir-insn-op insn)
                  while (member op '(:fmul-checked :fmul-rounded :fadd :fsub :fmul :fsqrt
                                     :const-f64)) do
                    (let ((mask 0))
                      (dolist (v (ir-insn-args insn))
                        (setf mask (logior mask (or (cdr (assoc v deps)) 0))))
                      (when (eq op :fmul-checked)
                        (setf mask (logior mask (ash 1 (length products))))
                        (push insn products))
                      (when (plusp mask) (push (cons (ir-insn-dst insn) mask) deps))
                      (when (and (cdr products) (= mask (1- (ash 1 (length products)))))
                        (setf end j checks products)))
                  until (>= (length products) 16))))
        (if end
            (let ((result (ir-insn-dst (aref insns end))))
              (unless output
                (setf output (make-array (length insns) :adjustable t :fill-pointer 0))
                (loop for j below i do (vector-push-extend (aref insns j) output)))
              (loop for j from i to end do (vector-push-extend (aref insns j) output))
              (dolist (mul (reverse checks))
                (setf (ir-insn-op mul) :fmul-rounded)
                (vector-push-extend
                 (%make-ir-insn :verify-product nil (cons result (ir-insn-args mul)) nil bb)
                 output))
              (setf i (1+ end)))
            (progn
              (when output (vector-push-extend (aref insns i) output))
              (incf i)))))
    (when output (setf (ir-block-insns bb) output))))

(defun ir-prove-products (fn)
  (let ((arrays nil))
    (loop for bb across (ir-func-blocks fn) do
      (let ((known nil))
        (loop for i across (ir-block-insns bb) when (eq (ir-insn-op i) :fmul-checked) do
          (unless arrays (setf arrays (private-double-vector-bounds fn)))
          (destructuring-bind (a b) (ir-insn-args i)
            (let ((ea (product-exponent-bound a arrays known))
                  (eb (product-exponent-bound b arrays known)))
              (when (and ea eb (<= (+ ea eb) 1023))
                (setf (ir-insn-op i) :fmul-rounded)))
            ;; A finite operand larger than 2^512 would have signalled overflow.
            (when (eq a b) (push (cons a 512) known)))))
      (share-vector-offsets fn bb)
      (share-vector-offsets fn bb t)
      (group-product-checks bb)
      (when arrays
        (let ((known nil) (end -1) (insns (ir-block-insns bb)))
          (loop for i across insns for j from 0 for op = (ir-insn-op i) do
            (when (and (member op '(:fmul-checked :fdiv-checked)) (> j end))
              (setf end (or (guard-product-run insns j arrays known) j)))
            (let ((args (case op (:fmul-checked (ir-insn-args i))
                                  (:verify-product (cdr (ir-insn-args i))))))
              (when (and args (eq (first args) (second args)))
                (push (cons (first args) 512) known)))))))))

(defun ir-split-double-complex (fn)
  (unless (find-if (lambda (x) (and (complexp x) (typep (realpart x) 'double-float)))
                   (ir-func-consts fn))
    (return-from ir-split-double-complex))
  (let ((parts (make-hash-table :test 'eq)) (nodes nil))
    (labels ((fp () (ir-new-val fn :rep :f64 :type :double-float))
             (inputs (insn)
               (if (eq (ir-insn-op insn) :phi) (mapcar #'cdr (ir-insn-aux insn))
                   (ir-insn-args insn)))
             (known (v) (gethash v parts))
             (add (v) (setf (gethash v parts) (cons (fp) (fp)))))
      (loop for bb across (ir-func-blocks fn) do
        (loop for insn across (ir-block-insns bb) do
          (case (ir-insn-op insn)
            (:const-pool
             (let ((x (aref (ir-func-consts fn) (ir-insn-aux insn))))
               (when (and (complexp x) (typep (realpart x) 'double-float))
                 (add (ir-insn-dst insn)))))
            ((:phi :add-generic :sub-generic :mul-generic) (push insn nodes)))))
      ;; Grow from complex literals, then reject joins with any other type.
      (loop while
        (let ((changed nil))
          (dolist (i nodes changed)
            (when (and (not (known (ir-insn-dst i))) (some #'known (inputs i)))
              (add (ir-insn-dst i)) (setf changed t)))))
      (loop while
        (let ((changed nil))
          (dolist (i nodes changed)
            (when (and (known (ir-insn-dst i)) (not (every #'known (inputs i))))
              (remhash (ir-insn-dst i) parts) (setf changed t)))))
      (loop for bb across (ir-func-blocks fn) do
        (let ((out (make-array 16 :adjustable t :fill-pointer 0)))
          (labels ((put (op dst args aux)
                     (let ((i (%make-ir-insn op dst args aux bb)))
                       (setf (ir-val-def dst) i)
                       (vector-push-extend i out) dst))
                   (component (v x)
                     (setf (ir-val-const-p v) t (ir-val-const-val v) x)
                     (put :const-f64 v nil x))
                   (product (a b)
                     (let ((safe (some (lambda (v) (and (ir-val-const-p v)
                                                        (<= -1d0 (ir-val-const-val v) 1d0)))
                                       (list a b))))
                       (put (if safe :fmul-rounded :fmul-checked) (fp) (list a b) nil)))
                   (box (v) (put :box-f64 (ir-new-val fn :type :double-float) (list v) nil)))
            (loop for insn across (ir-block-insns bb) do
              (let* ((op (ir-insn-op insn)) (dst (ir-insn-dst insn))
                     (z (known dst)) (args (ir-insn-args insn)))
                (cond
                  ((and z (eq op :const-pool))
                   (let ((x (aref (ir-func-consts fn) (ir-insn-aux insn))))
                     (component (car z) (realpart x)) (component (cdr z) (imagpart x)))
                   (vector-push-extend insn out))
                  ((and z (eq op :phi))
                   (dolist (access '(car cdr))
                     (put :phi (funcall access z) nil
                          (mapcar (lambda (p) (cons (car p) (funcall access (known (cdr p)))))
                                  (ir-insn-aux insn))))
                   (vector-push-extend insn out))
                  ((and z (member op '(:add-generic :sub-generic :mul-generic)))
                   (let ((a (known (first args))) (b (known (second args))))
                     (if (eq op :mul-generic)
                         (progn
                           (put :fsub (car z) (list (product (car a) (car b)) (product (cdr a) (cdr b))) nil)
                           (put :fadd (cdr z) (list (product (car a) (cdr b)) (product (cdr a) (car b))) nil))
                         (let ((fop (if (eq op :add-generic) :fadd :fsub)))
                           (put fop (car z) (list (car a) (car b)) nil)
                           (put fop (cdr z) (list (cdr a) (cdr b)) nil)))
                     (put :alloc-complex dst (list (box (car z)) (box (cdr z))) nil)))
                  ((and (member op '(:call-sym :tail-call-sym)) (= (length args) 2) (known (second args))
                        (member (ir-insn-aux insn) '(cl:realpart cl:imagpart)))
                   (let ((pair (known (second args))))
                     (let ((v (if (eq (ir-insn-aux insn) 'cl:realpart) (car pair) (cdr pair))))
                       (if (eq op :tail-call-sym)
                           (vector-push-extend (%make-ir-insn :ret nil (list (box v)) nil bb) out)
                           (put :box-f64 dst (list v) nil)))))
                  (t (vector-push-extend insn out))))))
          (setf (ir-block-insns bb) out))))))

(defun ir-eliminate-structure-checks (fn)
  (labels ((walk (bb checked)
             (loop for insn across (ir-block-insns bb)
                   for args = (ir-insn-args insn) do
               (case (ir-insn-op insn)
                 (:check-slot-type
                  (when (eq (ir-val-type (first args))
                            (ecase (ir-insn-aux insn) (fixnum :fixnum) (double-float :double-float)))
                    (setf (ir-insn-dead-p insn) t)))
                 (:check-structure
                  (let* ((object (first args)) (name (first (ir-insn-aux insn)))
                         (def (ir-val-def object))
                         (layout (and def (eq (ir-insn-op def) :alloc-instance)
                                      (ir-val-def (first (ir-insn-args def))))))
                    (if (or (member name (cdr (assoc object checked)))
                            (and layout (eq (ir-insn-op layout) :struct-layout)
                                 (eq name (ir-insn-aux layout)))
                            (equal (ir-val-type object) (list :structure name)))
                        (setf (ir-insn-dead-p insn) t)
                        (push (cons object (cons name (cdr (assoc object checked)))) checked))))))
             (dolist (child (ir-block-dom-children bb)) (walk child checked))))
    (walk (ir-func-entry-block fn) nil)))

(defun ir-unbox-private-structures (fn element)
  ;; Use raw double storage only when every alias sees slot operations or identity.
  ;; ELEMENT identifies the contents of closed cons spines, including their tails.
  (let ((origins (make-hash-table :test 'eq)) (sizes (make-hash-table :test 'eq))
        (excluded (make-hash-table :test 'eq)) (allocations nil) (accesses nil))
    (loop for bb across (ir-func-blocks fn) do
      (loop for i across (ir-block-insns bb) unless (ir-insn-dead-p i) do
        (let* ((args (ir-insn-args i)) (dst (ir-insn-dst i)))
          (case (ir-insn-op i)
            (:alloc-instance
             (let* ((layout (ir-val-def (first args)))
                    (name (and layout (eq (ir-insn-op layout) :struct-layout) (ir-insn-aux layout)))
                    (n (ir-val-const-val (second args))))
               (when name
                 (setf (gethash dst origins) name)
                 (if (and (eq (ir-insn-aux i) :double-float) (typep n '(integer 1 #x3fffffff))
                          (= n (gethash name sizes n)))
                     (progn (setf (gethash name sizes) n) (push i allocations))
                     (setf (gethash name excluded) t)))))
            (:car (setf (gethash dst origins) (funcall element (first args))))))))
    (when allocations
      (loop for bb across (ir-func-blocks fn) do
        (loop for i across (ir-block-insns bb) unless (ir-insn-dead-p i) do
          (let* ((args (ir-insn-args i)) (op (ir-insn-op i)))
            (when (eq op :phi)
              (dolist (edge (ir-insn-aux i)) (setf (gethash (gethash (cdr edge) origins) excluded) t)))
            (loop for tail on args for obj = (car tail) for name = (gethash obj origins)
                  when (and name (gethash name sizes) (not (gethash name excluded))) do
                    (unless
                        (case op
                          ((:eq :nullp :cond-br) t)
                          (:cons (and (eq tail args) (eq name (funcall element (ir-insn-dst i)))))
                          (:rplaca (and (eq tail (cdr args)) (eq name (funcall element (first args)))))
                          (:require-structure-match
                           (and (eq (first args) (second args)) (eq name (first (ir-insn-aux i)))))
                          ((:inst-ref :inst-set)
                           (let ((index (ir-val-const-val (second args))))
                             (when (and (eq tail args) (typep index '(integer 0 *))
                                        (< index (gethash name sizes))
                                        (eq :double-float (ir-val-type (if (eq op :inst-ref)
                                                                           (ir-insn-dst i) (third args)))))
                               (push i accesses))))
                          (otherwise nil))
                      (setf (gethash name excluded) t))))))
      (dolist (i accesses)
        (unless (gethash (gethash (first (ir-insn-args i)) origins) excluded)
          (setf (ir-insn-op i) (if (eq (ir-insn-op i) :inst-ref) :aref-f64 :aset-f64))))
      (dolist (i allocations)
        (unless (gethash (gethash (ir-insn-dst i) origins) excluded)
          (let* ((bb (ir-insn-block i)) (insns (ir-block-insns bb)) (at (position i insns))
                 (zero (ir-new-val fn :type :double-float))
                 (init (%make-ir-insn :const-pool zero nil (ir-add-const fn 0d0) bb)))
            (vector-push-extend i insns)
            (replace insns insns :start1 (1+ at) :start2 at :end2 (1- (length insns)))
            (setf (aref insns at) init (ir-val-def zero) init
                  (ir-insn-op i) :alloc-sized-f64 (ir-insn-aux i) col-abi::+rt-alloc-filled-f64+
                  (ir-insn-args i) (list (second (ir-insn-args i)) zero)
                  (ir-val-type (ir-insn-dst i)) :vec-f64)))))))

(defun ir-local-list-structure-checks (fn)
  ;; For a private list spine, all possible CAR values come from its CONS
  ;; allocations and RPLACA stores. NIL is also possible at the end of a list.
  (let ((checks nil))
    (loop for bb across (ir-func-blocks fn) do
      (loop for i across (ir-block-insns bb)
            when (and (eq (ir-insn-op i) :check-structure) (not (ir-insn-dead-p i))
                      (let ((def (ir-val-def (first (ir-insn-args i)))))
                        (and def (eq (ir-insn-op def) :car))))
            do (push i checks)))
    (when checks
      (let ((edges (make-hash-table :test 'eq)) (facts (make-hash-table :test 'eq))
            (results (make-hash-table :test 'eq)))
        (labels ((link (x y)
                   (unless (or (eq (ir-val-type x) :null) (eq (ir-val-type y) :null))
                     (push y (gethash x edges))
                     (push x (gethash y edges))))
                 (record-car (cell value)
                   (unless (eq (ir-val-type value) :null)
                     (let* ((def (ir-val-def value))
                            (layout (and def (eq (ir-insn-op def) :alloc-instance)
                                         (ir-val-def (first (ir-insn-args def)))))
                            (name (and layout (eq (ir-insn-op layout) :struct-layout) (ir-insn-aux layout))))
                       (pushnew (and name (list name)) (gethash cell facts) :test #'equal))))
                 (element (root)
                   (multiple-value-bind (cached hit) (gethash root results)
                     (if hit cached
                         (let ((todo (list root)) (visited nil) (types nil))
                           (loop while todo for v = (pop todo)
                                 unless (nth-value 1 (gethash v results)) do
                                   (setf (gethash v results) nil)
                                   (push v visited)
                                   (setf types (union types (gethash v facts) :test #'equal))
                                   (dolist (other (gethash v edges)) (push other todo)))
                           (let ((result (and (= (length types) 1) (first (first types)))))
                             (dolist (v visited) (setf (gethash v results) result))
                             result))))))
          (loop for bb across (ir-func-blocks fn) do
            ;; A false edge from CONSP of a proven cons is unreachable.
            (let* ((pred (and (null (cdr (ir-block-preds bb))) (first (ir-block-preds bb))))
                   (term (and pred (ir-block-last pred)))
                   (test (and term (eq (ir-insn-op term) :cond-br)
                              (eq (cdr (ir-insn-aux term)) bb) (not (eq (car (ir-insn-aux term)) bb))
                              (ir-val-def (first (ir-insn-args term))))))
              (unless (and test (eq (ir-insn-op test) :consp)
                           (eq (ir-val-type (first (ir-insn-args test))) :cons))
                (loop for i across (ir-block-insns bb) unless (ir-insn-dead-p i) do
                  (let* ((args (ir-insn-args i)) (a (first args)) (b (second args)) (dst (ir-insn-dst i)))
                    (case (ir-insn-op i)
                      (:cons (link dst b) (record-car dst a) (push nil (gethash a facts)))
                      (:rplacd (link a b))
                      (:rplaca (record-car a b) (push nil (gethash b facts)))
                      ((:cdr :copy :check-list) (link dst a))
                      (:phi (dolist (edge (ir-insn-aux i)) (link dst (cdr edge))))
                      (:const-nil)
                      (otherwise
                       (when dst (push nil (gethash dst facts)))
                       (unless (member (ir-insn-op i) '(:car :consp :listp :nullp :eq :cond-br))
                         (dolist (v args) (push nil (gethash v facts)))))))))))
          (dolist (check checks)
            (let* ((obj (first (ir-insn-args check))) (cursor (first (ir-insn-args (ir-val-def obj)))))
              (when (eq (element cursor) (first (ir-insn-aux check)))
                (setf (ir-insn-op check) :require-structure-match
                      (ir-insn-args check) (list obj obj)))))
          (ir-unbox-private-structures fn #'element))))))

(defun ir-promote-instance-slots (fn)
  ;; Fixed-size instances observed only through their slots have no observable identity.
  (let ((locals nil))
    (loop for bb across (ir-func-blocks fn) do
      (loop for i across (ir-block-insns bb) do
        (case (ir-insn-op i)
          (:unwind-push (return-from ir-promote-instance-slots nil))
          (:alloc-instance
           (let ((n (ir-val-const-val (second (ir-insn-args i)))))
             (when (typep n '(integer 0 64))
               (unless locals (setq locals (make-hash-table :test 'eq)))
               (setf (gethash (ir-insn-dst i) locals) (make-array n :initial-element nil))))))))
    (unless locals (return-from ir-promote-instance-slots nil))
    (loop for bb across (ir-func-blocks fn) do
      (loop for i across (ir-block-insns bb) unless (ir-insn-dead-p i) do
        (let ((args (ir-insn-args i)))
          (if (eq (ir-insn-op i) :phi)
              (dolist (pair (ir-insn-aux i)) (remhash (cdr pair) locals))
              (loop for tail on args for value = (car tail) for slots = (gethash value locals)
                    when slots do
                      (let ((index (and (second args) (ir-val-const-val (second args)))))
                        (if (and (eq tail args) (member (ir-insn-op i) '(:inst-ref :inst-set))
                                 (typep index '(integer 0 *)) (< index (length slots)))
                            (unless (svref slots index) (setf (svref slots index) (new-local-var-id fn)))
                            (remhash value locals))))))))
    (when (zerop (hash-table-count locals)) (return-from ir-promote-instance-slots nil))
    (loop for bb across (ir-func-blocks fn) do
      (let ((out (make-array 16 :adjustable t :fill-pointer 0)))
        (loop for i across (ir-block-insns bb) unless (ir-insn-dead-p i) do
          (let* ((op (ir-insn-op i)) (args (ir-insn-args i))
                 (slots (gethash (if (eq op :alloc-instance) (ir-insn-dst i) (car args)) locals)))
            (cond
              ((and slots (eq op :alloc-instance))
               (let* ((v (ir-new-val fn :type :null)) (init (%make-ir-insn :const-nil v nil nil bb)))
                 (setf (ir-val-def v) init (ir-val-const-p v) t)
                 (vector-push-extend init out)
                 (loop for id across slots when id do
                   (vector-push-extend (%make-ir-insn :var-set nil (list v) id bb) out))))
              ((and slots (member op '(:inst-ref :inst-set)))
               (let ((id (svref slots (ir-val-const-val (second args)))))
                 (if (eq op :inst-set)
                     (vector-push-extend (%make-ir-insn :var-set nil (list (third args)) id bb) out)
                     (let* ((dst (ir-insn-dst i)) (v (ir-new-val fn :type (ir-val-type dst)))
                            (read (%make-ir-insn :var-get v nil id bb)))
                       (setf (ir-val-def v) read (ir-insn-op i) :copy (ir-insn-args i) (list v))
                       (vector-push-extend read out)
                       (vector-push-extend i out)))))
              (t (vector-push-extend i out)))))
        (setf (ir-block-insns bb) out)))
    (ir-mem2reg fn)
    t))

(defun ir-specialize-self-calls (fn)
  ;; Specialize a local copy when recursive call sites agree on a more
  ;; precise argument type. External callers keep the ordinary entry.
  (let ((params (ir-func-params fn)) (sites nil) (blocks (ir-func-blocks fn)))
    (unless (and params (not (ir-func-has-varargs-p fn)) (zerop (ir-func-env-count fn))
                 (< (ir-func-next-val-id fn) 96)
                 (some (lambda (p) (eq (ir-val-type p) :top)) params))
      (return-from ir-specialize-self-calls))
    (loop for bb across blocks do
      (loop for i across (ir-block-insns bb) do
        (case (ir-insn-op i)
          (:call-self (unless (= (length (ir-insn-args i)) (length params))
                        (return-from ir-specialize-self-calls))
                      (push i sites))
          ((:arg :const-tagged :const-pool :const-nil :const-t :copy :values :phi
            :add-generic :sub-generic :mul-generic :div-generic :cmp-generic
            :sqrt-generic :call-sym :br :cond-br :ret))
          (t (return-from ir-specialize-self-calls)))))
    (unless sites (return-from ir-specialize-self-calls))
    (let ((types (mapcar #'ir-val-type (ir-insn-args (first sites)))))
      (unless (and (every (lambda (ty p) (type-subtypep ty (ir-val-type p))) types params)
                   (every (lambda (i) (equal types (mapcar #'ir-val-type (ir-insn-args i)))) sites)
                   (some (lambda (p ty) (and (eq (ir-val-type p) :top) (eq ty :double-float)))
                         params types))
        (return-from ir-specialize-self-calls))
      (let* ((worker (make-ir-func (ir-func-name fn) :speed (ir-func-speed fn)
                                   :safety (ir-func-safety fn) :debug (ir-func-debug fn)))
             (value-map (make-hash-table :test 'eq)) (block-map (make-hash-table :test 'eq))
             (returns nil))
        (setf (ir-func-consts worker) (ir-func-consts fn)
              (ir-func-const-map worker) (ir-func-const-map fn)
              (ir-func-is-local-p worker) t (ir-func-parent-func worker) fn
              (ir-func-min-args worker) (length params) (ir-func-max-args worker) (length params))
        (loop for bb across blocks do
          (setf (gethash bb block-map) (if (eq bb (ir-func-entry-block fn)) (ir-func-entry-block worker)
                                        (ir-new-block worker (ir-block-name bb))))
          (loop for i across (ir-block-insns bb) for dst = (ir-insn-dst i) when dst do
            (let ((v (copy-ir-val dst)))
              (setf (ir-val-id v) (ir-func-next-val-id worker) (gethash dst value-map) v)
              (incf (ir-func-next-val-id worker)))))
        (setf (ir-func-params worker) (mapcar (lambda (p) (gethash p value-map)) params))
        (loop for p in (ir-func-params worker) for ty in types do (setf (ir-val-type p) ty))
        (loop for bb across blocks for block = (gethash bb block-map) do
          (loop for i across (ir-block-insns bb) for op = (ir-insn-op i) for aux = (ir-insn-aux i)
                for dst = (gethash (ir-insn-dst i) value-map)
                for args = (mapcar (lambda (a) (or (gethash a value-map)
                                                  (setf (gethash a value-map) (ir-new-val worker))))
                                   (ir-insn-args i)) do
            (ir-emit worker block op :dst dst :has-dst (not (null dst)) :args args
                     :aux (case op
                            (:br (gethash aux block-map))
                            (:cond-br (cons (gethash (car aux) block-map) (gethash (cdr aux) block-map)))
                            (:phi (mapcar (lambda (p) (cons (gethash (car p) block-map)
                                                            (gethash (cdr p) value-map))) aux))
                            (:call-self worker)
                            (t aux)))
            (when (eq op :call-self) (setf (ir-val-type dst) :double-float))
            (when (eq op :ret) (push (first args) returns))))
        ;; Induct on returning calls. With double recursive results, every
        ;; returning path must produce a double, including every base case.
        (ir-compute-dominators worker)
        (ir-propagate-types worker)
        (when (and returns (every (lambda (v) (eq (ir-val-type v) :double-float)) returns))
          (dolist (site sites)
            (setf (ir-insn-op site) :call-local (ir-insn-aux site) worker
                  (ir-val-type (ir-insn-dst site)) :double-float))
          (push worker (ir-func-local-funcs fn))
          t)))))

(defun ir-inline-small-recursion (fn)
  ;; Inline one level of linear recursion, keeping the original entry for deeper calls.
  (when (and (= (ir-func-speed fn) 3) (not (ir-func-has-varargs-p fn))
             (<= (ir-func-next-block-id fn) 24))
    (let ((site nil) (has-return nil) (size 0))
      (loop for bb across (ir-func-blocks fn) do
        (loop for i across (ir-block-insns bb) for op = (ir-insn-op i) do
          (incf size)
          (unless (and (<= size 48)
                       (member op '(:arg :br :cond-br :phi :call-self :ret
                                    :const-tagged :const-i64 :const-nil :const-t
                                    :box-fixnum :unbox-fixnum :iadd :isub :imul
                                    :iand :ior :ixor :icmp :icmp-bool :nullp :copy)))
            (return-from ir-inline-small-recursion))
          (case op
            (:ret (let* ((v (first (ir-insn-args i))) (def (and v (ir-val-def v))))
                    (unless (and def (not (member (ir-insn-op def) '(:phi :call-self :copy))))
                      (return-from ir-inline-small-recursion))
                    (setf has-return t)))
            (:call-self (when site (return-from ir-inline-small-recursion))
                        (setf site i)))))
      (when (and site has-return)
        (let* ((source (ir-insn-block site))
               (blocks (coerce (ir-func-blocks fn) 'list))
               (join (ir-new-block fn :inline-return))
               (block-map (make-hash-table :test 'eq))
               (value-map (make-hash-table :test 'eq))
               (returns nil))
          (dolist (bb blocks)
            (setf (gethash bb block-map) (ir-new-block fn :inlined))
            (loop for i across (ir-block-insns bb) for dst = (ir-insn-dst i) when dst do
              (setf (gethash dst value-map)
                    (if (eq (ir-insn-op i) :arg)
                        (nth (ir-insn-aux i) (ir-insn-args site))
                        (let ((v (copy-ir-val dst)))
                          (setf (ir-val-id v) (ir-func-next-val-id fn))
                          (incf (ir-func-next-val-id fn))
                          v)))))
          (dolist (bb blocks)
            (let ((block (gethash bb block-map)))
              (loop for i across (ir-block-insns bb)
                    for op = (ir-insn-op i) for aux = (ir-insn-aux i)
                    for dst = (gethash (ir-insn-dst i) value-map)
                    for args = (mapcar (lambda (v) (gethash v value-map)) (ir-insn-args i))
                    do (case op
                         (:arg)
                         (:ret (push (cons block (first args)) returns)
                               (ir-emit fn block :br :aux join :has-dst nil))
                         (t (ir-emit fn block op :dst dst :has-dst (not (null dst)) :args args
                                     :aux (case op
                                            (:br (gethash aux block-map))
                                            (:cond-br (cons (gethash (car aux) block-map) (gethash (cdr aux) block-map)))
                                            (:phi (mapcar (lambda (p) (cons (gethash (car p) block-map)
                                                                           (gethash (cdr p) value-map))) aux))
                                            (t aux))))))))
          (let* ((insns (ir-block-insns source)) (pos (position site insns)))
            (ir-emit fn join :phi :dst (ir-insn-dst site) :aux returns)
            (loop for j from (1+ pos) below (length insns) for i = (aref insns j) do
              (vector-push-extend i (ir-block-insns join))
              (setf (ir-insn-block i) join))
            (setf (fill-pointer insns) pos (ir-block-terminated-p join) t
                  (ir-block-terminated-p source) nil)
            (ir-emit fn source :br :aux (gethash (ir-func-entry-block fn) block-map) :has-dst nil))
          (dolist (succ (ir-block-succs source))
            (loop for i across (ir-block-insns succ) when (eq (ir-insn-op i) :phi) do
              (let ((edge (assoc source (ir-insn-aux i))))
                (when edge (setf (car edge) join)))))
          (ir-compute-dominators fn))))))

(defun optimize-ir-func (fn)
  "Run the full SSA optimization pipeline on FN and all nested sub-funcs."
  (ir-mem2reg fn)
  (ir-self-tailcall-to-loop fn)
  (ir-fold-array-shapes fn)
  (ir-dce fn)
  (ir-save-values-on-edges fn)
  (ir-split-double-complex fn)
  (ir-fold-exact-literals fn)
  (ir-propagate-types fn)
  (when (ir-specialize-self-calls fn) (ir-propagate-types fn))
  (ir-eliminate-structure-checks fn)
  (when (ir-promote-instance-slots fn) (ir-propagate-types fn))
  (when (ir-specialize-truncate-pair fn) (ir-propagate-types fn))
  (when (ir-project-integer-products fn) (ir-propagate-types fn))
  (when (ir-specialize-number-projections fn) (ir-propagate-types fn))
  (when (ir-specialize-bounded-math fn) (ir-propagate-types fn))
  (ir-lower-masked-arithmetic fn)
  (ir-split-complex-phis fn)
  (ir-expand-complex-doubles fn)
  (ir-local-list-structure-checks fn)
  (ir-prove-nonzero-divisors fn)
  (ir-refine-index-operations fn)
  (ir-specialize-ops fn)
  (ir-unbox-phis fn)
  (ir-cancel-box-unbox fn)
  (ir-dce fn)
  (ir-inline-small-recursion fn)
  (ir-const-fold-and-peephole fn)
  (ir-cancel-box-unbox fn)
  (ir-licm fn)
  (ir-gvn fn)
  (ir-select-integer-diamonds fn)
  (ir-select-word-adds fn)
  (ir-dce fn)
  (ir-prove-products fn)
  (ir-sink-exit-boxes fn)
  (ir-specialize-single-value-calls fn)
  ;; Recurse into nested closures and lifted local functions!
  (dolist (sf (ir-func-sub-funcs fn))
    (optimize-ir-func sf))
  (dolist (lf (ir-func-local-funcs fn))
    (optimize-ir-func lf))
  fn)
