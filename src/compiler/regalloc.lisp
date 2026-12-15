;;;; Come On Lisp — Linear Scan Register Allocator (GP Tagged, GP Unboxed, FP)
;;;; 100% GC-exact: separates tagged vs unboxed callee-saved regs and spill slots,
;;;; splits critical edges for clean phi parallel moves, and computes exact
;;;; live-tagged register bitmasks at every inline allocation site!

(in-package #:col-comp)

(defun possible-double-operands-p (args)
  (every (lambda (v) (type-subtypep :double-float (ir-val-type v))) args))

(defun complex-scale-operand (args)
  (let ((a (first args)) (b (second args)))
    (cond ((and (eq (ir-val-type a) :double-float) (type-subtypep :complex-f64 (ir-val-type b))) a)
          ((and (eq (ir-val-type b) :double-float) (type-subtypep :complex-f64 (ir-val-type a))) b))))

(defun possible-double-dividend-p (args)
  (and (type-subtypep :double-float (ir-val-type (first args)))
       (or (type-subtypep :double-float (ir-val-type (second args)))
           (type-subtypep :fixnum (ir-val-type (second args))))))

(defun inline-simple-vector-length (args)
  (let ((n (and args (ir-val-const-val (first args)))))
    (when (typep n '(integer 0 32)) n)))

(defun insn-clobbers-caller-saved-p (op &optional args)
  "Does OP invoke a Lisp/C call or slow-path that clobbers caller-saved x0..x15, d0..d7, d16..d29?"
  (declare (optimize (speed 3) (safety 0)))
  (case op
    ((:call :call-sym :call-self :call-local :call-c :call-c-f64
      :fsin :fcos :fatan2 :fexp :flog :fpow
      :apply-vec :tail-apply-vec :mv-call :mv-save-all :mv-restore-all
      :float-df-generic :rem-generic
      :alloc-vec :rest-list :key-lookup :values :values-list :upcase-ascii-blocks :case-base-blocks :copy-base-to-wide
      :progv-bind :unwind-push :throw :fsinf :fcosf :alloc-sized-f64 :long-octets= :hash-string-codes :fsinh :flog1p :call-c-divmod :fatan :fasinh :fcosh :ftan :ftanh :fexp-checked :guarded-libm)
     t)
    (:div-generic (not (possible-double-dividend-p args)))
    (:sqrt-generic (not (possible-double-operands-p args)))
    (:alloc-sized-sv (not (inline-simple-vector-length args)))
    (:alloc-instance
     (let ((nslots-v (and args (second args))))
       (not (and nslots-v
                 (ir-val-const-p nslots-v)
                 (integerp (ir-val-const-val nslots-v))
                 (<= 0 (the fixnum (ir-val-const-val nslots-v)) 64)))))
    (otherwise nil)))

(defun insn-cold-stub-p (op)
  "Does OP have a pure inline fast path with an out-of-line cold stub that preserves live caller-saved regs?"
  (declare (optimize (speed 3) (safety 0)))
  (case op
    ((:keywordp :stringp :sym-case-probe :sbit-set :sbit-ref :fhypot :add-generic :sub-generic :add-mask-generic :mul-generic
      :cmp-generic :br-cmp-generic
      :ash-imm-generic :ash-generic :checked-vector-ref :check-list
      :logand-generic :logior-generic :logxor-generic
      :aref-generic :aref2-generic :aset-generic :aset2-generic :checked-char :checked-unbox-char :checked-box-char :checked-svset :length-generic :last1
      :vector-push-extend :vector-push :vector-pop :checked-sym-val :check-array-axis :generic-minmax :mod-generic :abs-generic
      :div-generic :sqrt-generic :alloc-list-vector :alloc-bit-vec :vector-pop-f64 :vector-pop-u64 :vector-pop-c128-im :vector-push-raw :fill-raw-vec :check-slot-type :check-structure :structure-match-cell :select-struct-i64 :require-structure-match :checked-char-set :checked-i64-set :f64-round-integer :f32-round-integer :f32->f64-checked :f64->f32-checked :float-sf-generic :logtest-generic :s64-neg-checked :f64-rem-from-q :f64-int-from-q :f64-fround-div-q :f32-rem-from-q :f32-int-from-q :f32-fround-div-q :f32-div-rem :integer-bit-test :require-fixnum-interval :require-specialized-vector :checked-bit-word :checked-char-code :fx-sdiv-checked :u64-udiv-checked :s64-sdiv-checked :u64-urem-checked :s64-srem-checked :s64-smod-checked :boole-generic :boole-dyn-generic :iboole-dyn :aref-arr1-f64-raw :aref-arr1-f32-raw :aref-arr1-resolved :aref-arr1-int-raw :aref-arr1-int-resolved :aref-arr1-c128-part :aref-arr1-c128-part-resolved :aref-arr1-c64-raw :aref-arr1-c64-resolved :aset-arr1-raw :aset-arr1-resolved)
     t)
    (otherwise nil)))

(defun integer-offset-p (op args)
  (and (or (eq op :sub-generic) (type-subtypep (ir-val-type (first args)) :integer))
       (eq (ir-val-type (second args)) :fixnum)))

(defun insn-inline-alloc-p (op args)
  "Does OP do an inline bump-pointer allocation that may call _col_gc_alloc_trampoline?"
  (declare (optimize (speed 3) (safety 0)))
  (case op
    ((:fhypot :cons :box-f64 :box-s64 :box-u64 :cell-make :make-closure :fixnum->dfloat
      :sfloat->dfloat :df-add :df-sub :df-mul :df-div
      :df-sqrt :df-abs :df-neg
      :alloc-small-string :alloc-instance :alloc-symbol :alloc-ratio :alloc-complex :alloc-func :short-list-vector
      :alloc-wide-string-for-overwrite
      :rest-list :call-c-f64 :alloc-small-array :alloc-list-vector :alloc-bit-vec :alloc-narrow-integer :f64-round-integer :s64-neg-checked :f64-rem-from-q :f64-int-from-q :f64-fround-div-q :vector-push-raw :fexp-checked :guarded-libm :box-known-high :alloc-vector-elements :prime-fixnum-quotient)
     t)
    (:alloc-sized-sv (inline-simple-vector-length args))
    ((:add-generic :sub-generic)
     (or (integer-offset-p op args) (possible-double-operands-p args)))
    (:sqrt-generic (possible-double-operands-p args))
    (:mul-generic (or (possible-double-operands-p args) (complex-scale-operand args)))
    (:div-generic (possible-double-dividend-p args))
    (otherwise nil)))

(defun insn-skip-second-arg-p (op args)
  "Return T if INSN encodes (second args) as an ARM64 immediate and does not read its register."
  (declare (optimize (speed 3) (safety 0)))
  (let ((tail (cdr args)))
    (when tail
      (let ((b (car tail)))
        (when (and b (ir-val-const-p b))
          (let ((cv (ir-val-const-val b)))
            (when (integerp cv)
              (case op
                ((:inst-ref :inst-set :inst-ref-f64-raw :inst-set-f64-raw :inst-ref-i64-raw :inst-set-i64-raw) (<= 0 cv 31))
                ((:svref :svref-raw :aref-f64-raw :aref-i64-raw
                  :svset :svset-raw :aset-f64-raw :aset-i64-raw) (<= 0 cv 32))
                ((:aref-i32-raw :aref-u32-raw :aset-i32-raw :aset-u32-raw) (<= 0 cv 64))
                ((:aref-u8-raw :aref-i8-raw :aref-bchar-raw :aset-u8-raw) (<= 0 cv 258))
                ((:iadd :isub :icmp :icmp-bool :check-array-axis) (<= 0 cv 4095))
                ((:add-generic :sub-generic)
                 (and (eq (ir-val-type (first args)) :fixnum) (<= 0 cv 2047)))
                (:imul (shifted-add-multiply-shift b))
                (:br-mask (col-asm::encode-logical-imm64 cv))
                ((:obj-ref :obj-set :raw-u64-ref :raw-u64-set) (<= -1 cv 4094))
                ((:br-cmp :inc-if-i64 :select-i64 :select-f64 :cset-i64)
                 (let ((v (if (eq (ir-val-rep b) :i64) cv (* 2 cv))))
                   (<= 0 v 4095)))
                (t nil)))))))))

(defun insn-uses-vals (insn)
  "Return list of ir-vals whose registers/locations are actually read by INSN."
  (declare (optimize (speed 3) (safety 0)))
  (let ((op (ir-insn-op insn))
        (args (ir-insn-args insn)))
    (cond
      ((eq op :phi) nil)
      ((or (eq op :call-sym) (eq op :tail-call-sym)) (cdr args))
      ((insn-skip-second-arg-p op args)
       (cons (first args) (cddr args)))
      (t args))))

;;; ============================================================================
;;; Step 1: Split Critical Edges (for clean SSA phi lowering!)
;;; ============================================================================

(defun split-phi-edge (fn bb succ rewrite-fn)
  "If BB -> SUCC is a critical edge into a phi-bearing block, insert a split block and call REWRITE-FN."
  (when (ir-block-p succ)
    (let ((sins (ir-block-insns succ)))
      (when (and (> (length sins) 0)
                 (eq (ir-insn-op (aref sins 0)) :phi)
                 (cdr (ir-block-preds succ)))
        (let ((split (ir-new-block fn :crit-split)))
          (ir-emit fn split :br :aux succ :has-dst nil)
          (funcall rewrite-fn split)
          (loop for ins across sins while (eq (ir-insn-op ins) :phi) do
            (dolist (pair (ir-insn-aux ins))
              (when (eq (car pair) bb) (setf (car pair) split))))
          t)))))

(defun split-critical-edges (fn)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((blocks (ir-func-blocks fn))
         (nblocks (length blocks))
         (split-any nil))
    (declare (type fixnum nblocks))
    (dotimes (bi nblocks)
      (let* ((bb (aref blocks bi))
             (insns (ir-block-insns bb))
             (ni (length insns))
             (term (and (> ni 0) (aref insns (- ni 1)))))
        (declare (type fixnum ni))
        (when (and term (eq (ir-insn-op term) :jump-table))
          (let ((aux (ir-insn-aux term)) (seen nil))
            (flet ((split-tgt (succ)
                     (when (and (ir-block-p succ) (not (member succ seen)))
                       (push succ seen)
                       (when (split-phi-edge fn bb succ
                               (lambda (split)
                                 (when (eq (car aux) succ) (setf (car aux) split))
                                 (let ((vec (cdr aux)))
                                   (dotimes (j (length vec))
                                     (when (eq (svref vec j) succ) (setf (svref vec j) split))))))
                         (setf split-any t)))))
              (split-tgt (car aux))
              (loop for succ across (cdr aux) do (split-tgt succ)))))
        (when (and term
                   (case (ir-insn-op term)
                     ((:cond-br :br-cmp :br-cmp-generic :br-fcmp :br-tag :br-mask) t)))
          (let* ((aux (ir-insn-aux term))
                 (pair-p (and (consp aux) (ir-block-p (car aux))))
                 (t1 (if pair-p (car aux) (second aux)))
                 (t2 (if pair-p (cdr aux) (third aux))))
            (flet ((maybe-split (succ)
                     (when (split-phi-edge fn bb succ
                             (lambda (split)
                               (if pair-p
                                   (progn (when (eq (car aux) succ) (setf (car aux) split))
                                          (when (eq (cdr aux) succ) (setf (cdr aux) split)))
                                   (progn (when (eq (second aux) succ) (setf (second aux) split))
                                          (when (eq (third aux) succ) (setf (third aux) split))))))
                       (setf split-any t))))
              (maybe-split t1)
              (unless (eq t2 t1) (maybe-split t2)))))))
    (when split-any (ir-compute-rpo fn))))

;;; ============================================================================
;;; Step 2: Live Interval Computation (with Exact Backward Dataflow Liveness!)
;;; ============================================================================

(defstruct live-interval
  val
  (start 0 :type fixnum)
  (end 0 :type fixnum)
  (crosses-call-p nil)
  (live-at-landing-p nil)
  (reg-class :tagged)) ; :tagged | :i64 | :fp

(defun coalesce-safe-self-use-op-p (op)
  "Return T if OP reads all its inputs before writing its destination register."
  (member op '(:cons :car :cdr :copy
               :iadd :isub :imul :idiv :udiv :imod :ror64
               :iand :ior :ixor :ishl :ishr
               :fadd :fsub :fmul :fdiv
               :fneg :fabs :fsqrt
               :f32-add :f32-sub :f32-mul :f32-div :insert-word-field
               :call :call-sym :call-self :inc-if-i64 :select-i64 :select-f64 :fmul-masked :fdiv-masked :imadd)))

(defun val-unused-after-insn-p (bb insn val)
  (let ((seen nil))
    (loop for ins across (ir-block-insns bb) do
      (if seen
          (when (member val (ir-insn-args ins) :test #'eq) (return-from val-unused-after-insn-p nil))
          (when (eq ins insn) (setf seen t))))
    t))

(defun coalesce-inserted-field (table phi update intervals)
  ;; Allow chained in-place :insert-word-field updates on a loop phi to share phi's register
  ;; when each intermediate value has no uses after the next update in the chain.
  (let ((op (ir-insn-op update))
        (args (ir-insn-args update))
        (bb (ir-insn-block update)))
    (cond
      ((eq op :insert-word-field)
       (let ((chain nil) (cur update))
         (loop
           (let* ((prev (first (ir-insn-args cur)))
                  (pdef (ir-val-def prev)))
             (cond
               ((eq prev phi)
                (when (val-unused-after-insn-p bb cur phi)
                  (dolist (v chain) (setf (gethash v table) phi)))
                (return))
               ((and pdef (eq (ir-insn-op pdef) :insert-word-field)
                     (eq (ir-insn-block pdef) bb)
                     (<= (live-interval-end (svref intervals (ir-val-id prev))) (ir-insn-id cur)))
                (push prev chain)
                (setf cur pdef))
               (t (return)))))))
      ((eq op :copy)
       (let* ((src (first args))
              (sdef (and src (ir-val-def src)))
              (siv (and src (svref intervals (ir-val-id src)))))
         (when (and sdef siv
                    (eq (ir-val-rep src) (ir-val-rep phi))
                    (eq (ir-insn-block sdef) bb)
                    (not (member (ir-insn-op sdef) '(:phi :arg :arg-dyn :opt-arg :nargs :arg-dyn-idx)))
                    (<= (live-interval-end siv) (ir-insn-id update))
                    (or (not (member phi (ir-insn-args sdef) :test #'eq))
                        (coalesce-safe-self-use-op-p (ir-insn-op sdef)))
                    (val-unused-after-insn-p bb sdef phi))
           (setf (gethash src table) phi))))
      ((and (member op '(:iadd :isub :iand :ior :ixor)) (not (member phi args)))
       (dolist (v args)
         (let ((def (ir-val-def v)))
           (when (and def (eq (ir-insn-op def) :insert-word-field) (eq (first (ir-insn-args def)) phi)
                      (eq (ir-insn-block def) bb)
                      (= (ir-insn-id update) (+ 2 (ir-insn-id def))
                         (live-interval-end (svref intervals (ir-val-id v)))))
             (setf (gethash v table) phi))))))))

(defun order-live-intervals (intervals use-counts end-position calls)
  ;; Instruction positions are consecutive even numbers. Visit start buckets
  ;; backwards, keeping the next strictly later call for each interval.
  (let* ((last (1+ (ash end-position -1)))
         (buckets (make-array (1+ last) :initial-element nil))
         (next-call most-positive-fixnum)
         (ordered nil))
    (declare (fixnum last next-call) (simple-vector buckets intervals)
             (type (simple-array (signed-byte 64) (*)) use-counts))
    (dotimes (id (length intervals))
      (let* ((iv (svref intervals id)) (def (and iv (ir-val-def (live-interval-val iv)))))
        (when (and iv (>= (live-interval-end iv) 0)
                   (not (and (zerop (aref use-counts id)) def
                             (member (ir-insn-op def) '(:const-nil :const-t :const-tagged :const-i64 :const-pool)))))
          (let ((start (live-interval-start iv)))
            (push iv (svref buckets (if (= start most-positive-fixnum) last (ash start -1))))))))
    (loop for k of-type fixnum downfrom last to 0 for bucket = (svref buckets k) do
      (dolist (iv bucket)
        (when (< next-call (live-interval-end iv)) (setf (live-interval-crosses-call-p iv) t)))
      (when bucket (setf ordered (nconc bucket ordered)))
      (when (and calls (= (* 2 k) (the fixnum (car calls)))) (setf next-call (pop calls))))
    ordered))

(defun compute-live-intervals (fn)
  "Assign linear instruction IDs in RPO order, compute exact block live-in/live-out
   using pruned global-only flat bitsets (filtering out block-local SSA values!),
   build conservative live intervals [start, end] for every ir-val, and record call positions."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((blocks (ir-func-blocks fn))
         (nblocks (length blocks))
         (nvals (ir-func-next-val-id fn)))
    (declare (type fixnum nblocks nvals))
    (when (= nblocks 0)
      (return-from compute-live-intervals nil))
    (let* ((bb-start (make-array nblocks :element-type '(signed-byte 64) :initial-element 0))
           (bb-end   (make-array nblocks :element-type '(signed-byte 64) :initial-element 0))
           (val-vec  (make-array nvals :initial-element nil))
           (val-uses (make-array nvals :element-type '(signed-byte 64) :initial-element 0))
           (def-bb      (make-array nvals :element-type '(signed-byte 64) :initial-element 0))
           (val-gid     (make-array nvals :element-type '(signed-byte 64) :initial-element 0))
           (global-vids (make-array nvals :element-type '(signed-byte 64) :initial-element 0))
           (nglobal 0)
           (landing-blocks nil)
           (upward-uses nil)
           (extra-defs nil)
           (phi-out-uses nil)
           (block-phi-defs (make-array nblocks :initial-element nil))
           (block-phis     (make-array nblocks :initial-element nil))
           (alloc-sites nil)
           (cold-sites nil)
           (call-positions nil)
           (pos 0))
      (declare (type fixnum nglobal pos)
               (type (simple-array (signed-byte 64) (*))
                     bb-start bb-end val-uses def-bb val-gid global-vids))
      ;; 1. Assign RPO indices, number instructions, collect val-uses, phi info,
      ;;    and identify global (cross-block / upward-exposed) SSA values!
      ;;    Note: def-bb stores (1+ bidx) and val-gid stores (1+ gid) so 0 = unset (zero fill loop!).
      (flet ((ensure-global (vid)
               (declare (type fixnum vid))
               (let ((g1 (aref val-gid vid)))
                 (declare (type fixnum g1))
                 (if (> g1 0)
                     (- g1 1)
                     (let ((ng nglobal))
                       (declare (type fixnum ng))
                       (setf (aref val-gid vid) (+ ng 1)
                             (aref global-vids ng) vid
                             nglobal (+ ng 1))
                       ng)))))
        (dotimes (bidx nblocks)
          (let* ((bb (aref blocks bidx))
                 (bidx1 (+ bidx 1))
                 (ldepth (ir-block-loop-depth bb))
                 (uweight (cond ((= ldepth 0) 1) ((= ldepth 1) 10) (t 100)))
                 (phis nil))
            (declare (type fixnum bidx1 ldepth uweight))
            (setf (ir-block-rpo-num bb) bidx)
            (setf (aref bb-start bidx) pos)
            (flet ((note-use (a)
                     (let ((vid (ir-val-id a)))
                       (declare (type fixnum vid))
                       (setf (svref val-vec vid) a)
                       (setf (aref val-uses vid) (+ (aref val-uses vid) uweight))
                       (when (/= (aref def-bb vid) bidx1)
                         (let ((g (ensure-global vid)))
                           (declare (type fixnum g))
                           (push (cons bidx g) upward-uses))))))
              (loop for insn across (ir-block-insns bb) do
                (setf (ir-insn-id insn) pos)
                (let ((op (ir-insn-op insn))
                      (dst (ir-insn-dst insn)))
                  (when (and (eq op :unwind-push) (second (ir-insn-aux insn)))
                    (push (second (ir-insn-aux insn)) landing-blocks))
                  (when (insn-clobbers-caller-saved-p op (ir-insn-args insn))
                    (push pos call-positions)
                    (setf (ir-func-has-calls-p fn) t))
                  (when (insn-inline-alloc-p op (ir-insn-args insn))
                    (push insn alloc-sites)
                    (setf (ir-func-has-allocs-p fn) t))
                  (when (insn-cold-stub-p op)
                    (push insn cold-sites)
                    (setf (ir-func-has-cold-stubs-p fn) t))
                  (if (eq op :phi)
                      (progn
                        (push insn phis)
                        (dolist (pair (ir-insn-aux insn))
                          (let ((s (cdr pair)))
                            (when s
                              (let ((sid (ir-val-id s)))
                                (declare (type fixnum sid))
                                (setf (aref val-uses sid) (+ (aref val-uses sid) uweight))))))
                        (when dst
                          (let* ((vid (ir-val-id dst))
                                 (prev1 (aref def-bb vid)))
                            (declare (type fixnum vid prev1))
                            (setf (svref val-vec vid) dst)
                            (when (and (> prev1 0) (/= prev1 bidx1))
                              (push (cons (- prev1 1) vid) extra-defs))
                            (setf (aref def-bb vid) bidx1))))
                      (let ((args (ir-insn-args insn)))
                        (cond
                          ((or (eq op :call-sym) (eq op :tail-call-sym))
                           (dolist (a (cdr args)) (note-use a)))
                          ((insn-skip-second-arg-p op args)
                           (note-use (car args))
                           (dolist (a (cddr args)) (note-use a)))
                          (t
                           (dolist (a args) (note-use a))))
                        (when dst
                          (let* ((vid (ir-val-id dst))
                                 (prev1 (aref def-bb vid)))
                            (declare (type fixnum vid prev1))
                            (setf (svref val-vec vid) dst)
                            (when (and (> prev1 0) (/= prev1 bidx1))
                              (push (cons (- prev1 1) vid) extra-defs))
                            (setf (aref def-bb vid) bidx1))))))
                (incf pos 2)))
            (setf (aref bb-end bidx) (if (> pos (+ 2 (aref bb-start bidx))) pos (+ 2 (aref bb-start bidx))))
            (when phis (setf (svref block-phis bidx) (nreverse phis)))))

        ;; Collect phi-uses from bb -> succ (all phi inputs are global!)
        (dotimes (bidx nblocks)
          (let ((bb (aref blocks bidx)))
            (dolist (succ (ir-block-succs bb))
              (let* ((sidx (ir-block-rpo-num succ))
                     (sphis (and (>= sidx 0) (< sidx nblocks) (svref block-phis sidx))))
                (declare (type fixnum sidx))
                (when sphis
                  (dolist (phi-insn sphis)
                    (let ((pair (assoc bb (ir-insn-aux phi-insn) :test #'eq)))
                      (when pair
                        (let* ((v (cdr pair))
                               (vid (ir-val-id v))
                               (g (ensure-global vid)))
                          (declare (type fixnum vid g))
                          (setf (svref val-vec vid) v)
                          (push (cons bidx g) phi-out-uses)))))))))))

      ;; 2. Backward dataflow fixed-point ONLY over the nglobal cross-block values!
      (let* ((nw (if (> nglobal 0) (ash (+ nglobal 31) -5) 0))
             (tot (* nblocks nw))
             (live-in  (if (> nw 0) (make-array tot :element-type '(unsigned-byte 32) :initial-element 0) nil))
             (live-out (if (> nw 0) (make-array tot :element-type '(unsigned-byte 32) :initial-element 0) nil)))
        (declare (type fixnum nw tot))
        (when (> nw 0)
          (let ((use-set (make-array tot :element-type '(unsigned-byte 32) :initial-element 0))
                (def-set (make-array tot :element-type '(unsigned-byte 32) :initial-element 0))
                (li live-in)
                (lo live-out))
            (declare (type (simple-array (unsigned-byte 32) (*)) use-set def-set li lo))
            ;; Populate def-set for global values
            (dotimes (g nglobal)
              (let* ((vid (aref global-vids g))
                     (db1 (aref def-bb vid)))
                (declare (type fixnum vid db1))
                (when (> db1 0)
                  (let ((idx (+ (* (- db1 1) nw) (ash g -5))))
                    (declare (type fixnum idx))
                    (setf (aref def-set idx) (logior (aref def-set idx) (ash 1 (logand g 31))))))))
            (dolist (ed extra-defs)
              (let* ((db (car ed))
                     (vid (cdr ed))
                     (g1 (aref val-gid vid)))
                (declare (type fixnum db vid g1))
                (when (> g1 0)
                  (let* ((g (- g1 1))
                         (idx (+ (* db nw) (ash g -5))))
                    (declare (type fixnum g idx))
                    (setf (aref def-set idx) (logior (aref def-set idx) (ash 1 (logand g 31))))))))
            ;; Populate use-set for upward-exposed uses
            (dolist (u upward-uses)
              (let* ((bidx (car u))
                     (g (cdr u))
                     (idx (+ (* bidx nw) (ash g -5))))
                (declare (type fixnum bidx g idx))
                (setf (aref use-set idx) (logior (aref use-set idx) (ash 1 (logand g 31))))))
            ;; Populate block-phi-defs for global phi destinations
            (dotimes (bidx nblocks)
              (let ((phis (svref block-phis bidx)))
                (when phis
                  (let ((pdefs nil))
                    (dolist (phi-insn phis)
                      (let ((dst (ir-insn-dst phi-insn)))
                        (when dst
                          (let ((g1 (aref val-gid (ir-val-id dst))))
                            (declare (type fixnum g1))
                            (when (> g1 0)
                              (unless pdefs
                                (setf pdefs (make-array nw :element-type '(unsigned-byte 32) :initial-element 0)))
                              (let* ((g (- g1 1))
                                     (pd pdefs)
                                     (w (ash g -5)))
                                (declare (type (simple-array (unsigned-byte 32) (*)) pd)
                                         (type fixnum g w))
                                (setf (aref pd w) (logior (aref pd w) (ash 1 (logand g 31))))))))))
                    (when pdefs (setf (svref block-phi-defs bidx) pdefs))))))
            ;; Pre-seed live-out with phi-uses
            (dolist (pu phi-out-uses)
              (let* ((bidx (car pu))
                     (g (cdr pu))
                     (idx (+ (* bidx nw) (ash g -5))))
                (declare (type fixnum bidx g idx))
                (setf (aref lo idx) (logior (aref lo idx) (ash 1 (logand g 31))))))
            ;; Propagate a changed live-in set only to its predecessors.
            (let ((pending (make-array nblocks :initial-element t))
                  (last (1- nblocks)))
              (declare (simple-vector pending) (fixnum last))
              (loop while (>= last 0) do
                (loop for bidx of-type fixnum downfrom (prog1 last (setf last -1)) downto 0
                      when (svref pending bidx) do
                  (let ((bb (aref blocks bidx))
                        (boff (* bidx nw))
                        (changed nil))
                    (declare (type fixnum boff))
                    (setf (svref pending bidx) nil)
                    (dolist (succ (ir-block-succs bb))
                      (let ((sidx (ir-block-rpo-num succ)))
                        (declare (type fixnum sidx))
                        (when (and (>= sidx 0) (< sidx nblocks))
                          (let ((soff (* sidx nw))
                                (pdefs (svref block-phi-defs sidx)))
                            (declare (type fixnum soff))
                            (if pdefs
                                (let ((pd pdefs))
                                  (declare (type (simple-array (unsigned-byte 32) (*)) pd))
                                  (dotimes (w nw)
                                    (let* ((oi (+ boff w))
                                           (old (aref lo oi))
                                           (add (logand (aref li (+ soff w)) (lognot (aref pd w))))
                                           (nv (logior old add)))
                                      (declare (type fixnum oi old add nv))
                                      (setf (aref lo oi) nv))))
                                (dotimes (w nw)
                                  (let* ((oi (+ boff w))
                                         (old (aref lo oi))
                                         (nv (logior old (aref li (+ soff w)))))
                                    (declare (type fixnum oi old nv))
                                    (setf (aref lo oi) nv))))))))
                    (dotimes (w nw)
                      (let* ((oi (+ boff w))
                             (old (aref li oi))
                             (nv (logior old
                                         (aref use-set oi)
                                         (logand (aref lo oi) (lognot (aref def-set oi))))))
                        (declare (type fixnum oi old nv))
                        (when (/= nv old)
                          (setf (aref li oi) nv changed t))))
                    (when changed
                      (dolist (pred (ir-block-preds bb))
                        (let ((i (ir-block-rpo-num pred)))
                          (when (<= 0 i (1- nblocks))
                            (setf (svref pending i) t)
                            (when (>= i bidx) (setf last (max last i)))))))))))))

        ;; 3. Build [start, end] interval for every ir-val using flat iv-vec!
        (let ((iv-vec (make-array nvals :initial-element nil)))
          (labels ((get-iv (vid)
                     (declare (type fixnum vid))
                     (or (svref iv-vec vid)
                         (let* ((v (svref val-vec vid))
                                (rc (case (ir-val-rep v)
                                      ((:f64 :f32) :fp)
                                      (:i64 :i64)
                                      (t :tagged)))
                                (iv (make-live-interval :val v :start most-positive-fixnum
                                                        :end -1 :reg-class rc)))
                           (setf (svref iv-vec vid) iv)
                           iv)))
                   (extend-id (vid s e)
                     (declare (type fixnum vid s e))
                     (let ((iv (get-iv vid)))
                       (when (< s (live-interval-start iv)) (setf (live-interval-start iv) s))
                       (when (> e (live-interval-end iv))   (setf (live-interval-end iv) e)))))
            (dotimes (bidx nblocks)
              (let* ((bb (aref blocks bidx))
                     (bs (aref bb-start bidx))
                     (be (aref bb-end bidx))
                     (boff (* bidx nw))
                     (landing-p (member bb landing-blocks :test #'eq)))
                (declare (type fixnum bs be boff))
                ;; Poll at the destination of a backward edge, after incoming phi moves
                ;; (bounded compiler-generated :key-scan-hdr loops never allocate or diverge).
                (setf (ir-block-safepoint-p bb)
                      (and (not (eq (ir-block-name bb) :key-scan-hdr))
                           (some (lambda (pred) (>= (ir-block-rpo-num pred) bidx))
                                 (ir-block-preds bb)))
                      (ir-block-safepoint-roots bb) nil)
                (when (ir-block-safepoint-p bb)
                  (setf (ir-func-has-cold-stubs-p fn) t)
                  (dolist (phi (svref block-phis bidx))
                    (push (ir-insn-dst phi) (ir-block-safepoint-roots bb))))
                ;; Scan live-out and live-in global bitsets
                (when (> nw 0)
                  (let ((lo live-out) (li live-in))
                    (declare (type (simple-array (unsigned-byte 32) (*)) lo li))
                    (dotimes (w nw)
                      (let* ((oi (+ boff w))
                             (out-w (aref lo oi))
                             (in-w  (aref li oi)))
                        (declare (type fixnum oi out-w in-w))
                        (let ((base (ash w 5))
                              (bits (logior out-w in-w)))
                          (declare (fixnum base bits))
                          (loop while (plusp bits) do
                            (let* ((mask (logand bits (- bits)))
                                   (vid (aref global-vids (+ base (1- (integer-length mask)))))
                                   (in-p (not (zerop (logand in-w mask))))
                                   (out-p (not (zerop (logand out-w mask)))))
                              (declare (fixnum mask vid))
                              (setf bits (logxor bits mask))
                              (when (and in-p (ir-block-safepoint-p bb))
                                (push (svref val-vec vid) (ir-block-safepoint-roots bb)))
                              (when (and landing-p in-p)
                                (setf (live-interval-live-at-landing-p (get-iv vid)) t))
                              (cond
                                ((and in-p out-p) (extend-id vid bs be))
                                (out-p
                                 (let ((iv (get-iv vid)))
                                   (when (> be (live-interval-end iv))
                                     (setf (live-interval-end iv) be))))
                                (in-p (extend-id vid bs bs))))))))))
                ;; Instruction defs and uses (covers both local and global values!)
                (loop for insn across (ir-block-insns bb) do
                  (let ((p (ir-insn-id insn))
                        (op (ir-insn-op insn))
                        (dst (ir-insn-dst insn)))
                    (declare (type fixnum p))
                    (when dst
                      (if (eq op :phi)
                          (extend-id (ir-val-id dst) bs (+ p 1))
                          (extend-id (ir-val-id dst) p (+ p 1))))
                    (unless (eq op :phi)
                      (let ((args (ir-insn-args insn)))
                        (cond
                          ((or (eq op :call-sym) (eq op :tail-call-sym))
                           (dolist (a (cdr args)) (extend-id (ir-val-id a) p p)))
                          ((insn-skip-second-arg-p op args)
                           (extend-id (ir-val-id (car args)) p p)
                           (dolist (a (cddr args)) (extend-id (ir-val-id a) p p)))
                          (t
                           (dolist (a args) (extend-id (ir-val-id a) p p))))))))))

            ;; 4. Collect intervals and safe back-edge phi coalescing pairs!
            (let ((intervals (order-live-intervals iv-vec val-uses pos call-positions))
                  (backedge-coalesce nil))
              ;; Identify back-edge phi updates that can safely share pdst's physical register
              ;; even when pdst's linear interval extends past pred-bb into a loop exit!
              (when (> nw 0)
                (let ((lo live-out) (li live-in))
                  (declare (type (simple-array (unsigned-byte 32) (*)) lo li))
                  (flet ((bit-set-p (arr bidx vid)
                           (declare (type (simple-array (unsigned-byte 32) (*)) arr)
                                    (type fixnum bidx vid))
                           (let ((g1 (aref val-gid vid)))
                             (declare (type fixnum g1))
                             (and (> g1 0)
                                  (let ((g (- g1 1)))
                                    (declare (type fixnum g))
                                    (/= (logand (aref arr (+ (* bidx nw) (ash g -5)))
                                                (ash 1 (logand g 31)))
                                        0))))))
                    (dotimes (hidx nblocks)
                      (let ((hphis (svref block-phis hidx)))
                        (when hphis
                          (dolist (phi-insn hphis)
                            (let ((pdst (ir-insn-dst phi-insn)))
                              (when pdst
                                (let ((pdst-id (ir-val-id pdst)))
                                  (dolist (pair (ir-insn-aux phi-insn))
                                    (let* ((pred (car pair))
                                           (v (cdr pair))
                                           (pidx (and pred (ir-block-rpo-num pred))))
                                      (when (and v (not (eq v pdst))
                                                 pidx (>= pidx hidx) (< pidx nblocks)
                                                 (eq (ir-val-rep v) (ir-val-rep pdst)))
                                        (let ((def (ir-val-def v))
                                              (v-iv (svref iv-vec (ir-val-id v))))
                                          (when (and def v-iv
                                                     (eq (ir-insn-block def) pred)
                                                     (not (member (ir-insn-op def) '(:arg :arg-dyn :opt-arg :nargs :arg-dyn-idx)))
                                                     (or (not (eq (ir-insn-op def) :phi))
                                                         (not (bit-set-p li pidx pdst-id)))
                                                     (<= (live-interval-end v-iv) (aref bb-end pidx))
                                                     (not (bit-set-p lo pidx pdst-id))
                                                     ;; If def uses pdst, require an op that reads all args before writing dst
                                                     (or (eq (ir-insn-op def) :phi)
                                                         (not (member pdst (ir-insn-args def) :test #'eq))
                                                         (coalesce-safe-self-use-op-p (ir-insn-op def))))
                                            ;; Check v is not live-in to any succ, not used by any other phi on pred->succ,
                                            ;; and pdst is not used in pred strictly after def!
                                            (let ((ok t)
                                                  (vid (ir-val-id v)))
                                              (dolist (s (ir-block-succs pred))
                                                (let ((sidx (ir-block-rpo-num s)))
                                                  (when (and (>= sidx 0) (< sidx nblocks))
                                                    (when (bit-set-p li sidx vid)
                                                      (setf ok nil))
                                                    (dolist (ophi (svref block-phis sidx))
                                                      (unless (eq ophi phi-insn)
                                                        (let ((opair (assoc pred (ir-insn-aux ophi) :test #'eq)))
                                                          (when (and opair (eq (cdr opair) v))
                                                            (setf ok nil))))))))
                                              (when (and ok (val-unused-after-insn-p pred def pdst))
                                                (unless backedge-coalesce
                                                  (setf backedge-coalesce (make-hash-table :test 'eq)))
                                                (coalesce-inserted-field backedge-coalesce pdst def iv-vec)
                                                (setf (gethash v backedge-coalesce) pdst))))))))))))))))))
              (values intervals
                      backedge-coalesce
                      val-uses (nreverse alloc-sites) (nreverse cold-sites)))))))))

;;; ============================================================================
;;; Step 3: Linear Scan Allocation (Unified GP Pool + Separate FP Pool!)
;;; ============================================================================

(defun build-phi-hint-table (fn)
  "Map phi incoming values -> phi destination values (preferring loop back-edges)
   so linear scan coalesces loop updates into the phi's register and avoids back-edge moves."
  (let ((hints nil)
        (is-backedge nil))
    (loop for bb across (ir-func-blocks fn) do
      (let ((insns (ir-block-insns bb)))
        (when (and (> (length insns) 0)
                   (eq (ir-insn-op (aref insns 0)) :phi))
          (unless hints
            (setf hints (make-hash-table :test 'eq)
                  is-backedge (make-hash-table :test 'eq)))
          (let ((bb-rpo (ir-block-rpo-num bb)))
            (loop for insn across insns
                  while (eq (ir-insn-op insn) :phi) do
                    (let ((dst (ir-insn-dst insn)))
                      (when dst
                        (dolist (pair (ir-insn-aux insn))
                          (let ((pred (car pair))
                                (src (cdr pair)))
                            (when (and src (not (eq src dst)))
                              (let ((be (>= (ir-block-rpo-num pred) bb-rpo)))
                                (when (or be (not (gethash src is-backedge)))
                                  (setf (gethash src hints) dst)
                                  (when be (setf (gethash src is-backedge) t))))))))))))))
    hints))

(defun rematerializable-def-p (def)
  "Can DEF be cheaply rematerialized at use sites instead of occupying a stack spill slot?"
  (declare (optimize (speed 3) (safety 0)))
  (and def
       (case (ir-insn-op def)
         ((:const-tagged :const-nil :const-t :const-i64) t)
         (:const-pool
          (let ((aux (ir-insn-aux def)))
            (and (integerp aux) (<= aux 4091)))))))

(defun cheap-cross-call-remat-p (def)
  "Zero-memory or 1-instruction constant defs that should never consume callee-saved regs."
  (declare (optimize (speed 3) (safety 0)))
  (and def
       (case (ir-insn-op def)
         ((:const-nil :const-t :const-tagged :const-i64) t))))

(defun outgoing-register-hints (fn)
  (let ((hints (make-array (ir-func-next-val-id fn) :initial-element nil)))
    (loop for bb across (ir-func-blocks fn) do
      (loop for insn across (ir-block-insns bb)
            for op = (ir-insn-op insn) for args = (ir-insn-args insn)
            do (multiple-value-bind (values limit)
                   (case op
                     ((:call-sym :tail-call-sym :call :tail-call) (values (cdr args) 6))
                     ((:call-self :tail-call-self :call-local :tail-call-local)
                      (let ((tgt (if (or (eq op :call-self) (eq op :tail-call-self))
                                     fn
                                     (ir-insn-aux insn))))
                        (if (and tgt (ir-func-local-unboxed-p tgt))
                            (values (loop for a in args for r in (ir-func-param-reps tgt)
                                          unless (member r '(:f64 :f32)) collect a)
                                    10)
                            (values args (if (and tgt (local-extra-reg-args-p tgt)) 10 6)))))
                     (:values (values args 4))
                     (:ret-mv
                      (if (and (ir-func-local-unboxed-p fn) (ir-func-ret-reps fn))
                          (values (loop for a in args for r in (ir-func-ret-reps fn)
                                        unless (member r '(:f64 :f32)) collect a)
                                  4)
                          (values args 4)))
                     (:ret (if (and (ir-func-local-unboxed-p fn)
                                    (member (ir-func-ret-rep fn) '(:f64 :f32)))
                               (values nil 0)
                               (values args 1)))
                     (t (values nil 0)))
                 (loop for value in values for r below limit
                       do (setf (svref hints (ir-val-id value))
                                (if (and (= limit 10) (>= r 6)) (local-arg-gp-reg r) r))))))
    hints))

(defun func-can-use-extra-caller-regs-p (fn)
  "Return T if FN is a pure leaf function whose instructions never touch x6, x14, or x15 as scratch."
  (and (not (ir-func-has-calls-p fn))
       (not (ir-func-has-allocs-p fn))
       (not (ir-func-has-cold-stubs-p fn))
       (not (ir-func-has-varargs-p fn))
       (not (ir-func-needs-arg-save-p fn))
       (= (ir-func-env-count fn) 0)
       (<= (ir-func-min-args fn) 6)
       (loop for bb across (ir-func-blocks fn) always
         (loop for insn across (ir-block-insns bb) always
           (member (ir-insn-op insn)
                   '(:arg :phi :copy :const-i64 :const-tagged :const-nil :const-t
                     :box-fixnum :unbox-fixnum :iadd :isub :imul :iand :ior :ixor :iboole :u64-minmax
                     :inot :ineg :iadd32 :isub32 :ror32 :ror64 :ishl-imm :ishr-imm :iushr-imm
                     :word-logical-imm :extract-word-field :iadd-shifted :iinteger-length :isqrt-u64 :igcd :ilcm
                     :br :br-cmp :br-mask :ret))))))

(defun allocate-gp-intervals (fn intervals &optional backedge-coalesce val-uses phi-hints)
  "Unified Linear Scan for BOTH :tagged and :i64 GP intervals.
   Caller-saved x0..x15 are shared; callee-saved x19..x21 are strictly :tagged,
   callee-saved x22..x23 are strictly :i64!
   Supports constant rematerialization (:remat) and spill-slot free-list reuse."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((gp-ivs (let ((acc nil))
                   (dolist (iv intervals (nreverse acc))
                     (let ((rc (live-interval-reg-class iv)))
                       (when (or (eq rc :tagged) (eq rc :i64))
                         (push iv acc))))))
         (pinned-active nil)
         (outgoing (outgoing-register-hints fn))
         (free-caller    (if (func-can-use-extra-caller-regs-p fn)
                             (list 8 9 10 11 12 13 0 1 2 3 4 5 7 14 15 6)
                             (list 8 9 10 11 12 13 0 1 2 3 4 5 7)))
         (free-ct        (list 19 20 21 22))
         (free-cu        (list 23))
         (free-spill-tagged nil)
         (free-spill-unboxed nil)
         (mv-protected   (let ((ht nil))
                           (labels ((mark-mv-val (v)
                                      (when (and v (or (null ht) (not (gethash v ht))))
                                        (unless ht (setf ht (make-hash-table :test 'eq)))
                                        (setf (gethash v ht) t)
                                        (let ((def (ir-val-def v)))
                                          (when def
                                            (case (ir-insn-op def)
                                              (:copy (mark-mv-val (first (ir-insn-args def))))
                                              (:phi
                                               (dolist (pair (ir-insn-aux def))
                                                 (mark-mv-val (cdr pair))))))))))
                             (loop for bb across (ir-func-blocks fn) do
                               (loop for in across (ir-block-insns bb)
                                     for op = (ir-insn-op in) do
                                 (case op
                                   (:catch-val (mark-mv-val (ir-insn-dst in)))
                                   ((:mv-ref :mv-save-all :mv-count :ret :throw)
                                    (mark-mv-val (ir-insn-dst in))
                                    (mark-mv-val (if (eq op :throw)
                                                     (second (ir-insn-args in))
                                                     (first (ir-insn-args in)))))))))
                           ht))
         (active nil)         ; list of (iv . reg) sorted by end ascending
         (active-spills nil)) ; list of (iv . spill-loc)
    (labels ((insert-active (entry)
               (let ((end (the fixnum (live-interval-end (car entry)))))
                 (declare (type fixnum end))
                 (if (or (null active) (< end (the fixnum (live-interval-end (caar active)))))
                     (push entry active)
                     (let ((prev active))
                       (loop while (and (cdr prev)
                                        (<= (the fixnum (live-interval-end (caadr prev))) end)) do
                         (setf prev (cdr prev)))
                       (setf (cdr prev) (cons entry (cdr prev)))))))
             (take-reg (r lst)
               (declare (type fixnum r))
               (cond
                 ((null lst) (values nil nil))
                 ((= (the fixnum (car lst)) r) (values (cdr lst) t))
                 (t
                  (let ((prev lst)
                        (cur (cdr lst)))
                    (loop while cur do
                      (when (= (the fixnum (car cur)) r)
                        (rplacd prev (cdr cur))
                        (return-from take-reg (values lst t)))
                      (setf prev cur cur (cdr cur)))
                    (values lst nil)))))
             (remove-active-entry (entry)
               (if (eq (car active) entry)
                   (setf active (cdr active))
                   (let ((prev active)
                         (cur (cdr active)))
                     (loop while cur do
                       (when (eq (car cur) entry)
                         (rplacd prev (cdr cur))
                         (return))
                       (setf prev cur cur (cdr cur))))))
             (take-free-spill (kind iv-start)
               (declare (type fixnum iv-start))
               (let* ((tagged-p (eq kind :spill-tagged))
                      (head (if tagged-p free-spill-tagged free-spill-unboxed))
                      (prev nil)
                      (cur head))
                 (loop while cur do
                   (let ((e (car cur)))
                     (when (<= (the fixnum (cdr e)) iv-start)
                       (if prev
                           (rplacd prev (cdr cur))
                           (if tagged-p
                               (setf free-spill-tagged (cdr cur))
                               (setf free-spill-unboxed (cdr cur))))
                       (return-from take-free-spill (car e))))
                   (setf prev cur cur (cdr cur)))
                 nil))
             (alloc-spill (iv)
               (let* ((val (live-interval-val iv))
                      (def (ir-val-def val))
                      (rc (live-interval-reg-class iv))
                      (iv-start (live-interval-start iv)))
                 (if (rematerializable-def-p def)
                     (list :remat def)
                     (let ((slot
                             (if (eq rc :tagged)
                                 (let ((reused (take-free-spill :spill-tagged iv-start)))
                                   (if reused
                                       (list :spill-tagged reused)
                                       (let ((s (ir-func-n-tagged-spills fn)))
                                         (incf (ir-func-n-tagged-spills fn))
                                         (list :spill-tagged s))))
                                 (let ((reused (take-free-spill :spill-unboxed iv-start)))
                                   (if reused
                                       (list :spill-unboxed reused)
                                       (let ((s (ir-func-n-unboxed-spills fn)))
                                         (incf (ir-func-n-unboxed-spills fn))
                                         (list :spill-unboxed s)))))))
                       (push (cons iv slot) active-spills)
                       slot))))
             (free-reg (r)
               (declare (type fixnum r))
               (cond
                 ((and (>= r 19) (<= r 22)) (push r free-ct))
                 ((= r 23)                  (push r free-cu))
                 (t                         (push r free-caller))))
             (record-callee-used (r)
               (declare (type fixnum r))
               (cond
                 ((and (>= r 19) (<= r 22)) (pushnew r (ir-func-used-callee-tagged fn)))
                 ((= r 23)                  (pushnew r (ir-func-used-callee-unboxed fn)))))
             (reg-compatible-p (r rc crosses mv-prot)
               (declare (type fixnum r))
               (and (or (not mv-prot) (< r 1) (> r 3))
                    (if (eq rc :tagged)
                        (if crosses (and (>= r 19) (<= r 22)) (/= r 23))
                        (if crosses (= r 23) (or (< r 19) (> r 22))))))
             (spill-cost (iv)
               (let* ((val (live-interval-val iv))
                      (def (ir-val-def val)))
                 (cond
                   ((rematerializable-def-p def) 0)
                   (val-uses (aref (the (simple-array (signed-byte 64) (*)) val-uses) (ir-val-id val)))
                   (t 1))))
             (pop-free-caller (mv-prot)
               (if (not mv-prot)
                   (pop free-caller)
                   (let ((prev nil)
                         (cur free-caller))
                     (loop while cur do
                       (let ((x (the fixnum (car cur))))
                         (when (or (< x 1) (> x 3))
                           (if prev
                               (rplacd prev (cdr cur))
                               (setf free-caller (cdr cur)))
                           (return-from pop-free-caller x)))
                       (setf prev cur cur (cdr cur)))
                     nil)))
             (expire-old (cur-start)
               (declare (type fixnum cur-start))
               (loop while (and active (<= (the fixnum (live-interval-end (caar active))) cur-start)) do
                 (free-reg (the fixnum (cdr (pop active)))))
               (when active-spills
                 (let ((rem-sp nil))
                   (dolist (s active-spills)
                     (let ((end-pos (the fixnum (live-interval-end (car s)))))
                       (if (<= end-pos cur-start)
                           (let ((loc (cdr s)))
                             (if (eq (car loc) :spill-tagged)
                                 (push (cons (cadr loc) end-pos) free-spill-tagged)
                                 (push (cons (cadr loc) end-pos) free-spill-unboxed)))
                           (push s rem-sp))))
                   (setf active-spills rem-sp)))))
      (dolist (iv gp-ivs)
        (expire-old (the fixnum (live-interval-start iv)))
        (let* ((v (live-interval-val iv))
               (def (ir-val-def v))
               (rc (live-interval-reg-class iv))
               (crosses (live-interval-crosses-call-p iv))
               (mv-prot (and mv-protected (gethash v mv-protected)))
               ;; Try direct back-edge coalescing with an active loop-header phi!
               (co-dst (and backedge-coalesce (gethash v backedge-coalesce)))
               (co-entry (when co-dst
                           (dolist (a active)
                             (when (eq (live-interval-val (car a)) co-dst)
                               (return a))))))
          (cond
            ((or (and def (eq (ir-insn-op def) :const-nil))
                 (and crosses
                      (or (cheap-cross-call-remat-p def)
                          (and (rematerializable-def-p def)
                               val-uses
                               (<= (aref (the (simple-array (signed-byte 64) (*)) val-uses) (ir-val-id v)) 1)))))
             ;; Never consume a GP register for NIL (always x26!), 1-insn constants across calls,
             ;; or single non-loop-use const-pool loads across calls!
             (setf (ir-val-loc v) (list :remat def)))
            ((and co-entry
                  (>= (the fixnum (live-interval-end (car co-entry))) (the fixnum (live-interval-end iv)))
                  (reg-compatible-p (the fixnum (cdr co-entry)) rc crosses mv-prot))
             (setf (ir-val-loc v) (list :gp (cdr co-entry)))
             (pushnew co-dst pinned-active :test #'eq))
            (t
              (let* ((hint-reg (or (when (and def (not crosses) (not mv-prot)
                                              (not (ir-func-needs-arg-save-p fn)))
                                     (let ((dop (ir-insn-op def)))
                                       (cond
                                         ((and (eq dop :arg) (ir-func-local-unboxed-p fn))
                                          (let ((gp 0))
                                            (loop for r in (ir-func-param-reps fn) for i from 0 do
                                              (when (= i (ir-insn-aux def))
                                                (return (unless (member r '(:f64 :f32)) (local-arg-gp-reg gp))))
                                              (unless (member r '(:f64 :f32)) (incf gp)))))
                                         ((and (eq dop :arg)
                                               (< (the fixnum (ir-insn-aux def))
                                                  (if (local-extra-reg-args-p fn) 10 6)))
                                          (local-arg-gp-reg (ir-insn-aux def)))
                                         ((and (eq dop :opt-arg)
                                               (< (the fixnum (ir-insn-aux def)) 6))
                                          (ir-insn-aux def))
                                         ((eq dop :nargs) +reg-nargs+)
                                         ((member dop '(:call :call-sym :call-self :call-local :values :values-list)) 0))))
                                   (when (and def (member (ir-insn-op def) '(:insert-word-field :copy)))
                                     (let ((loc (ir-val-loc (first (ir-insn-args def)))))
                                       (when (and loc (eq (car loc) :gp)
                                                  (or (not mv-prot) (< (second loc) 1) (> (second loc) 3)))
                                         (second loc))))
                                   (when phi-hints
                                     (let* ((pdst (gethash v phi-hints))
                                            (ploc (and pdst (ir-val-loc pdst))))
                                       (when (and ploc (eq (car ploc) :gp))
                                         (let ((r (the fixnum (cadr ploc))))
                                           (when (or (not mv-prot) (< r 1) (> r 3))
                                             r)))))
                                   ;; Forward join-block phi hint: prefer an incoming value's register if free.
                                   (when (and def (eq (ir-insn-op def) :phi))
                                     (dolist (pair (ir-insn-aux def))
                                       (let* ((inv (cdr pair))
                                              (iloc (and inv (ir-val-loc inv))))
                                         (when (and iloc (eq (car iloc) :gp))
                                           (let ((r (the fixnum (cadr iloc))))
                                             (when (and (reg-compatible-p r rc crosses mv-prot)
                                                        (member r (if crosses
                                                                      (if (eq rc :tagged) free-ct free-cu)
                                                                      free-caller)))
                                               (return r)))))))
                                   (let ((r (svref outgoing (ir-val-id v))))
                                     (when (and r (not crosses) (or (not mv-prot) (zerop r) (> r 3)))
                                       r))))
                     (chosen nil))
                (cond
                  (crosses
                   (if (eq rc :tagged)
                       (progn
                         (when (and hint-reg free-ct)
                           (multiple-value-bind (nl found) (take-reg hint-reg free-ct)
                             (when found (setf free-ct nl chosen hint-reg))))
                         (when (and (null chosen) free-ct)
                           (setf chosen (pop free-ct))))
                       (progn
                         (when (and hint-reg free-cu)
                           (multiple-value-bind (nl found) (take-reg hint-reg free-cu)
                             (when found (setf free-cu nl chosen hint-reg))))
                         (when (and (null chosen) free-cu)
                           (setf chosen (pop free-cu))))))
                  (t
                   (when hint-reg
                     (multiple-value-bind (nl found) (take-reg hint-reg free-caller)
                       (when found (setf free-caller nl chosen hint-reg)))
                     (when (null chosen)
                       (if (eq rc :tagged)
                           (when free-ct
                             (multiple-value-bind (nl found) (take-reg hint-reg free-ct)
                               (when found (setf free-ct nl chosen hint-reg))))
                           (when free-cu
                             (multiple-value-bind (nl found) (take-reg hint-reg free-cu)
                               (when found (setf free-cu nl chosen hint-reg)))))))
                   (unless chosen
                     (cond
                       ((setf chosen (pop-free-caller mv-prot)))
                       ((and (eq rc :tagged) free-ct)
                        (setf chosen (pop free-ct)))
                       ((and (eq rc :i64) free-cu)
                        (setf chosen (pop free-cu)))))))
                (if chosen
                    (progn
                      (record-callee-used (the fixnum chosen))
                      (setf (ir-val-loc v) (list :gp chosen))
                      (insert-active (cons iv chosen)))
                    ;; Pick best spill victim: lowest spill-cost, breaking ties by furthest end!
                    (let ((candidate nil)
                          (best-cost most-positive-fixnum)
                          (best-end -1))
                      (declare (type fixnum best-cost best-end))
                      (dolist (a active)
                        (when (and (reg-compatible-p (the fixnum (cdr a)) rc crosses mv-prot)
                                   (or (null pinned-active)
                                       (not (member (live-interval-val (car a)) pinned-active :test #'eq))))
                          (let ((c (the fixnum (spill-cost (car a))))
                                (e (the fixnum (live-interval-end (car a)))))
                            (declare (type fixnum c e))
                            (when (or (< c best-cost)
                                      (and (= c best-cost) (> e best-end)))
                              (setf candidate a best-cost c best-end e)))))
                      (let ((iv-cost (the fixnum (spill-cost iv))))
                        (declare (type fixnum iv-cost))
                        (if (and candidate
                                 (or (> iv-cost best-cost)
                                     (and (= iv-cost best-cost)
                                          (> best-end (the fixnum (live-interval-end iv))))))
                            (let ((reg (cdr candidate))
                                  (victim-iv (car candidate)))
                              (setf (ir-val-loc (live-interval-val victim-iv))
                                    (alloc-spill victim-iv)
                                    (ir-val-loc v) (list :gp reg))
                              (remove-active-entry candidate)
                              (insert-active (cons iv reg)))
                            (setf (ir-val-loc v) (alloc-spill iv))))))))))))))

(defun allocate-fp-intervals (fn intervals &optional backedge-coalesce phi-hints)
  "Linear Scan for :fp intervals (d0..d7, d16..d29 caller-saved; d8..d15 callee-saved)."
  (let ((fp-ivs (let ((acc nil))
                  (dolist (iv intervals (nreverse acc))
                    (when (eq (live-interval-reg-class iv) :fp)
                      (push iv acc))))))
    (unless fp-ivs (return-from allocate-fp-intervals nil))
    (let* ((pinned-active nil)
           (callee-fp '(8 9 10 11 12 13 14 15))
           (free-caller (list 0 1 2 3 4 5 6 7 16 17 18 19 20 21 22 23 24 25 26 27 28 29))
           (free-callee (copy-list callee-fp))
           (free-spill-fp nil)
           (active nil)
           (active-spills nil))
      (labels ((insert-active (entry)
                 (let ((end (live-interval-end (car entry))))
                   (if (or (null active) (< end (live-interval-end (caar active))))
                       (push entry active)
                       (let ((prev active))
                         (loop while (and (cdr prev) (<= (live-interval-end (caadr prev)) end)) do
                           (setf prev (cdr prev)))
                         (setf (cdr prev) (cons entry (cdr prev)))))))
               (alloc-spill (iv)
                 (let* ((iv-start (live-interval-start iv))
                        (entry (dolist (e free-spill-fp)
                                 (when (<= (cdr e) iv-start)
                                   (return e))))
                        (slot
                          (if entry
                              (progn
                                (setf free-spill-fp (delete entry free-spill-fp :count 1))
                                (list :spill-unboxed (car entry)))
                              (let ((s (ir-func-n-unboxed-spills fn)))
                                (incf (ir-func-n-unboxed-spills fn))
                                (list :spill-unboxed s)))))
                   (push (cons iv slot) active-spills)
                   slot))
               (free-reg (r)
                 (if (member r callee-fp) (push r free-callee) (push r free-caller)))
               (expire-old (cur-start)
                 (loop while (and active (<= (live-interval-end (caar active)) cur-start)) do
                   (free-reg (cdr (pop active))))
                 (when active-spills
                   (let ((rem-sp nil))
                     (dolist (s active-spills)
                       (let ((end-pos (live-interval-end (car s))))
                         (if (<= end-pos cur-start)
                             (push (cons (second (cdr s)) end-pos) free-spill-fp)
                             (push s rem-sp))))
                     (setf active-spills rem-sp)))))
        (dolist (iv fp-ivs)
          (expire-old (live-interval-start iv))
          (let* ((v (live-interval-val iv))
                 (crosses (live-interval-crosses-call-p iv))
                 (co-dst (and backedge-coalesce (gethash v backedge-coalesce)))
                 (co-entry (when co-dst
                             (dolist (a active)
                               (when (eq (live-interval-val (car a)) co-dst)
                                 (return a))))))
            (if (and co-entry
                     (>= (live-interval-end (car co-entry)) (live-interval-end iv))
                     (or (not crosses) (member (cdr co-entry) callee-fp)))
                (progn
                  (setf (ir-val-loc v) (list :fp (cdr co-entry)))
                  (pushnew co-dst pinned-active :test #'eq))
                (let* ((def (ir-val-def v))
                       (hint-reg (or (when (and def (not crosses))
                                       (let ((dop (ir-insn-op def)))
                                         (cond
                                           ((and (eq dop :arg) (ir-func-local-unboxed-p fn))
                                            (let ((fp 0))
                                              (loop for r in (ir-func-param-reps fn) for i from 0 do
                                                (when (= i (ir-insn-aux def))
                                                  (return (when (member r '(:f64 :f32)) fp)))
                                                (when (member r '(:f64 :f32)) (incf fp)))))
                                           ((and (member dop '(:call-self :call-local))
                                                 (let ((tgt (if (eq dop :call-self) fn (ir-insn-aux def))))
                                                   (and tgt (ir-func-local-unboxed-p tgt)
                                                        (or (member (ir-func-ret-rep tgt) '(:f64 :f32))
                                                            (and (ir-func-ret-reps tgt)
                                                                 (member (first (ir-func-ret-reps tgt)) '(:f64 :f32)))))))
                                            0)
                                           ((eq dop :mv-ref-raw)
                                            (let* ((cdef (ir-val-def (first (ir-insn-args def))))
                                                   (tgt (and cdef (if (eq (ir-insn-op cdef) :call-self) fn (ir-insn-aux cdef)))))
                                              (when (and tgt (ir-func-ret-reps tgt))
                                                (let ((fp 0))
                                                  (loop for r in (ir-func-ret-reps tgt) for i from 0 do
                                                    (when (= i (ir-insn-aux def))
                                                      (return (when (member r '(:f64 :f32)) fp)))
                                                    (when (member r '(:f64 :f32)) (incf fp))))))))))
                                     (when phi-hints
                                       (let* ((pdst (gethash v phi-hints))
                                              (ploc (and pdst (ir-val-loc pdst))))
                                         (when (and ploc (eq (first ploc) :fp))
                                           (second ploc))))))
                       (chosen nil))
                  (cond
                    (crosses
                     (cond
                       ((and hint-reg (member hint-reg free-callee))
                        (setf free-callee (delete hint-reg free-callee :count 1) chosen hint-reg))
                       (free-callee (setf chosen (pop free-callee)))))
                    (t
                     (let ((need-low-fp (and (eq (ir-val-type v) :complex-f32)
                                             (ir-val-def v)
                                             (eq (ir-insn-op (ir-val-def v)) :phi))))
                       (cond
                         ((and hint-reg (member hint-reg free-caller))
                          (setf free-caller (delete hint-reg free-caller :count 1) chosen hint-reg))
                         ((and hint-reg (member hint-reg free-callee))
                          (setf free-callee (delete hint-reg free-callee :count 1) chosen hint-reg))
                         ((and need-low-fp (find-if (lambda (r) (< r 16)) free-caller))
                          (let ((r (find-if (lambda (r) (< r 16)) free-caller)))
                            (setf free-caller (delete r free-caller :count 1) chosen r)))
                         ((and need-low-fp free-callee)
                          (setf chosen (pop free-callee)))
                         (free-caller (setf chosen (pop free-caller)))
                         (free-callee (setf chosen (pop free-callee)))))))
                  (if chosen
                      (progn
                        (when (member chosen callee-fp)
                          (pushnew chosen (ir-func-used-callee-fp fn)))
                        (setf (ir-val-loc v) (list :fp chosen))
                        (insert-active (cons iv chosen)))
                      (let ((candidate nil))
                        (dolist (a active)
                          (when (and (or (not crosses) (member (cdr a) callee-fp))
                                     (or (null pinned-active)
                                         (not (member (live-interval-val (car a)) pinned-active :test #'eq))))
                            (setf candidate a)))
                        (if (and candidate
                                 (> (live-interval-end (car candidate)) (live-interval-end iv)))
                            (let ((reg (cdr candidate))
                                  (victim-iv (car candidate)))
                              (setf (ir-val-loc (live-interval-val victim-iv)) (alloc-spill victim-iv)
                                    (ir-val-loc v) (list :fp reg)
                                    active (delete candidate active :count 1))
                              (insert-active (cons iv reg)))
                            (setf (ir-val-loc v) (alloc-spill iv)))))))))))))

;;; ============================================================================
;;; Step 4: Compute Exact Live Tagged Register Masks at Inline Allocation Sites!
;;; ============================================================================

(defun advance-live-intervals (pending active position min-end)
  ;; Both instruction positions and interval starts are in increasing order.
  (declare (optimize (speed 3) (safety 0)) (fixnum position min-end))
  (setf active (delete-if (lambda (iv) (< (live-interval-end iv) min-end)) active))
  (loop while (and pending (< (live-interval-start (first pending)) position))
        do (let ((iv (pop pending)))
             (when (>= (live-interval-end iv) min-end) (push iv active))))
  (values pending active))

(defun compute-gc-alloc-masks (fn intervals alloc-sites)
  "For every inline allocation instruction, compute the 24-bit mask of GP registers
   (x0..x23) currently holding LIVE :tagged values so _col_gc_alloc_trampoline updates them!"
  (declare (optimize (speed 3) (safety 0)))
  (let ((ht (ir-func-live-tagged-at-insn fn)))
    (when (and ht (> (hash-table-count ht) 0)) (clrhash ht))
    (unless alloc-sites
      (return-from compute-gc-alloc-masks nil))
    (let ((tagged-gp nil) (active nil))
      (dolist (iv intervals)
        (when (eq (live-interval-reg-class iv) :tagged)
          (let ((loc (ir-val-loc (live-interval-val iv))))
            (when (and loc (eq (car loc) :gp) (< (the fixnum (cadr loc)) 24))
              (push iv tagged-gp)))))
      (setf tagged-gp (nreverse tagged-gp))
      (dolist (insn alloc-sites)
        (let ((p (the fixnum (ir-insn-id insn)))
              (mask 0))
          (declare (type fixnum p mask))
          (multiple-value-setq (tagged-gp active) (advance-live-intervals tagged-gp active p p))
          (dolist (iv active)
            (let ((r (the fixnum (cadr (ir-val-loc (live-interval-val iv))))))
              (setf mask (logior mask (ash 1 r)))))
          (dolist (v (ir-insn-args insn))
            (when (eq (ir-val-rep v) :tagged)
              (let ((loc (ir-val-loc v)))
                (when (and loc (eq (car loc) :gp) (< (the fixnum (cadr loc)) 24))
                  (setf mask (logior mask (ash 1 (the fixnum (cadr loc)))))))))
          (when (/= mask 0)
            (unless ht
              (setf ht (make-hash-table :test 'eq)
                    (ir-func-live-tagged-at-insn fn) ht))
            (setf (gethash insn ht) mask)))))))

(defun compute-cold-stub-live-regs (fn intervals cold-sites)
  "For every cold-stub op, compute (tagged-gp-regs unboxed-gp-regs fp-regs) of
   caller-saved registers live strictly across the instruction (start < p < end)."
  (declare (optimize (speed 3) (safety 0)))
  (let ((ht (ir-func-cold-live-regs fn)))
    (when (and ht (> (hash-table-count ht) 0)) (clrhash ht))
    (unless cold-sites
      (return-from compute-cold-stub-live-regs nil))
    ;; Pre-filter intervals in caller-saved GP (0..13) or caller-saved FP (0..7, 16..29)
    (let ((caller-ivs nil) (active nil))
      (dolist (iv intervals)
        (let ((loc (ir-val-loc (live-interval-val iv))))
          (when loc
            (let ((kind (car loc))
                  (r (the fixnum (cadr loc))))
              (when (or (and (eq kind :gp) (< r 14))
                        (and (eq kind :fp) (or (< r 8) (>= r 16))))
                (push iv caller-ivs))))))
      (unless caller-ivs
        (return-from compute-cold-stub-live-regs nil))
      (setf caller-ivs (nreverse caller-ivs))
      (dolist (insn cold-sites)
        (let ((p (the fixnum (ir-insn-id insn)))
              (tmask 0)
              (umask 0)
              (fmask 0))
          (declare (type fixnum p tmask umask fmask))
          (multiple-value-setq (caller-ivs active) (advance-live-intervals caller-ivs active p (1+ p)))
          (dolist (iv active)
            (let* ((v (live-interval-val iv))
                   (r (the fixnum (cadr (ir-val-loc v)))))
              (case (live-interval-reg-class iv)
                (:tagged (setf tmask (logior tmask (ash 1 r))))
                (:i64 (setf umask (logior umask (ash 1 r))))
                (:fp (setf fmask (logior fmask (ash 1 r)))))))
          ;; Exclude dst's own register (if any)
          (let* ((dst (ir-insn-dst insn))
                 (dloc (and dst (ir-val-loc dst))))
            (when dloc
              (let ((dr (the fixnum (cadr dloc))))
                (cond
                  ((and (eq (car dloc) :gp) (< dr 14))
                   (let ((bit (lognot (ash 1 dr))))
                     (setf tmask (logand tmask bit)
                           umask (logand umask bit))))
                  ((and (eq (car dloc) :fp) (or (< dr 8) (>= dr 16)))
                   (setf fmask (logand fmask (lognot (ash 1 dr)))))))))
          (when (or (/= tmask 0) (/= umask 0) (/= fmask 0))
            (unless ht
              (setf ht (make-hash-table :test 'eq)
                    (ir-func-cold-live-regs fn) ht))
            (let ((lt nil) (lu nil) (lf nil))
              (dotimes (r 14)
                (when (logbitp r tmask) (push r lt))
                (when (logbitp r umask) (push r lu)))
              (dotimes (r 30)
                (when (logbitp r fmask) (push r lf)))
              (setf (gethash insn ht) (list (nreverse lt) (nreverse lu) (nreverse lf))))))))))

;;; ============================================================================
;;; Step 5: Collect Phi Edge Moves
;;; ============================================================================

(defun collect-phi-edge-moves (fn)
  "Populate (ir-func-phi-moves fn): (phi-edge-key pred succ) -> list of (dst-val . src-val)."
  (declare (optimize (speed 3) (safety 0)))
  (let ((ht (ir-func-phi-moves fn)))
    (when (and ht (> (hash-table-count ht) 0)) (clrhash ht))
    (loop for succ across (ir-func-blocks fn) do
      (loop for insn across (ir-block-insns succ)
            while (eq (ir-insn-op insn) :phi) do
              (let ((dst (ir-insn-dst insn)))
                (dolist (pair (ir-insn-aux insn))
                  (let* ((pred (car pair))
                         (src (cdr pair))
                         (key (phi-edge-key pred succ)))
                    (unless ht
                      (setf ht (make-hash-table :test 'equal)
                            (ir-func-phi-moves fn) ht))
                    (push (cons dst src) (gethash key ht)))))))))

;;; ============================================================================
;;; Step 1b: Live-Range Splitting for Loop-Invariant Values in Call-Free Loops
;;; ============================================================================

(defun ir-split-call-free-loops (fn)
  "Promote loop-invariant values used inside call-free natural loops via preheader :copy
   so they receive caller-saved GP/FP registers instead of spilling across outer calls."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((blocks (ir-func-blocks fn))
         (nblocks (length blocks)))
    (declare (type fixnum nblocks))
    (when (< nblocks 2) (return-from ir-split-call-free-loops))
    (let ((has-loop nil))
      (loop for bb across blocks do
        (when (> (the fixnum (ir-block-loop-depth bb)) 0)
          (setf has-loop t)
          (return)))
      (unless has-loop (return-from ir-split-call-free-loops)))
    (let ((has-call (make-array nblocks :initial-element nil))
          (last-call-rpo -1))
      (declare (type simple-vector has-call) (type fixnum last-call-rpo))
      (dotimes (i nblocks)
        (let ((bb (aref blocks i)))
          (setf (ir-block-rpo-num bb) i)
          (loop for insn across (ir-block-insns bb) do
            (when (insn-clobbers-caller-saved-p (ir-insn-op insn) (ir-insn-args insn))
              (setf (svref has-call i) t
                    last-call-rpo i)
              (return)))))
      (when (< last-call-rpo 0) (return-from ir-split-call-free-loops))
      (let ((entry (ir-func-entry-block fn))
            (loops (make-hash-table :test 'eq))) ; hdr -> body-ht
        (labels ((dom-p (a b)
                   (let ((cur b))
                     (loop
                       (when (eq cur a) (return t))
                       (when (or (null cur) (eq cur (ir-block-idom cur))) (return nil))
                       (setf cur (ir-block-idom cur))))))
          ;; Discover natural loops from back-edges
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
        ;; Filter to call-free loops (including entire RPO span) with clean outside predecessors
        (let ((cf-loops nil))
          (maphash
           (lambda (hdr body)
             (unless (eq hdr entry)
               (let ((min-rpo most-positive-fixnum)
                     (max-rpo -1)
                     (ok t))
                 (maphash (lambda (b _)
                            (declare (ignore _))
                            (let ((r (ir-block-rpo-num b)))
                              (when (< r min-rpo) (setf min-rpo r))
                              (when (> r max-rpo) (setf max-rpo r))))
                          body)
                 (loop for r from min-rpo to max-rpo do
                   (when (svref has-call r)
                     (setf ok nil)
                     (return)))
                 (when ok
                   (let ((out-preds (remove-if (lambda (p) (gethash p body))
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
                       (push (cons hdr body) cf-loops)))))))
           loops)
          (unless cf-loops (return-from ir-split-call-free-loops))
          ;; Keep outermost call-free loops only
          (let ((outermost nil)
                (modified nil))
            (dolist (lp cf-loops)
              (let ((hdr (car lp))
                    (nested nil))
                (dolist (other cf-loops)
                  (when (and (not (eq other lp))
                             (gethash hdr (cdr other)))
                    (setf nested t)
                    (return)))
                (unless nested (push lp outermost))))
            (dolist (lp outermost)
              (let* ((hdr (car lp))
                     (body (cdr lp))
                     (out-preds (remove-if (lambda (p) (gethash p body))
                                           (ir-block-preds hdr)))
                     (use-counts (make-hash-table :test 'eq)))
                ;; Count uses of external SSA values inside the loop
                (maphash
                 (lambda (bb _)
                   (declare (ignore _))
                   (loop for insn across (ir-block-insns bb) do
                     (if (eq (ir-insn-op insn) :phi)
                         (dolist (pair (ir-insn-aux insn))
                           (when (gethash (car pair) body)
                             (let* ((v (cdr pair))
                                    (def (and v (ir-val-def v))))
                               (when (and def (not (gethash (ir-insn-block def) body)))
                                 (incf (gethash v use-counts 0))))))
                         (dolist (v (insn-uses-vals insn))
                           (let ((def (and v (ir-val-def v))))
                             (when (and def (not (gethash (ir-insn-block def) body)))
                               (incf (gethash v use-counts 0))))))))
                 body)
                ;; Select top GP (<= 6) and FP (<= 6) non-trivial invariant candidates that may cross calls
                (let ((gp-cands nil)
                      (fp-cands nil))
                  (maphash
                   (lambda (v cnt)
                     (let* ((def (ir-val-def v))
                            (dop (and def (ir-insn-op def)))
                            (def-rpo (if (and def (ir-insn-block def))
                                         (ir-block-rpo-num (ir-insn-block def))
                                         0)))
                       (unless (or (> def-rpo last-call-rpo)
                                   (member dop '(:const-nil :const-t))
                                   (and (eq dop :const-i64)
                                        (ir-val-const-p v)
                                        (integerp (ir-val-const-val v))
                                        (<= 0 (ir-val-const-val v) 4095)))
                         (if (member (ir-val-rep v) '(:f64 :f32))
                             (push (cons v cnt) fp-cands)
                             (push (cons v cnt) gp-cands)))))
                   use-counts)
                  (setf gp-cands (sort gp-cands #'> :key #'cdr)
                        fp-cands (sort fp-cands #'> :key #'cdr))
                  (when (> (length gp-cands) 6) (setf gp-cands (subseq gp-cands 0 6)))
                  (when (> (length fp-cands) 6) (setf fp-cands (subseq fp-cands 0 6)))
                  (let ((cands (nconc (mapcar #'car gp-cands) (mapcar #'car fp-cands))))
                    (when cands
                      (setf modified t)
                      (let ((pre (ir-new-block fn :loop-preheader))
                            (repl-ht (make-hash-table :test 'eq)))
                        ;; Redirect all outside preds hdr -> pre
                        (dolist (p out-preds)
                          (ir-rewrite-block-target p hdr pre))
                      ;; Update phis in hdr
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
                                         (cons (cons pre (cdar opairs)) (nreverse ipairs))))
                                  ((> (length opairs) 1)
                                   (let* ((dst (ir-insn-dst insn))
                                          (mv (ir-new-val fn :rep (ir-val-rep dst)
                                                          :type (ir-val-type dst)))
                                          (mphi (%make-ir-insn :phi mv nil (nreverse opairs) pre)))
                                     (setf (ir-val-def mv) mphi)
                                     (ir-insert-at-front pre mphi)
                                     (setf (ir-insn-aux insn)
                                           (cons (cons pre mv) (nreverse ipairs))))))))
                      ;; Emit :copy in pre for each promoted invariant value
                      (dolist (v cands)
                        (let ((cv (ir-new-val fn :rep (ir-val-rep v) :type (ir-val-type v))))
                          (setf (ir-val-const-p cv) (ir-val-const-p v)
                                (ir-val-const-val cv) (ir-val-const-val v))
                          (ir-emit fn pre :copy :dst cv :args (list v)
                                   :rep (ir-val-rep v) :type (ir-val-type v))
                          (setf (gethash v repl-ht) cv)))
                      (ir-emit fn pre :br :aux hdr :has-dst nil)
                      ;; Replace uses inside loop body (and hdr phis from pre/body)
                      (maphash
                       (lambda (bb _)
                         (declare (ignore _))
                         (loop for insn across (ir-block-insns bb) do
                           (if (eq (ir-insn-op insn) :phi)
                               (dolist (pair (ir-insn-aux insn))
                                 (when (or (gethash (car pair) body) (eq (car pair) pre))
                                   (let ((nv (gethash (cdr pair) repl-ht)))
                                     (when nv (setf (cdr pair) nv)))))
                               (let ((args (ir-insn-args insn)))
                                 (when (some (lambda (a) (gethash a repl-ht)) args)
                                   (setf (ir-insn-args insn)
                                         (mapcar (lambda (a) (or (gethash a repl-ht) a))
                                                 args)))))))
                       body)))))))
          (when modified
            (ir-compute-rpo fn))))))))

;;; ============================================================================
;;; Master Register Allocation Driver
;;; ============================================================================

(defun regalloc-ir-func (fn)
  (ir-split-call-free-loops fn)
  (split-critical-edges fn)
  (setf (ir-func-has-calls-p fn) nil
        (ir-func-has-allocs-p fn) nil
        (ir-func-has-cold-stubs-p fn) nil
        (ir-func-n-tagged-spills fn) 0
        (ir-func-n-unboxed-spills fn) 0
        (ir-func-used-callee-tagged fn) nil
        (ir-func-used-callee-unboxed fn) nil
        (ir-func-used-callee-fp fn) nil)
  (when (or (ir-func-needs-arg-save-p fn) (> (ir-func-min-args fn) 6))
    (setf (ir-func-has-calls-p fn) t))
  (multiple-value-bind (intervals backedge-coalesce val-uses alloc-sites cold-sites)
      (compute-live-intervals fn)
    (dolist (iv intervals)
      (when (live-interval-live-at-landing-p iv)
        (let* ((v (live-interval-val iv))
               (def (ir-val-def v)))
          ;; Ordinary intervals omit the protected code on a nonlocal exit.
          ;; A private slot keeps the saved input live until control returns.
          (setf (ir-val-loc v)
                (cond ((rematerializable-def-p def) (list :remat def))
                      ((eq (live-interval-reg-class iv) :tagged)
                       (prog1 (list :spill-tagged (ir-func-n-tagged-spills fn))
                         (incf (ir-func-n-tagged-spills fn))))
                      (t
                       (prog1 (list :spill-unboxed (ir-func-n-unboxed-spills fn))
                         (incf (ir-func-n-unboxed-spills fn)))))))))
    (setf intervals (delete-if #'live-interval-live-at-landing-p intervals))
    (let ((phi-hints (build-phi-hint-table fn)))
      (allocate-gp-intervals fn intervals backedge-coalesce val-uses phi-hints)
      (allocate-fp-intervals fn intervals backedge-coalesce phi-hints))
    (compute-gc-alloc-masks fn intervals alloc-sites)
    (compute-cold-stub-live-regs fn intervals cold-sites)
    (collect-phi-edge-moves fn))
  (dolist (sf (ir-func-sub-funcs fn))
    (regalloc-ir-func sf))
  (dolist (lf (ir-func-local-funcs fn))
    (regalloc-ir-func lf))
  fn)
