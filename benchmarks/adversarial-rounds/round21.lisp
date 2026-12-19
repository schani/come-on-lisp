;;;; Adversarial micro-benchmarks, round 21: COL, SBCL and compiled CLISP
(in-package #:cl-user)

(defvar *adv-sink* nil)
(defvar *adv-only* nil)

(defun adv-run (name fn)
  (when (or (null *adv-only*) (search *adv-only* name))
    (handler-case
        (progn
          (setq *adv-sink* (funcall fn))
          (let ((best nil) (res nil))
            (dotimes (i 3)
              (let* ((t0 (get-internal-real-time)) (r (funcall fn))
                     (dt (/ (float (- (get-internal-real-time) t0) 1d0)
                            (/ internal-time-units-per-second 1000d0))))
                (setq res r)
                (when (or (null best) (< dt best)) (setq best dt))))
            (format t "~&RESULT ~A ~,3F ~A~%" name best
                    (let ((s (prin1-to-string res)))
                      (substitute #\_ #\Space (if (> (length s) 40) (subseq s 0 40) s))))))
      (error (e)
        (format t "~&RESULT ~A ERROR ~A~%" name
                (substitute #\Space #\Newline (princ-to-string e)))))
    (finish-output)))

(defvar *adv-benches* nil)
(defmacro defbench (name &body body)
  `(push (cons ,name (lambda () ,@body)) *adv-benches*))

(defmacro repeat21 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row21 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat21 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun fold21 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest21 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest21 (s)
  (let ((h 0))
    (dotimes (i (length s) h)
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP21 — Compiler Frontend, Optimizer, Regalloc & ARM64 Codegen (12 rows)
;;; ============================================================================

(defstruct r21-c64-box
  (z #C(0.0f0 0.0f0) :type (complex single-float))
  (k 0 :type fixnum))

(defstruct r21-c128-box
  (z #C(0.0d0 0.0d0) :type (complex double-float))
  (k 0 :type fixnum))

(defun r21-comp-tail-spec (da ua sa)
  (declare (type (simple-array double-float (*)) da)
           (type (simple-array (unsigned-byte 64) (*)) ua)
           (type (simple-array fixnum (*)) sa))
  (let ((facc 0.0d0) (iacc 0) (n (length da)))
    (declare (type double-float facc) (type fixnum iacc n))
    (labels ((tail-f (x k)
               (declare (type double-float x) (type fixnum k))
               (if (zerop (logand k 1))
                   (expt x 3)
                   (if (zerop (logand k 2))
                       (abs (- x 4.0d0))
                       (signum (- x 3.0d0)))))
             (tail-u (u k)
               (declare (type (unsigned-byte 64) u) (type fixnum k))
               (if (zerop (logand k 1))
                   (logcount u)
                   (if (zerop (logand k 2))
                       (integer-length u)
                       (isqrt u))))
             (tail-g (a b)
               (declare (type (integer 1 100000) a b))
               (gcd a b)))
      (dotimes (i n)
        (let ((fv (tail-f (aref da i) i))
              (uv (tail-u (aref ua i) i))
              (gv (tail-g (+ 1 (logand (abs (aref sa i)) #xfff))
                          (+ 3 (logand (abs (aref sa (logand (+ i 7) 255))) #xfff)))))
          (declare (type double-float fv) (type fixnum uv gv))
          (incf facc fv)
          (setf iacc (logand #xffffff (+ iacc uv gv))))))
    (logand #xffffff (+ iacc (fdigest21 facc)))))

(declaim (notinline r21-cdot-ret))
(defun r21-cdot-ret (ca cb)
  (declare (type (simple-array (complex double-float) (*)) ca cb))
  (let ((acc #C(0.0d0 0.0d0)) (n (length ca)))
    (declare (type (complex double-float) acc) (type fixnum n))
    (dotimes (i n acc)
      (let ((z (* (aref ca i) (aref cb i))))
        (declare (type (complex double-float) z))
        (if (zerop (logand i 1))
            (setf acc (+ acc z))
            (setf acc (- acc z)))))))

(defun r21-comp-cpx-phi-nested (ca cb c64a)
  (declare (type (simple-array (complex double-float) (*)) ca cb)
           (type (simple-array (complex single-float) (*)) c64a))
  (let ((z1 (r21-cdot-ret ca cb))
        (outer #C(0.0d0 0.0d0))
        (outer64 #C(0.0f0 0.0f0))
        (n (length ca)))
    (declare (type (complex double-float) z1 outer)
             (type (complex single-float) outer64)
             (type fixnum n))
    (dotimes (r 8)
      (dotimes (i n)
        (setf outer (+ outer (* (aref ca i) (aref cb (logand (+ i r) (1- n))))))
        (if (zerop (logand (+ i r) 1))
            (setf outer64 (+ outer64 (aref c64a i)))
            (setf outer64 (- outer64 (aref c64a i))))))
    (logand #xffffff (+ (fdigest21 (+ (realpart z1) (realpart outer) (float (realpart outer64) 1d0)))
                        (* 3 (fdigest21 (+ (imagpart z1) (imagpart outer) (float (imagpart outer64) 1d0))))))))

(defun r21-comp-mv-cond3 (da db)
  (declare (type (simple-array double-float (*)) da db))
  (let ((s1 0.0d0) (s2 0.0d0) (s3 0.0d0) (n (length da)))
    (declare (type double-float s1 s2 s3) (type fixnum n))
    (dotimes (i n)
      (let ((x (aref da i)) (y (aref db i)))
        (declare (type double-float x y))
        (multiple-value-bind (u v w)
            (cond
              ((> x 4.0d0) (values (* x 0.5d0) (+ y 1.0d0) (- x y)))
              ((> x 2.5d0) (values (+ x y) (* y 0.25d0) (* x 0.5d0)))
              ((> y 2.0d0) (values (- x 0.5d0) (- y 0.5d0) (+ x y)))
              (t           (values (* x 0.25d0) (* y 0.5d0) (+ x 0.125d0))))
          (incf s1 (* u 1.25d0))
          (incf s2 (+ v (* u 0.5d0)))
          (incf s3 (+ w (* v 0.25d0))))))
    (logand #xffffff (+ (fdigest21 s1) (* 3 (fdigest21 s2)) (* 7 (fdigest21 s3))))))

(defun r21-comp-mixed-u64-s64-bits (ua sa u32a)
  (declare (type (simple-array (unsigned-byte 64) (*)) ua)
           (type (simple-array (signed-byte 64) (*)) sa)
           (type (simple-array (unsigned-byte 32) (*)) u32a))
  (let ((acc 0) (hits 0) (n (length ua)))
    (declare (type (unsigned-byte 64) acc) (type fixnum hits n))
    (dotimes (i n)
      (let* ((u (aref ua i))
             (sv (aref sa i))
             (fx (- (the fixnum (aref u32a i)) #x80000000))
             (a1 (logand u sv))
             (a2 (logand u fx))
             (sq (expt (aref u32a i) 2)))
        (declare (type (unsigned-byte 64) u a1 a2 sq)
                 (type (signed-byte 64) sv)
                 (type fixnum fx))
        (when (logtest u sv) (incf hits))
        (when (logtest u fx) (incf hits 2))
        (setf acc (logand #xffffffffffffffff (logxor acc a1 a2 sq)))))
    (logand #xffffff (+ hits (logxor acc (ash acc -32))))))

(declaim (notinline r21-mix-step))
(defun r21-mix-step (x)
  (declare (type fixnum x))
  (logand #x3fffffff (+ (* x 1103515245) 12345)))

(defun r21-comp-i64-6live-cross-call (ua seed)
  (declare (type (simple-array (unsigned-byte 64) (*)) ua)
           (type fixnum seed))
  (let ((n (length ua))
        (s0 (logand #xffffffffffffffff (+ seed #x9e3779b97f4a7c15)))
        (s1 (logand #xffffffffffffffff (+ seed #xbf58476d1ce4e5b9)))
        (s2 (logand #xffffffffffffffff (+ seed #x94d049bb133111eb)))
        (s3 (logand #xffffffffffffffff (+ seed #x517cc1b727220a95))))
    (declare (type fixnum n)
             (type (unsigned-byte 64) s0 s1 s2 s3))
    (dotimes (i n)
      (let* ((u (aref ua i))
             (m (r21-mix-step (logand (+ i seed (logand s0 #xffff)) #xfffff))))
        (declare (type (unsigned-byte 64) u) (type fixnum m))
        (setf s0 (logand #xffffffffffffffff (logxor (+ s0 u) m))
              s1 (logand #xffffffffffffffff (logxor (+ s1 s0) (ash u -7)))
              s2 (logand #xffffffffffffffff (logxor (+ s2 s1) (ash m 5)))
              s3 (logand #xffffffffffffffff (logxor (+ s3 s2) u)))))
    (logand #xffffff (logxor s0 s1 s2 s3 (ash s0 -32) (ash s3 -32)))))

(defun r21-comp-branch-narrow (xa ya)
  (declare (type (simple-array fixnum (*)) xa ya))
  (let ((acc 0) (n (length xa)))
    (declare (type fixnum acc n))
    (labels ((step-fn (x y)
               (declare (type fixnum x y))
               (if (and (>= x 0) (< x 4096) (<= 0 y) (< y 4096))
                   (let ((p (* x y))
                         (sh (ash x 16))
                         (cu (expt (logand x 1023) 3))
                         (sq (isqrt x)))
                     (logand #xffffff (+ p sh cu sq)))
                   0)))
      (dotimes (i n acc)
        (setf acc (logand #xffffff (+ acc (step-fn (aref xa i) (aref ya i)))))))))

(defun r21-comp-sqrt-f32-fx (f32a u32a)
  (declare (type (simple-array single-float (*)) f32a)
           (type (simple-array (unsigned-byte 32) (*)) u32a))
  (let ((acc 0.0f0) (n (length f32a)))
    (declare (type single-float acc) (type fixnum n))
    (dotimes (i n)
      (let ((s1 (sqrt (aref u32a i)))
            (s2 (sqrt (aref f32a i)))
            (s3 (sin (the (integer 0 255) i)))
            (s4 (cos (the (integer 0 255) i))))
        (incf acc (+ (the single-float s1)
                     (the single-float s2)
                     (the single-float s3)
                     (the single-float s4)))))
    (fdigest21 acc)))

(defun r21-comp-type-preds (objs)
  (declare (type simple-vector objs))
  (let ((acc 0) (n (length objs)))
    (declare (type fixnum acc n))
    (dotimes (r 8)
      (dotimes (i n)
        (let ((x (svref objs i)))
          (when (realp x) (incf acc 1))
          (when (complexp x) (incf acc 2))
          (when (rationalp x) (incf acc 4))
          (when (simple-string-p x) (incf acc 8))
          (when (simple-bit-vector-p x) (incf acc 16))
          (when (vectorp x) (incf acc 32))
          (when (arrayp x) (incf acc 64)))))
    (logand #xffffff acc)))

(defstruct (r21-boa-pt (:constructor make-r21-boa-pt (x y)))
  (x 0.0d0 :type double-float)
  (y 0.0d0 :type double-float))

(declaim (inline r21-inline-with-flet))
(defun r21-inline-with-flet (x y)
  (declare (type double-float x y))
  (flet ((sq (v) (declare (type double-float v)) (* v v)))
    (+ (sq (+ x 0.25d0)) (sq (- y 0.25d0)))))

(defun r21-comp-boa-inline-flet (da db bias)
  (declare (type (simple-array double-float (*)) da db)
           (type double-float bias))
  (let ((acc 0.0d0) (n (length da)))
    (declare (type double-float acc) (type fixnum n))
    (flet ((adj (x &optional (scale (+ bias 0.5d0)))
             (declare (type double-float x scale))
             (+ (* x scale) 0.125d0)))
      (dotimes (i n)
        (let* ((x (aref da i)) (y (aref db i))
               (p (make-r21-boa-pt x y))
               (v1 (r21-inline-with-flet (r21-boa-pt-x p) (r21-boa-pt-y p)))
               (v2 (if (zerop (logand i 1)) (adj x) (adj x 0.75d0))))
          (declare (type double-float x y v1 v2) (type r21-boa-pt p))
          (incf acc (+ v1 v2)))))
    (fdigest21 acc)))

(defun r21-sum-opt-tco (da n &optional (i 0) (acc 0.0d0))
  (declare (type (simple-array double-float (*)) da)
           (type fixnum n i)
           (type double-float acc))
  (if (>= i n)
      acc
      (r21-sum-opt-tco da n (1+ i) (+ acc (* (aref da i) 0.5d0)))))

(defun r21-comp-tco-opt-and-local-infer (da db)
  (declare (type (simple-array double-float (*)) da db))
  (let ((acc (r21-sum-opt-tco da (length da)))
        (n (length da)))
    (declare (type double-float acc) (type fixnum n))
    (labels ((iter-poly (x y k)
               (if (<= k 0)
                   (+ (* x x) (* y y) (- x y))
                   (iter-poly (+ (* x 0.75d0) (* y 0.25d0))
                              (- (* y 0.75d0) (* x 0.25d0))
                              (1- k)))))
      (dotimes (i n)
        (incf acc (the double-float (iter-poly (aref da i) (aref db i) 6)))))
    (fdigest21 acc)))

(defun r21-comp-arr2-rma-u31-dx (m2 u31v u31m seed)
  (declare (type (array double-float (* *)) m2)
           (type (array (unsigned-byte 31) (*)) u31v)
           (type (simple-array (unsigned-byte 31) (* *)) u31m)
           (type fixnum seed))
  (let ((facc 0.0d0) (iacc 0) (tot (array-total-size m2)))
    (declare (type double-float facc) (type fixnum iacc tot))
    (dotimes (i tot)
      (let ((v (+ (row-major-aref m2 i) 0.125d0)))
        (declare (type double-float v))
        (setf (row-major-aref m2 i) (- v 0.125d0))
        (incf facc v)))
    (dotimes (i 16)
      (dotimes (j 16)
        (let ((a (aref u31v (+ (* i 16) j)))
              (b (aref u31m i j)))
          (declare (type (unsigned-byte 31) a b))
          (setf (aref u31m i j) (logand #x7fffffff (+ b 1)))
          (setf iacc (logand #xffffff (+ iacc a b))))))
    (dotimes (k 64)
      (let ((buf (make-array 8 :element-type 'double-float :initial-element 0.0d0))
            (tmp (list k (+ k 1) (+ k 2) (+ k seed))))
        (declare (dynamic-extent buf tmp)
                 (type (simple-array double-float (8)) buf))
        (dotimes (j 8)
          (setf (aref buf j) (+ (float (+ k j) 1d0) 0.5d0)))
        (dotimes (j 8)
          (incf facc (aref buf j)))
        (dolist (x tmp)
          (setf iacc (logand #xffffff (+ iacc (the fixnum x)))))))
    (logand #xffffff (+ iacc (fdigest21 facc)))))

(let* ((da (let ((v (make-array 256 :element-type 'double-float)))
             (dotimes (i 256 v) (setf (aref v i) (+ 1.0d0 (* (mod i 29) 0.25d0))))))
       (db (let ((v (make-array 256 :element-type 'double-float)))
             (dotimes (i 256 v) (setf (aref v i) (+ 0.5d0 (* (mod (+ i 7) 23) 0.25d0))))))
       (f32a (let ((v (make-array 256 :element-type 'single-float)))
               (dotimes (i 256 v) (setf (aref v i) (+ 0.5f0 (* i 0.25f0))))))
       (ua (let ((v (make-array 256 :element-type '(unsigned-byte 64))))
             (dotimes (i 256 v) (setf (aref v i) (+ (ash (+ i 1) 33) (* i #x9e3779b9) 17)))))
       (sa (let ((v (make-array 256 :element-type '(signed-byte 64))))
             (dotimes (i 256 v) (setf (aref v i) (- (* i #x1234567) #x40000000)))))
       (fxa (let ((v (make-array 256 :element-type 'fixnum)))
              (dotimes (i 256 v) (setf (aref v i) (if (zerop (mod i 11)) -5 (mod (* i 97) 4096))))))
       (fya (let ((v (make-array 256 :element-type 'fixnum)))
              (dotimes (i 256 v) (setf (aref v i) (mod (* (+ i 3) 131) 4096)))))
       (u32a (let ((v (make-array 256 :element-type '(unsigned-byte 32))))
               (dotimes (i 256 v) (setf (aref v i) (+ #x10000000 (* i #x12345))))))
       (ca (let ((v (make-array 128 :element-type '(complex double-float))))
             (dotimes (i 128 v) (setf (aref v i) (complex (+ 0.5d0 (* (mod i 13) 0.125d0))
                                                          (- (* (mod i 7) 0.25d0) 0.5d0))))))
       (cb (let ((v (make-array 128 :element-type '(complex double-float))))
             (dotimes (i 128 v) (setf (aref v i) (complex (+ 0.25d0 (* (mod i 11) 0.125d0))
                                                          (+ 0.125d0 (* (mod i 5) 0.125d0)))))))
       (c64a (let ((v (make-array 128 :element-type '(complex single-float))))
               (dotimes (i 128 v) (setf (aref v i) (complex (+ 0.5f0 (* (mod i 13) 0.125f0))
                                                            (- (* (mod i 7) 0.25f0) 0.5f0))))))
       (objs (let ((samples (vector 42 1.5d0 2.5f0 3/4 #C(1.0d0 2.0d0) "abc" #*10110 #(1 2)
                                    #2A((1 2) (3 4)) 'sym '(1 . 2)))
                   (v (make-array 64)))
               (dotimes (i 64 v) (setf (svref v i) (svref samples (mod i 11))))))
       (m2 (make-array '(16 16) :element-type 'double-float :adjustable t :initial-element 1.25d0))
       (u31v (make-array 256 :element-type '(unsigned-byte 31) :adjustable t :initial-element 7))
       (u31m (make-array '(16 16) :element-type '(unsigned-byte 31) :initial-element 11))
       (c64-fn nil))

  ;; 1. defstruct :c64 ctor compile-time crash + :c128 ctor non-inlining
  (row21 "comp21/defstruct-c64-ctor-check-slot-type-crash" 60
    (unless c64-fn
      (setq c64-fn
            (compile nil
              '(lambda (c64a c128a seed)
                 (declare (type (simple-array (complex single-float) (*)) c64a)
                          (type (simple-array (complex double-float) (*)) c128a)
                          (type fixnum seed))
                 (let ((acc 0.0d0) (n (length c64a)))
                   (declare (type double-float acc) (type fixnum n))
                   (dotimes (i n)
                     (let ((b1 (make-r21-c64-box :z (aref c64a i) :k (+ i seed)))
                           (b2 (make-r21-c128-box :z (aref c128a i) :k (- i seed))))
                       (declare (type r21-c64-box b1) (type r21-c128-box b2))
                       (incf acc (+ (float (realpart (r21-c64-box-z b1)) 1d0)
                                    (realpart (r21-c128-box-z b2))
                                    (imagpart (r21-c128-box-z b2))
                                    (* 0.001d0 (+ (r21-c64-box-k b1) (r21-c128-box-k b2)))))))
                   (fdigest21 acc))))))
    (funcall c64-fn c64a ca s))

  ;; 2. tail-call-sym blocks builtin specialization
  (row21 "comp21/tail-call-sym-blocks-builtin-specialization" 50
    (r21-comp-tail-spec da ua fxa))

  ;; 3. complex phi return and nested loop boxing
  (row21 "comp21/complex-phi-return-and-nested-loop-boxing" 80
    (r21-comp-cpx-phi-nested ca cb c64a))

  ;; 4. mv-bind across 3+ way cond no value forwarding
  (row21 "comp21/mv-bind-cond-3way-values-no-forward" 120
    (r21-comp-mv-cond3 da db))

  ;; 5. mixed u64/s64 logand/logtest and u32 expt 2
  (row21 "comp21/u64-s64-mixed-logand-logtest-and-u32-expt2" 120
    (r21-comp-mixed-u64-s64-bits ua sa u32a))

  ;; 6. unboxed i64 regalloc cross-call 1-reg spill
  (row21 "comp21/unboxed-i64-regalloc-cross-call-1reg-spill" 80
    (r21-comp-i64-6live-cross-call ua s))

  ;; 7. branch range narrowing misses >= 0, LHS const, params
  (row21 "comp21/branch-range-narrowing-params-ge0-and-lhs-const" 80
    (r21-comp-branch-narrow fxa fya))

  ;; 8. sqrt nonneg fixnum, unannotated f32 sqrt, fixnum sin/cos
  (row21 "comp21/sqrt-nonneg-fixnum-and-unannotated-f32-and-fixnum-trig" 40
    (r21-comp-sqrt-f32-fx f32a u32a))

  ;; 9. non-inlined CL type predicates
  (row21 "comp21/non-inlined-cl-type-predicates" 120
    (r21-comp-type-preds objs))

  ;; 10. BOA defstruct typed slots, inline-with-flet, local optional expr default
  (row21 "comp21/defstruct-boa-typed-slots-and-inline-with-flet" 120
    (r21-comp-boa-inline-flet da db (+ 0.5d0 (* s 0.01d0))))

  ;; 11. self-TCO with &optional and unannotated local scalar type inference
  (row21 "comp21/self-tco-optional-and-local-scalar-type-infer" 60
    (r21-comp-tco-opt-and-local-infer da db))

  ;; 12. arr2 row-major-aref, u31 arrays, and dynamic-extent stack array/list
  (row21 "comp21/arr2-row-major-u31-and-dx-stack-array-list" 40
    (r21-comp-arr2-rma-u31-dx m2 u31v u31m s)))

;;; ============================================================================
;;; 2. GC21 — GC, Trampolines, Unwind & OS Time (5 rows)
;;; ============================================================================

(defvar *r21-uwp-cnt* 0)
(defun r21-throw-72-nested (depth vals)
  (declare (type fixnum depth))
  (if (<= depth 0)
      (throw 'r21-mv72 (values-list vals))
      (unwind-protect
           (r21-throw-72-nested (1- depth) vals)
        (incf *r21-uwp-cnt*))))

(defvar *r21-sp* 0)
(defun r21-deep-gc-leaf (depth a b c d)
  (declare (type fixnum depth))
  (if (<= depth 0)
      (let ((acc 0))
        (dotimes (j 120000)
          (let ((p (cons j (cons (+ j 1) nil))))
            (incf acc (car p))))
        (logand #xffffff (+ acc *r21-sp* (car a) (car b) (car c) (car d))))
      (let ((*r21-sp* (+ *r21-sp* 1)))
        (catch 'r21-never
          (let ((r (r21-deep-gc-leaf (1- depth) a b c d)))
            (logand #xffffff (+ r (car a))))))))

(let ((ht (make-hash-table :test #'eq :size 2048))
      (keys (make-array 2048))
      (alpha (code-char #x03b1))
      (vals60 (loop for i from 1 to 60 collect i))
      (perm (make-array 65536))
      (summer-ut 3929000000)
      (winter-ut 3914000000))
  (dotimes (i 2048)
    (let ((sym (make-symbol "K")))
      (setf (svref keys i) sym
            (gethash sym ht) (+ i 1))))
  (dotimes (i 65536)
    (setf (svref perm i)
          (vector i (cons i (cons (+ i 1) nil))
                  (if (> i 0) (svref perm (1- i)) nil)
                  (+ i 7))))

  ;; 13. nursery base-string widen bumps GC epoch -> forces full eq HT rehash
  (row21 "gc21/widen-nursery-bstring-bumps-epoch-rehashes-eq-ht" 200
    (let* ((st (make-string 32 :initial-element #\a))
           (box (cons st s)))
      (setf (char (car box) (logand s 31)) alpha)
      (let ((k (svref keys (logand (* s 37) 2047))))
        (logand #xffffff (+ (char-code (char (car box) (logand s 31)))
                            (gethash k ht))))))

  ;; 14. throw 60 values across 12 nested unwind-protect forms
  (row21 "gc21/throw-60-values-across-nested-uwp-slow-enter-lisp" 500
    (setf *r21-uwp-cnt* s)
    (let ((res (multiple-value-list
                (catch 'r21-mv72 (r21-throw-72-nested 12 vals60)))))
      (logand #xffffff (+ *r21-uwp-cnt* (length res) (first res) (nth 59 res)))))

  ;; 15. medium-lived ring churn triggering full GC over live 8MB old pointer graph
  (row21 "gc21/medium-lived-ring-churn-full-gc-over-live-old-ptr-graph" 3
    (let ((ring (make-array 32 :initial-element nil))
          (sum 0))
      (dotimes (step 80)
        (let ((batch (make-array 256)))
          (dotimes (j 256)
            (setf (svref batch j) (make-array 64 :initial-element (+ step j s))))
          (setf (svref ring (logand step 31)) batch))
        (dotimes (e 8000)
          (let ((c (cons e step)))
            (incf sum (car c))))
        (let ((b (svref ring (logand (+ step 17) 31))))
          (when b (incf sum (svref (svref b 0) 0)))))
      (incf sum (car (svref (svref perm (logand (* s 997) 65535)) 1)))
      (logand #xffffff sum)))

  ;; 16. decode/encode-universal-time with default local timezone
  (row21 "gc21/decode-encode-universal-time-local-tz-tzset-mktime" 600
    (let ((u1 (+ summer-ut (* s 3661)))
          (u2 (+ winter-ut (* s 3661))))
      (multiple-value-bind (s1 m1 h1 d1 mo1 y1 dow1) (decode-universal-time u1)
        (multiple-value-bind (s2 m2 h2 d2 mo2 y2 dow2) (decode-universal-time u2)
          (let ((e1 (encode-universal-time s1 m1 h1 d1 mo1 y1))
                (e2 (encode-universal-time s2 m2 h2 d2 mo2 y2)))
            (logand #xffffff (+ dow1 dow2 (logand #xffff e1) (logand #xffff e2))))))))

  ;; 17. deep 400-frame catch + dynamic bind stack during minor GC
  (row21 "gc21/deep-400-catch-bind-stack-minor-gc-root-scan" 4
    (r21-deep-gc-leaf 400 (cons s 1) (cons (+ s 1) 2) (cons (+ s 2) 3) (cons (+ s 3) 4))))

;;; ============================================================================
;;; 3. NUM21 — Numerics, Bignums, Ratios, Floats & Complex (19 rows)
;;; ============================================================================

(let ((sub-d-vec (coerce (loop for i below 64 collect
                               (/ (+ (ash 1 200) (* i 17) 3) (+ (ash 1 1240) (* i 2) 7)))
                         'vector))
      (sub-s-vec (coerce (loop for i below 64 collect
                               (/ (+ (ash 1 100) (* i 13) 5) (+ (ash 1 235) (* i 2) 9)))
                         'vector))
      (uf-d-vec  (coerce (loop for i below 64 collect
                               (/ (+ (ash 1 200) (* i 11) 1) (+ (ash 1 2200) (* i 2) 13)))
                         'vector))
      (b72 (+ (ash 1 4600) (ash #x9e3779b97f4a7c15 2300) #x123456789abcdef1))
      (b2  (+ (ash 1 110) #xfedcba9876543211))
      (d64 (+ (ash 1 63) 17))
      (d48 (+ (ash 1 46) 1000003))
      (b640 (+ (ash 1 40940) (ash #x9e3779b97f4a7c15 20480) #x123456789abcdef1))
      (b300 (+ (ash 1 19180) (ash #xbf58476d1ce4e5b9 9600) #xfedcba9876543211))
      (b64a (+ (ash 1 4090) (ash #x9e3779b97f4a7c15 2000) #x123456789abcdef1))
      (b64b (+ (ash 1 4088) (ash #xbf58476d1ce4e5b9 1900) #xfedcba9876543211))
      (neg-b64 (- (+ (ash 1 4090) (ash #x9e3779b97f4a7c15 2000) #x123456789abcdef1)))
      (neg-sh-vec (coerce (loop for i below 8 collect
                                (- (ash (+ #x1234567 (* i 17) 1) 4096)))
                          'vector))
      (b600-mid  (+ (ash 1 38380) (ash #x9e3779b97f4a7c15 19000) #x123456789abcdef1))
      (b600-ones (1- (ash 1 (* 600 64))))
      (b600-pow2 (ash 1 (* 599 64)))
      (r96-a (/ (+ (truncate (* 13 (ash 1 6100)) 10) 7) (+ (ash 1 6100) 1)))
      (r96-b (/ (+ (truncate (* 17 (ash 1 6100)) 10) 11) (+ (ash 1 6100) 3)))
      (df-a (coerce (loop for i below 8 collect (+ 1.3d0 (* (- i 4) 1.0d-14))) 'vector))
      (df-b (coerce (loop for i below 8 collect (+ 1.7d0 (* (- i 4) 1.0d-14))) 'vector))
      (sf-a (coerce (loop for i below 8 collect (+ 1.3f0 (* (- i 4) 1.0f-6))) 'vector))
      (big-df (scale-float 1.0d0 56))
      (big-sf (scale-float 1.0f0 28))
      (bn70 (+ (ash 1 70) 12345))
      (base-bigfx #x50000000)
      (log-list (loop for i from 1 to 32 collect (ash (+ i 17) 3)))
      (fx-list  (loop for i from 1 to 32 collect (+ i 10)))
      (rat-list (loop for i from 1 to 16 collect (/ (+ i 1) 7)))
      (sub-list (loop for i from 1 to 32 collect (+ i 100)))
      (hof-num  (vector #'1- #'* #'- #'= #'<)))

  ;; 18. subnormal & underflow bignum ratio -> float
  (row21 "num21/float-subnormal-and-underflow-bignum-ratio-slow-shift" 400
    (let* ((d1 (handler-case (float (svref sub-d-vec s) 1.0d0) (floating-point-underflow () 0.0d0)))
           (s1 (handler-case (float (svref sub-s-vec s) 1.0f0) (floating-point-underflow () 0.0f0)))
           (u1 (handler-case (float (svref uf-d-vec s) 1.0d0) (floating-point-underflow () 0.0d0))))
      (logand #xffffff (+ (if (zerop d1) 0 (fdigest21 (scale-float d1 200)))
                          (* 3 (if (zerop s1) 0 (fdigest21 (float s1 1.0d0))))
                          (if (zerop u1) 7 0)))))

  ;; 19. >64-limb bignum mod/rem by 1-limb divisor + 2-limb/48-bit divmod
  (row21 "num21/bignum-mod-rem-gt64-limbs-by-1limb-divisor-malloc" 1200
    (let* ((a (+ b72 s))
           (m1 (mod a (+ 1000000007 s)))
           (r1 (rem (- a) (+ 1000000009 s)))
           (m2 (mod a (+ d64 s))))
      (multiple-value-bind (q2 r2) (floor (+ b2 s) (+ d48 s))
        (logand #xffffff (+ m1 (logand #xffff r1) (fold21 m2) (fold21 q2) (logand #xffff r2))))))

  ;; 20. unbalanced 640x300 bignum multiply skipping Karatsuba
  (row21 "num21/bignum-unbalanced-640x300-mul-skips-karatsuba" 8
    (let ((p (* (+ b640 s) (+ b300 (* s 3)))))
      (fold21 p)))

  ;; 21. positive bignum logxor & asym logior/logand with negative fixnum
  (row21 "num21/bignum-pos-logxor-and-asym-logior-logand-neg-fixnum" 1200
    (let* ((x1 (logxor (+ b64a s) b64b))
           (x2 (logior b64a (+ #x5a5a s)))
           (x3 (logand (+ b64a s) (- -256 s)))
           (x4 (logxor b64b (+ #x12345 s))))
      (logand #xffffff (+ (fold21 x1) (fold21 x2) (fold21 x3) (fold21 x4)))))

  ;; 22. negative bignum pos=0 dpb/deposit-field/ldb/mask-field & trailing-zero logbitp
  (row21 "num21/bignum-neg-low-dpb-deposit-ldb-and-trailing-zero-logbitp" 1000
    (let* ((d1 (dpb (+ #xabcd s) (byte 16 0) neg-b64))
           (d2 (deposit-field (+ #x123456 s) (byte 32 0) neg-b64))
           (l1 (ldb (byte 128 0) (- neg-b64 s)))
           (m1 (mask-field (byte 64 0) (- neg-b64 s)))
           (ns (svref neg-sh-vec (logand s 7)))
           (b1 (if (logbitp (+ 4096 (logand s 15)) ns) 1 0))
           (b2 (if (logbitp (+ 4100 (logand s 7)) ns) 2 0)))
      (logand #xffffff (+ (fold21 d1) (fold21 d2) (fold21 l1) (fold21 m1) b1 b2))))

  ;; 23. >512-limb fixnum - bignum and full carry/borrow add/sub
  (row21 "num21/bignum-fixnum-sub-and-carry-add-gt512-limbs-malloc" 600
    (let* ((k (+ s 1))
           (v1 (- k b600-mid))
           (v2 (+ b600-ones k))
           (v3 (- b600-pow2 k)))
      (logand #xffffff (+ (fold21 v1) (fold21 v2) (fold21 v3)))))

  ;; 24. >64-limb bignum ratio vs close non-pow2 float comparison
  (row21 "num21/bignum-ratio-vs-close-float-cmp-gt64-limbs-malloc" 1200
    (let* ((idx (logand s 7))
           (fa (svref df-a idx))
           (fb (svref df-b idx))
           (fs (svref sf-a idx)))
      (+ (if (< r96-a fa) 1 0)
         (if (> r96-a fa) 2 0)
         (if (<= r96-b fb) 4 0)
         (if (= r96-a fa) 8 0)
         (if (< fs r96-a) 16 0))))

  ;; 25. fround/ffloor/ftruncate const ratio banker's rounding & exact quotient bug
  (row21 "num21/fround-ffloor-ftruncate-const-ratio-bug" 8000
    (let* ((j (logand s 7))
           (df (+ 1.5d0 (* j 3.0d0)))
           (sf (+ 1.0f0 (* j 1.0f0))))
      (multiple-value-bind (q1 r1) (fround df 3/5)
        (declare (ignore r1))
        (multiple-value-bind (q2 r2) (ffloor sf 1/5)
          (declare (ignore r2))
          (multiple-value-bind (q3 r3) (ftruncate sf 1/5)
            (declare (ignore r3))
            (logand #xffffff (+ (truncate q1) (* 7 (truncate q2)) (* 13 (truncate q3)))))))))

  ;; 26. 9-arg /= on fixnums and 5-arg /= on ratios & complexes
  (row21 "num21/multi-arg-neq-9arg-fixnum-and-5arg-ratio-complex" 800
    (let* ((r1 (/ (+ s 1) 7)) (r2 (/ (+ s 2) 7)) (r3 (/ (+ s 3) 7))
           (r4 (/ (+ s 4) 7)) (r5 (/ (+ s 5) 7))
           (z1 (complex s 1)) (z2 (complex s 2)) (z3 (complex s 3)) (z4 (complex s 4))
           (c1 (/= s (+ s 1) (+ s 2) (+ s 3) (+ s 4) (+ s 5) (+ s 6) (+ s 7) (+ s 8)))
           (c2 (/= r1 r2 r3 r4 r5))
           (c3 (/= z1 z2 z3 z4)))
      (logand #xffffff (+ (if c1 1 0) (if c2 2 0) (if c3 4 0)))))

  ;; 27. float large-quotient floor/ffloor/mod/rem
  (row21 "num21/float-large-quotient-floor-ffloor-mod-rem" 8000
    (let* ((xd (+ big-df (* s 16.0d0)))
           (xs (+ big-sf (* s 16.0f0)))
           (yd (if (evenp s) 2.0d0 4.0d0))
           (ys (if (evenp s) 2.0f0 4.0f0)))
      (multiple-value-bind (q1 r1) (floor xd yd)
        (multiple-value-bind (q2 r2) (floor xs ys)
          (multiple-value-bind (q3 r3) (ffloor xs ys)
            (let ((m1 (mod xd yd)) (m2 (rem xd yd)) (m3 (mod xs ys)))
              (logand #xffffff (+ (fold21 q1) (truncate r1)
                                  (logand q2 #xffff) (truncate r2)
                                  (logand (truncate q3) #xffff) (truncate r3)
                                  (truncate m1) (truncate m2) (truncate m3)))))))))

  ;; 28. 1-arg & 2-arg ratio floor/ceiling/round
  (row21 "num21/int-round-1arg-2arg-ratio-floor-ceiling-round" 800
    (let ((r (/ (+ (* s 5) 17) 7)))
      (multiple-value-bind (q1 r1) (floor r)
        (multiple-value-bind (q2 r2) (ceiling r)
          (multiple-value-bind (q3 r3) (round r)
            (multiple-value-bind (q4 r4) (round r 3)
              (multiple-value-bind (q5 r5) (floor r 3)
                (declare (ignore r1 r2 r3 r4 r5))
                (logand #xffffff (+ q1 (* 3 q2) (* 5 q3) (* 7 q4) (* 11 q5))))))))))

  ;; 29. expt negative fixnum power & complex-dfloat to int power > 1024
  (row21 "num21/expt-neg-fixnum-pow-and-complex-int-pow-gt1024" 800
    (let* ((e1 (expt (+ s 3) (- (+ 2 (logand s 7)))))
           (z (complex (+ 1.0001d0 (* s 1.0d-6)) 0.0001d0))
           (e2 (expt z (+ 1100 s))))
      (logand #xffffff (+ (fold21 (denominator e1)) (fdigest21 (realpart e2))))))

  ;; 30. complex mixed c64+dfloat, c128+ratio, zero-part scale, negate
  (row21 "num21/complex-mixed-c64-dfloat-ratio-zero-scale-and-neg" 800
    (let* ((z64 (complex (+ 1.5f0 (* s 0.05f0)) 0.75f0))
           (z128 (complex (+ 1.25d0 (* s 0.05d0)) 0.5d0))
           (z0 (complex 0.0d0 (+ 1.25d0 (* s 0.05d0))))
           (r (/ (+ s 1) 7))
           (a1 (+ z64 (+ 1.25d0 (* s 0.1d0))))
           (a2 (- (+ 2.5d0 (* s 0.1d0)) z64))
           (a3 (* z64 (+ 1.5d0 (* s 0.1d0))))
           (a4 (+ z128 r))
           (a5 (* z128 r))
           (a6 (/ z128 r))
           (a7 (* z0 (+ 2.5d0 (* s 0.1d0))))
           (a8 (- z128)))
      (logand #xffffff (+ (fdigest21 (realpart a1)) (fdigest21 (realpart a2))
                          (fdigest21 (realpart a3)) (fdigest21 (realpart a4))
                          (fdigest21 (realpart a5)) (fdigest21 (realpart a6))
                          (fdigest21 (imagpart a7)) (fdigest21 (realpart a8))))))

  ;; 31. rem/mod on (ratio, fixnum) and (fixnum, ratio)
  (row21 "num21/rem-mod-ratio-fixnum-and-fixnum-ratio" 800
    (let* ((r (/ (+ s 100) 7))
           (m1 (mod r 5))
           (m2 (rem r 3))
           (m3 (mod (+ s 10) 3/7))
           (m4 (rem (+ s 10) 5/11)))
      (logand #xffffff (+ (numerator m1) (* 3 (numerator m2))
                          (* 5 (numerator m3)) (* 7 (numerator m4))))))

  ;; 32. apply n-ary logior/logxor/logeqv/logand
  (row21 "num21/apply-nary-logops-logior-logxor-logeqv-logand" 600
    (setf (car log-list) (+ s 17))
    (let ((l1 (apply #'logior log-list))
          (l2 (apply #'logxor log-list))
          (l3 (apply #'logeqv log-list))
          (l4 (apply #'logand log-list)))
      (logand #xffffff (+ (logand l1 #xff) (* 3 (logand l2 #xff))
                          (* 5 (logand l3 #xff)) (* 7 (logand l4 #xff))))))

  ;; 33. fround/ffloor/fceiling/ftruncate on fixnum/ratio/bignum
  (row21 "num21/fround-ffloor-fceiling-ftruncate-fixnum-ratio-bignum" 800
    (let ((r (/ (+ (* s 5) 17) 7)))
      (multiple-value-bind (q1 r1) (ffloor (+ s 100) 7)
        (multiple-value-bind (q2 r2) (fround r)
          (multiple-value-bind (q3 r3) (fceiling r 3)
            (multiple-value-bind (q4 r4) (ftruncate (+ s 50) 3/5)
              (multiple-value-bind (q5 r5) (fceiling (+ bn70 s))
                (declare (ignore r1 r2 r3 r4 r5))
                (logand #xffffff (+ (truncate q1) (truncate q2)
                                    (truncate q3) (truncate q4) (fdigest21 q5))))))))))

  ;; 34. large fixnum ratio (> 2^30) floor/round/mod/<
  (row21 "num21/large-fixnum-ratio-gt2p30-div-round-mod-cmp" 800
    (let* ((r1 (/ (+ base-bigfx (* s 3)) (+ base-bigfx 7)))
           (r2 (/ (+ base-bigfx (* s 5) 11) (+ base-bigfx 13))))
      (multiple-value-bind (q1 rem1) (floor r1 r2)
        (multiple-value-bind (q2 rem2) (round r1 r2)
          (let ((lt (if (< r1 r2) 1 0))
                (m (mod r1 r2)))
            (declare (ignore rem1 rem2))
            (logand #xffffff (+ q1 (* 3 q2) (* 5 lt) (fold21 (numerator m)))))))))

  ;; 35. trig, inv-trig, atan2, cis on fixnums and ratios
  (row21 "num21/trig-inv-trig-atan2-cis-on-fixnums-and-ratios" 600
    (let* ((r (/ (+ s 1) 70))
           (v1 (sin (+ s 1)))
           (v2 (cos r))
           (v3 (tan r))
           (v4 (asin r))
           (v5 (atan (+ s 1) (+ s 3)))
           (v6 (atan r 3/5))
           (v7 (cis (+ s 1)))
           (v8 (sinh r)))
      (logand #xffffff (truncate (* (+ v1 v2 v3 v4 v5 v6 (realpart v7) v8) 1000.0f0)))))

  ;; 36. HOF funcall & apply on 1-, *, -, +, =, <
  (row21 "num21/hof-funcall-apply-1minus-mul-sub-add-eq-lt" 600
    (setf (car fx-list) (+ s 1)
          (car rat-list) (/ (+ s 1) 7)
          (car sub-list) (+ s 100))
    (let ((f1- (svref hof-num 0))
          (fmul (svref hof-num 1))
          (fsub (svref hof-num 2))
          (feq (svref hof-num 3))
          (flt (svref hof-num 4)))
      (let ((a (funcall f1- (+ s 10)))
            (b (funcall fmul (+ s 3) (+ s 5)))
            (c (funcall fsub (+ s 20) s))
            (g (if (funcall feq (+ s 3) (+ s 3)) 1 0))
            (h (if (funcall flt (+ 1.5d0 s) (+ 2.5d0 s)) 2 0))
            (v1 (apply #'+ fx-list))
            (v2 (apply #'- sub-list))
            (v3 (apply #'+ rat-list))
            (v4 (apply #'* (nthcdr 24 fx-list))))
        (logand #xffffff (+ a b c g h v1 v2 (fold21 (numerator v3)) (fold21 v4)))))))

;;; ============================================================================
;;; 4. ARR21 & STR21 — Arrays, Strings & Characters (12 rows)
;;; ============================================================================

(let* ((fp-s (make-array 10 :element-type 'base-char :fill-pointer 4 :initial-contents "1234567890"))
       (base10 (make-array 10 :element-type 'base-char :initial-contents "9876543210"))
       (d0-s (make-array 3 :element-type 'base-char :displaced-to base10 :displaced-index-offset 0))
       (fp20 (make-array 20 :element-type 'base-char :fill-pointer 5 :initial-contents "13579246801357924680"))
       (sbv1 (make-array 8192 :element-type 'bit :initial-element 0))
       (sbv-out (make-array 8192 :element-type 'bit :initial-element 0))
       (adj1 (make-array 8192 :element-type 'bit :adjustable t :initial-element 0))
       (fp1  (make-array 8192 :element-type 'bit :fill-pointer 4096 :initial-element 0))
       (f64-bg (make-array 512 :element-type 'double-float :initial-element 1.5d0))
       (u32-bg (make-array 512 :element-type '(unsigned-byte 32) :initial-element 7))
       (d1-adj (make-array 200 :element-type 'double-float :adjustable t :displaced-to f64-bg :displaced-index-offset 16))
       (d2-adj (make-array '(12 16) :element-type '(unsigned-byte 32) :adjustable t :displaced-to u32-bg :displaced-index-offset 8))
       (fpv-adj (make-array 32 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 16 :initial-element 3))
       (m2-na (make-array '(8 8) :element-type '(unsigned-byte 16) :initial-element 1))
       (rows8 (loop repeat 8 collect (loop for j below 8 collect (+ j 1))))
       (ets (vector '(unsigned-byte 16) '(signed-byte 32) 'double-float))
       (tgts (vector (make-array 64 :element-type '(unsigned-byte 16) :initial-element 3)
                     (make-array 64 :element-type '(signed-byte 32) :initial-element -2)
                     (make-array 64 :element-type 'double-float :initial-element 1.25d0)))
       (ic-lists (vector (loop for i below 32 collect i)
                         (loop for i below 32 collect (- i 16))
                         (loop for i below 32 collect (float i 1d0))))
       (f64-rows (loop repeat 4 collect (loop for j below 8 collect (float j 1d0))))
       (a3-u15 (make-array '(4 4 4) :element-type '(unsigned-byte 15) :initial-element 0))
       (a3-u7  (make-array '(4 4 4) :element-type '(unsigned-byte 7) :initial-element 0))
       (bg-u32 (make-array 128 :element-type '(unsigned-byte 32) :initial-element 1))
       (d3-u32 (make-array '(4 4 4) :element-type '(unsigned-byte 32) :displaced-to bg-u32 :displaced-index-offset 17))
       (a3-s64 (make-array '(4 4 4) :element-type '(signed-byte 64) :initial-element 0))
       (a3-c128 (make-array '(4 4 4) :element-type '(complex double-float) :initial-element #C(0.0d0 0.0d0)))
       (big-s64 #x5000000000000000)
       (u7-fp  (make-array 64 :element-type '(unsigned-byte 7) :adjustable t :fill-pointer 0))
       (u15-fp (make-array 64 :element-type '(unsigned-byte 15) :adjustable t :fill-pointer 0))
       (s64-fp (make-array 64 :element-type '(signed-byte 64) :adjustable t :fill-pointer 0))
       (u32-bg2 (make-array 256 :element-type '(unsigned-byte 32) :initial-element 0))
       (d1-u32 (make-array 128 :element-type '(unsigned-byte 32) :displaced-to u32-bg2 :displaced-index-offset 16))
       (d2-vpe (make-array 64 :element-type '(unsigned-byte 32) :adjustable t :fill-pointer 0
                           :displaced-to d1-u32 :displaced-index-offset 8))
       (b7 (make-array '(2 2 2 2 2 2 2) :element-type 'bit :initial-element 0))
       (bg-b (make-array 256 :element-type 'bit :initial-element 0))
       (d2-b (make-array '(8 8) :element-type 'bit :displaced-to bg-b :displaced-index-offset 13))
       (d3-b (make-array '(4 4 4) :element-type 'bit :displaced-to bg-b :displaced-index-offset 29))
       (hof-bit (vector #'bit (lambda (v a i &optional (j nil jp) (k nil kp))
                                (cond (kp (setf (bit a i j k) v))
                                      (jp (setf (bit a i j) v))
                                      (t  (setf (bit a i) v))))))
       (b-u1 (concatenate 'string "x" (make-string 250 :element-type 'base-char :initial-element #\a) "mzzz"))
       (b-u2 (concatenate 'string "xx" (make-string 250 :element-type 'base-char :initial-element #\a) "nzzz"))
       (base-lat1 (concatenate 'string (string (code-char #x00e9))
                               (make-string 240 :element-type 'base-char :initial-element #\a) "xyz"))
       (wide-lat1 (let ((w (make-string 244 :element-type 'character :initial-element #\A)))
                    (setf (char w 0) (code-char #x00c9)
                          (char w 241) #\x (char w 242) #\y (char w 243) #\Z)
                    w))
       (adj-w (make-array 16 :element-type 'character :adjustable t :fill-pointer 16
                          :initial-contents "xx__token__yy_zz"))
       (simple-w (make-string 12 :element-type 'character :initial-element #\k))
       (src-lo (concatenate 'string (make-string 500 :element-type 'base-char :initial-element #\a)
                            (string (code-char #x00e9))
                            (make-string 500 :element-type 'base-char :initial-element #\b)))
       (src-hi (concatenate 'string (make-string 500 :element-type 'base-char :initial-element #\A)
                            (string (code-char #x00c9))
                            (make-string 500 :element-type 'base-char :initial-element #\B)))
       (disp-lo (make-array 980 :element-type (array-element-type src-lo)
                            :displaced-to src-lo :displaced-index-offset 10))
       (mut-lo (copy-seq src-lo))
       (u3000 (code-char #x3000))
       (alpha (code-char #x03b1))
       (wt20-bag (let ((v (make-array 8 :element-type 'character :adjustable t :fill-pointer 0)))
                   (dolist (c (list #\Space #\Tab #\_ #\- u3000 alpha) v)
                     (vector-push-extend c v))))
       (mix-bag32 (coerce (append (list #\Space #\Tab #\_ #\- #\. #\, #\; #\:)
                                  (loop for i below 24 collect (code-char (+ #x03b1 i))))
                          'string))
       (padded-base (concatenate 'string
                                 "   _ - . , ; : " (string #\Tab) "   _ - . , ; : " (string #\Tab) "   _ - . , ; : "
                                 "core-payload-token"
                                 "   _ - . , ; : " (string #\Tab) "   _ - . , ; : " (string #\Tab) "   _ - . , ; : "))
       (padded-wide (concatenate 'string
                                 (coerce (list u3000 alpha #\Space #\_ #\- u3000 alpha #\Space) 'string)
                                 "wide-core-payload"
                                 (coerce (list alpha u3000 #\_ #\- #\Space alpha u3000) 'string)))
       (u-vec (coerce (loop for i below 12 collect (code-char (+ #x03b1 i))) 'vector))
       (hof-ch (vector #'char-lessp #'char-equal #'schar))
       (sb-ch (make-string 32 :element-type 'base-char :initial-element #\m))
       (d1-ch (make-array 24 :element-type 'base-char :displaced-to sb-ch :displaced-index-offset 4))
       (d2-ch (make-array 16 :element-type 'base-char :displaced-to d1-ch :displaced-index-offset 4)))
  (dotimes (i 8192)
    (setf (sbit sbv1 i) (logand i 1)
          (bit adj1 i) (logand (ash i -1) 1)
          (bit fp1 i)  (logand (logxor i (ash i -3)) 1)))

  ;; 37. parse-integer on fill-pointer & offset-0 displaced base-char strings (BUG)
  (row21 "str21/parse-integer-fp-and-disp-offset0-junk-allowed-bug" 800
    (let ((len (+ 3 (logand s 1))))
      (setf (fill-pointer fp-s) len)
      (multiple-value-bind (v1 p1) (parse-integer fp-s :junk-allowed t)
        (multiple-value-bind (v2 p2) (parse-integer d0-s :junk-allowed t)
          (multiple-value-bind (v3 p3) (parse-integer fp20 :junk-allowed t)
            (logand #xffffff (+ (or v1 0) p1 (or v2 0) p2 (or v3 0) p3)))))))

  ;; 38. bit-ops mixing simple-bit-vector and adjustable/fill-pointer bit-vector
  (row21 "arr21/bit-ops-mixed-simple-and-adj-fp-8k-scalar-fallback" 400
    (let ((r1 (bit-andc1 sbv1 adj1))
          (r2 (bit-orc2 fp1 sbv1))
          (idx (logand s 8191)))
      (bit-andc2 sbv1 adj1 sbv-out)
      (bit-eqv adj1 sbv1 sbv-out)
      (bit-nand sbv1 fp1 sbv-out)
      (bit-nor fp1 sbv1 sbv-out)
      (logand #xffffff (+ (sbit r1 idx) (* 3 (sbit r2 idx)) (* 5 (sbit sbv-out idx))))))

  ;; 39. adjust-array undisplacing 1D/2D + fill-pointer-only + 2D initial-contents
  (row21 "arr21/adjust-array-undisplace-1d-2d-3d-and-fp-only-ic-2d" 200
    (let* ((r1 (adjust-array d1-adj 240 :initial-element 2.5d0))
           (r2 (adjust-array d2-adj '(14 16) :initial-element (logand s #xff)))
           (r3 (adjust-array fpv-adj 48 :fill-pointer 24))
           (r4 (adjust-array m2-na '(8 8) :initial-contents rows8))
           (res (logand #xffffff (+ (truncate (aref r1 10)) (aref r2 13 15) (fill-pointer r3) (aref r4 7 7)))))
      (adjust-array d1-adj 200 :displaced-to f64-bg :displaced-index-offset 16)
      (adjust-array d2-adj '(12 16) :displaced-to u32-bg :displaced-index-offset 8)
      (adjust-array fpv-adj 32 :fill-pointer 16)
      res))

  ;; 40. make-array runtime :element-type + :ic / :displaced-to / dynamic 3D & 2D :ic
  (row21 "arr21/make-array-runtime-et-ic-disp-and-3d-dyn-dims" 300
    (let* ((k (mod s 3))
           (et (svref ets k))
           (ie (case k (0 5) (1 -5) (2 1.5d0)))
           (d0 (+ 2 (logand s 1)))
           (a1 (make-array 32 :element-type et :initial-contents (svref ic-lists k)))
           (a2 (make-array 24 :element-type et :displaced-to (svref tgts k)
                           :displaced-index-offset (+ 4 (logand s 7))))
           (a3 (make-array (list d0 3 4) :element-type et :initial-element ie))
           (a4 (make-array (list 4 (+ 8 0)) :element-type 'double-float :initial-contents f64-rows)))
      (logand #xffffff (+ (truncate (aref a1 10)) (truncate (aref a2 0))
                          (array-total-size a3) (truncate (aref a4 3 7))))))

  ;; 41. 0D make-array u16/s16/u2/char/c128/adjustable/:ic
  (row21 "arr21/make-array-0d-u16-s16-char-c128-adj-and-ic" 400
    (let ((a1 (make-array nil :element-type '(unsigned-byte 16) :initial-element (logand s #xffff)))
          (a2 (make-array nil :element-type '(signed-byte 16) :initial-element (- (logand s #xff) 128)))
          (a3 (make-array nil :element-type '(unsigned-byte 2) :initial-element (logand s 3)))
          (a4 (make-array nil :element-type 'character :initial-element (code-char (+ 65 (mod s 26)))))
          (a5 (make-array nil :element-type '(complex double-float)
                          :initial-element (complex (float (logand s 15) 1d0) 0.5d0)))
          (a6 (make-array nil :adjustable t :initial-element s))
          (a7 (make-array nil :initial-contents (+ s 1))))
      (logand #xffffff (+ (aref a1) (aref a2) (aref a3) (char-code (aref a4))
                          (truncate (realpart (aref a5))) (aref a6) (aref a7)))))

  ;; 42. 3D aref/(setf aref) narrow u7/u15, displaced u32, s64 bignum, c128
  (row21 "arr21/aref-setf-aref-3d-narrow-3d-displaced-and-s64-bignum-c128" 250
    (let ((sum 0)
          (bval (+ big-s64 (logand s #xff))))
      (dotimes (i 4)
        (dotimes (j 4)
          (let ((k (logand (+ i j s) 3)))
            (setf (aref a3-u15 i j k) (logand (+ i j k s) #x7fff)
                  (aref a3-u7  i j k) (logand (+ i j k s) #x7f)
                  (aref d3-u32 i j k) (+ (* i 16) (* j 4) k s)
                  (aref a3-s64 i j k) bval
                  (aref a3-c128 i j k) (complex (float i 1d0) (float j 1d0)))
            (incf sum (+ (aref a3-u15 i j k) (aref a3-u7 i j k) (aref d3-u32 i j k)
                         (logand #xff (aref a3-s64 i j k))
                         (truncate (realpart (aref a3-c128 i j k))))))))
      (logand #xffffff sum)))

  ;; 43. vector-push/vpe narrow u7/u15, 2-level displaced, s64 bignum
  (row21 "arr21/vector-push-vpe-narrow-u7-u15-2level-disp-and-s64-bignum" 300
    (setf (fill-pointer u7-fp) 0 (fill-pointer u15-fp) 0
          (fill-pointer s64-fp) 0 (fill-pointer d2-vpe) 0)
    (dotimes (i 32)
      (vector-push (logand (+ i s) #x7f) u7-fp)
      (vector-push-extend (logand (+ i s) #x7fff) u15-fp 16)
      (vector-push (+ big-s64 i) s64-fp)
      (vector-push-extend (+ i s) d2-vpe 16))
    (logand #xffffff (+ (aref u7-fp 31) (aref u15-fp 31)
                        (logand #xff (aref s64-fp 31)) (aref d2-vpe 31))))

  ;; 44. direct 7D bit/sbit & HOF bit/(setf bit) on displaced 2D/3D bit arrays
  (row21 "arr21/bit-sbit-7d-8d-direct-and-hof-bit-displaced-nd" 300
    (let ((sum 0)
          (b0 (logand s 1)) (b1 (logand (ash s -1) 1))
          (f-bit (svref hof-bit 0))
          (f-bit-set (svref hof-bit 1)))
      (dotimes (i 8)
        (let ((v (logand (+ i s) 1))
              (r (logand i 7)) (c (logand (+ i 3) 7)))
          (setf (sbit b7 b0 b1 (logand i 1) (logand (ash i -1) 1) (logand (ash i -2) 1) 0 1) v)
          (incf sum (sbit b7 b0 b1 (logand i 1) (logand (ash i -1) 1) (logand (ash i -2) 1) 0 1))
          (setf (bit b7 b0 b1 (logand i 1) (logand (ash i -1) 1) (logand (ash i -2) 1) 1 0) v)
          (incf sum (bit b7 b0 b1 (logand i 1) (logand (ash i -1) 1) (logand (ash i -2) 1) 1 0))
          (funcall f-bit-set v d2-b r c)
          (incf sum (funcall f-bit d2-b r c))
          (funcall f-bit-set v d3-b (logand i 3) (logand (+ i 1) 3) (logand (+ i 2) 3))
          (incf sum (funcall f-bit d3-b (logand i 3) (logand (+ i 1) 3) (logand (+ i 2) 3)))))
      (logand #xffffff sum)))

  ;; 45. string-cmp unaligned subrange double-memcmp, base-vs-wide CI, wide literals
  (row21 "str21/string-cmp-unaligned-double-memcmp-base-wide-ci-and-wide-lit" 800
    (let ((o1 (+ 1 (logand s 0)))
          (o2 (+ 2 (logand s 0))))
      (logand #xffffff
              (+ (or (string< b-u1 b-u2 :start1 o1 :end1 255 :start2 o2 :end2 256) 0)
                 (or (string/= b-u1 b-u2 :start1 o1 :end1 255 :start2 o2 :end2 256) 0)
                 (if (string-equal base-lat1 wide-lat1) 1 0)
                 (if (string-lessp base-lat1 wide-lat1) 2 0)
                 (if (string= adj-w "token" :start1 4 :end1 9) 4 0)
                 (if (string-equal adj-w "TOKEN" :start1 4 :end1 9) 8 0)
                 (if (string< simple-w "kz") 16 0)
                 (if (string-lessp simple-w "KZ") 32 0)))))

  ;; 46. nstring/range/displaced base-string case with single Latin-1 char
  (row21 "str21/nstring-and-range-base-case-single-latin1-scalar-fallback" 200
    (let ((st (+ 4 (logand s 3))))
      (nstring-upcase mut-lo)
      (nstring-downcase mut-lo)
      (let ((u1 (string-upcase src-lo :start st :end 990))
            (d1 (string-downcase src-hi :start st :end 990))
            (u2 (string-upcase disp-lo)))
        (logand #xffffff (+ (char-code (char mut-lo 500))
                            (char-code (char u1 500))
                            (char-code (char d1 500))
                            (char-code (char u2 490)))))))

  ;; 47. string-trim wt20 >4-char Unicode bag & base-string with 32-char mixed bag
  (row21 "str21/string-trim-wt20-gt4-uni-bag-and-base-str-long-uni-bag" 400
    (let ((t1 (string-trim wt20-bag padded-wide))
          (t2 (string-left-trim wt20-bag padded-base))
          (t3 (string-trim mix-bag32 padded-base))
          (t4 (string-right-trim mix-bag32 padded-base)))
      (logand #xffffff (+ (length t1) (char-code (char t1 (mod s (length t1))))
                          (length t2) (length t3) (length t4)))))

  ;; 48. 9-var Unicode char/=/char-not-equal, HOF 7-arg CI, HOF schar, 2-level disp char
  (row21 "str21/char-cmp-9var-neq-hof-7arg-ci-hof-schar-and-2level-disp-char" 600
    (let* ((k (logand s 3))
           (c0 (svref u-vec k))       (c1 (svref u-vec (+ k 1))) (c2 (svref u-vec (+ k 2)))
           (c3 (svref u-vec (+ k 3))) (c4 (svref u-vec (+ k 4))) (c5 (svref u-vec (+ k 5)))
           (c6 (svref u-vec (+ k 6))) (c7 (svref u-vec (+ k 7))) (c8 (svref u-vec (+ k 8)))
           (idx (logand s 15))
           (ch (code-char (+ 97 (mod s 26))))
           (f-clp (svref hof-ch 0))
           (f-ceq (svref hof-ch 1))
           (f-schar (svref hof-ch 2)))
      (setf (char d2-ch idx) ch)
      (logand #xffffff
              (+ (if (char/= c0 c1 c2 c3 c4 c5 c6 c7 c8) 1 0)
                 (if (char-not-equal c0 c1 c2 c3 c4 c5 c6 c7 c8) 2 0)
                 (if (funcall f-clp #\a #\B #\c #\D #\e #\F #\g) 4 0)
                 (if (funcall f-ceq #\a #\A #\a #\A #\a #\A #\a) 8 0)
                 (char-code (funcall f-schar sb-ch idx))
                 (char-code (char d2-ch idx)))))))

;;; ============================================================================
;;; 5. SEQ21 & LIST21 — Sequences, Lists & Equality/Boot (12 rows)
;;; ============================================================================

(let* ((u8-alt (let ((v (make-array 512 :element-type '(unsigned-byte 8))))
                 (dotimes (i 512 v) (setf (aref v i) (if (evenp i) 0 (1+ (mod i 250)))))))
       (s32-alt (let ((v (make-array 512 :element-type '(signed-byte 32))))
                  (dotimes (i 512 v) (setf (aref v i) (if (evenp i) 0 (- i 256))))))
       (f64-alt (let ((v (make-array 256 :element-type 'double-float)))
                  (dotimes (i 256 v) (setf (aref v i) (if (evenp i) 1.5d0 (float i 1d0))))))
       (bstr-alt (let ((st (make-array 512 :element-type 'base-char :initial-element #\a)))
                   (dotimes (i 512 st) (setf (char st i) (if (evenp i) #\a (code-char (+ 98 (mod i 24))))))))
       (long-l1 (loop for i below 1024 collect i))
       (long-l2 (loop for i below 1024 collect (+ i 1000)))
       (short-v (make-array 20 :element-type '(signed-byte 32) :initial-contents (loop for i below 20 collect (+ i 7))))
       (short-sv (make-array 20 :initial-element 0))
       (f64-pos (let ((v (make-array 256 :element-type 'double-float)))
                  (dotimes (i 256 v) (setf (aref v i) (+ 1.0d0 (* i 0.5d0))))))
       (s32-a (let ((v (make-array 256 :element-type '(signed-byte 32))))
                (dotimes (i 256 v) (setf (aref v i) (* i 2)))))
       (s32-b (let ((v (make-array 256 :element-type '(signed-byte 32))))
                (dotimes (i 256 v) (setf (aref v i) (+ (* i 2) 1)))))
       (bstr-lo (make-array 256 :element-type 'base-char :initial-element #\a))
       (bstr-lo2 (make-array 256 :element-type 'base-char :initial-element #\a))
       (u8-a (let ((v (make-array 128 :element-type '(unsigned-byte 8)))) (dotimes (i 128 v) (setf (aref v i) (logand i #x7f)))))
       (u8-b (let ((v (make-array 128 :element-type '(unsigned-byte 8)))) (dotimes (i 128 v) (setf (aref v i) (logand (+ i 3) #x7f)))))
       (bstr-m (let ((st (make-array 128 :element-type 'base-char :initial-element #\a)))
                 (dotimes (i 128 st) (setf (char st i) (code-char (+ 97 (mod i 26)))))))
       (bv-m (let ((v (make-array 128 :element-type 'bit :initial-element 0)))
               (dotimes (i 128 v) (setf (sbit v i) (logand i 1)))))
       (s32-d (make-array 128 :element-type '(signed-byte 32) :initial-element 0))
       (s32-1 (let ((v (make-array 128 :element-type '(signed-byte 32)))) (dotimes (i 128 v) (setf (aref v i) (* i 3)))))
       (s32-2 (let ((v (make-array 128 :element-type '(signed-byte 32)))) (dotimes (i 128 v) (setf (aref v i) (- i 64)))))
       (f32-d (make-array 128 :element-type 'single-float :initial-element 0.0f0))
       (f32-1 (let ((v (make-array 128 :element-type 'single-float))) (dotimes (i 128 v) (setf (aref v i) (+ 1.0f0 (* i 0.25f0))))))
       (f32-2 (let ((v (make-array 128 :element-type 'single-float))) (dotimes (i 128 v) (setf (aref v i) (+ 0.5f0 (* i 0.125f0))))))
       (u16-d (make-array 128 :element-type '(unsigned-byte 16) :initial-element 0))
       (u16-1 (let ((v (make-array 128 :element-type '(unsigned-byte 16)))) (dotimes (i 128 v) (setf (aref v i) (* i 7)))))
       (u16-2 (let ((v (make-array 128 :element-type '(unsigned-byte 16)))) (dotimes (i 128 v) (setf (aref v i) (+ (* i 5) 11)))))
       (ml-d (make-list 128 :initial-element 0))
       (ml-1 (loop for i below 128 collect i))
       (ml-2 (loop for i below 128 collect (* i 2)))
       (ml-3 (loop for i below 128 collect (* i 3)))
       (f64-uns (let ((v (make-array 96 :element-type 'double-float)))
                  (dotimes (i 96 v) (setf (aref v i) (float (- (mod (* i 37) 96) 48) 1d0)))))
       (u8-uns (let ((v (make-array 160 :element-type '(unsigned-byte 8))))
                 (dotimes (i 160 v) (setf (aref v i) (logand (* i 73) #xff)))))
       (f64-s1 (let ((v (make-array 96 :element-type 'double-float)))
                 (dotimes (i 96 v) (setf (aref v i) (float (* i 2) 1d0)))))
       (f64-s2 (let ((v (make-array 96 :element-type 'double-float)))
                 (dotimes (i 96 v) (setf (aref v i) (float (+ (* i 2) 1) 1d0)))))
       (bstr-s1 (let ((st (make-array 96 :element-type 'base-char :initial-element #\a)))
                  (dotimes (i 96 st) (setf (char st i) (code-char (+ 65 (floor i 4)))))))
       (bstr-s2 (let ((st (make-array 96 :element-type 'base-char :initial-element #\a)))
                  (dotimes (i 96 st) (setf (char st i) (code-char (+ 65 (floor i 4)))))))
       (sv-m1 (let ((v (make-array 64))) (dotimes (i 64 v) (setf (svref v i) (* i 2)))))
       (sv-m2 (let ((v (make-array 64))) (dotimes (i 64 v) (setf (svref v i) (+ (* i 2) 1)))))
       (f64-r (let ((v (make-array 256 :element-type 'double-float)))
                (dotimes (i 256 v) (setf (aref v i) (+ 0.25d0 (* i 0.0625d0))))))
       (u32-base (let ((v (make-array 288 :element-type '(unsigned-byte 32))))
                   (dotimes (i 288 v) (setf (aref v i) (+ 1 (mod (* i 17) 997))))))
       (disp-u32 (make-array 256 :element-type '(unsigned-byte 32) :displaced-to u32-base :displaced-index-offset 11))
       (fp-s16 (let ((v (make-array 256 :element-type '(signed-byte 16) :adjustable t :fill-pointer 256)))
                 (dotimes (i 256 v) (setf (aref v i) (- (mod (* i 29) 400) 200)))))
       (f64-e (let ((v (make-array 256 :element-type 'double-float)))
                (dotimes (i 256 v) (setf (aref v i) (float i 1d0)))))
       (bstr-e (let ((st (make-array 256 :element-type 'base-char :initial-element #\a)))
                 (dotimes (i 256 st) (setf (char st i) (code-char (+ 97 (mod i 25)))))
                 (setf (char st 240) #\z) st))
       (s32-e (let ((v (make-array 256 :element-type '(signed-byte 32))))
                (dotimes (i 256 v) (setf (aref v i) (- i 128)))))
       (lst-256 (loop for i below 256 collect i))
       (ms1 (let ((st (make-array 256 :element-type 'base-char :initial-element #\a)))
              (dotimes (i 256 st) (setf (char st i) (code-char (+ 97 (mod i 26)))))
              (setf (char st 16) #\X) st))
       (ms2 (let ((st (make-array 256 :element-type 'base-char :initial-element #\A)))
              (dotimes (i 256 st) (setf (char st i) (code-char (+ 65 (mod i 26)))))))
       (mf1 (let ((v (make-array 200 :element-type 'double-float))) (dotimes (i 200 v) (setf (aref v i) (float i 1d0)))))
       (mf2 (let ((v (make-array 200 :element-type 'double-float)))
              (dotimes (i 200 v) (setf (aref v i) (float (if (= i 180) 999 i) 1d0)))))
       (ml1 (loop for i below 200 collect i))
       (ml2 (loop for i below 200 collect (if (= i 20) 999 i)))
       (sv-txt (coerce (loop for i below 128 collect (format nil "w-~D" i)) 'vector))
       (sv-pat (vector "w-110" "w-111" "w-112"))
       (sv-ptxt (coerce (loop for i below 128 collect (cons i (* i 3))) 'vector))
       (sv-ppat (vector '(110 . 0) '(111 . 0) '(112 . 0)))
       (sv-eq1 (coerce (loop for i below 64 collect (case (mod i 4) (0 (format nil "str-~D" i)) (1 (code-char (+ 97 (mod i 26)))) (2 i) (3 (float i 1d0)))) 'vector))
       (sv-eq2 (coerce (loop for i below 64 collect (case (mod i 4) (0 (format nil "STR-~D" i)) (1 (code-char (+ 65 (mod i 26)))) (2 (float i 1d0)) (3 i))) 'vector))
       (tr-eq1 (loop for i below 32 collect (cons (code-char (+ 97 (mod i 26))) (cons i (float (+ i 1) 1d0)))))
       (tr-eq2 (loop for i below 32 collect (cons (code-char (+ 65 (mod i 26))) (cons (float i 1d0) (+ i 1)))))
       (v-s64 (let ((v (make-array 64 :element-type '(signed-byte 64)))) (dotimes (i 64 v) (setf (aref v i) (* i 3)))))
       (v-f64 (let ((v (make-array 64 :element-type 'double-float))) (dotimes (i 64 v) (setf (aref v i) (float (* i 3) 1d0)))))
       (rt-a (vector 1 2 3 :a :b #\x #\y 1.5d0 2.5d0 3/4 5/7 99 100 101 102 103))
       (rt-b (vector 1 2 3 :a :b #\x #\y 1.5d0 2.5d0 3/4 5/7 99 100 101 102 103))
       (lx1 (loop for i below 80 collect (* i 2)))
       (lx2 (loop for i below 80 collect (+ (* i 2) 40)))
       (sx1 (loop for i below 64 collect (format nil "key-~D" i)))
       (sx2 (loop for i below 64 collect (format nil "key-~D" (+ i 32))))
       (ht-str1 (let ((h (make-hash-table :test #'equalp :size 64)))
                  (dotimes (i 48 h) (setf (gethash (format nil "k-~D" i) h) (format nil "v-~D" i)))))
       (ht-str2 (let ((h (make-hash-table :test #'equalp :size 64)))
                  (dotimes (i 48 h) (setf (gethash (format nil "K-~D" i) h) (format nil "V-~D" i)))))
       (ht-dc1 (let ((h (make-hash-table :test #'eql :size 32))) (dotimes (i 24 h) (setf (gethash i h) (* i 5)))))
       (ht-dc2 (let ((h (make-hash-table :test #'eql :size 256))) (dotimes (i 24 h) (setf (gethash i h) (* i 5)))))
       (st-str (labels ((mk (d i)
                          (if (= d 0)
                              (if (= (mod i 7) 0) "target" (format nil "leaf-~D" (mod i 19)))
                              (cons (mk (1- d) (* i 2)) (mk (1- d) (1+ (* i 2)))))))
                 (mk 5 1)))
       (st-pair (labels ((mk (d i)
                           (if (= d 0)
                               (cons (format nil "k~D" (mod i 11)) i)
                               (cons (mk (1- d) (* i 2)) (mk (1- d) (1+ (* i 2)))))))
                  (mk 4 1)))
       (al8-eq (loop for i below 8 collect (cons (format nil "k~D" i) (cons "HIT" i))))
       (df-t1 (labels ((mk (d i) (if (= d 0) (float i 1d0) (cons (mk (1- d) (* i 2)) (mk (1- d) (1+ (* i 2)))))))
                (mk 5 1)))
       (df-t2 (labels ((mk (d i) (if (= d 0) (float i 1d0) (cons (mk (1- d) (* i 2)) (mk (1- d) (1+ (* i 2)))))))
                (mk 5 1))))

  ;; 49. high-density remove/delete on typed vectors
  (row21 "seq21/remove-delete-high-density-typed-vecs" 200
    (let* ((r1 (remove 0 u8-alt))
           (r2 (delete 0 (copy-seq s32-alt)))
           (r3 (remove 1.5d0 f64-alt))
           (r4 (remove #\a bstr-alt)))
      (logand #xffffff (+ (length r1) (aref r1 (logand s 255))
                          (length r2) (aref r2 (logand s 255))
                          (length r3) (truncate (aref r3 (logand s 127)))
                          (length r4) (char-code (char r4 (logand s 255)))))))

  ;; 50. bounded replace / (setf subseq) on long lists
  (row21 "seq21/replace-setf-subseq-bounded-on-long-list" 400
    (let ((k (logand s 7)))
      (setf (subseq long-l1 (+ 4 k) (+ 24 k)) short-v)
      (replace short-sv long-l2 :start2 (+ 4 k) :end2 (+ 24 k))
      (replace long-l1 long-l2 :start1 (+ 4 k) :end1 (+ 24 k) :start2 (+ 4 k) :end2 (+ 24 k))
      (logand #xffffff (+ (nth (+ 4 k) long-l1) (svref short-sv k)))))

  ;; 51. 1-seq typed and 2-seq std-pred every/some/notany
  (row21 "seq21/every-some-notany-1seq-typed-and-2seq-std-pred" 400
    (let ((r1 (every #'plusp f64-pos))
          (r2 (notany #'upper-case-p bstr-lo))
          (r3 (some (lambda (x) (> x (+ 500 (logand s 3)))) s32-a))
          (r4 (every #'< s32-a s32-b))
          (r5 (every #'char= bstr-lo bstr-lo2)))
      (logand #xffffff (+ (if r1 1 0) (if r2 2 0) (if r3 4 0) (if r4 8 0) (if r5 16 0)))))

  ;; 52. map 'list multi-vec and 'string/'base-string/'bit-vector lambda
  (row21 "seq21/map-list-multi-vec-and-string-bitvec-lambda" 300
    (let ((m1 (map 'list #'+ u8-a u8-b))
          (m2 (map 'string (lambda (c) (if (char= c #\a) #\z c)) bstr-m))
          (m3 (map 'base-string #'char-upcase bstr-m))
          (m4 (map 'bit-vector (lambda (b) (logxor b 1)) bv-m)))
      (logand #xffffff (+ (nth (logand s 63) m1)
                          (char-code (char m2 (logand s 63)))
                          (char-code (char m3 (logand s 63)))
                          (sbit m4 (logand s 63))))))

  ;; 53. map-into homogeneous s32/f32/u16 lambda & 3-src list
  (row21 "seq21/map-into-homog-s32-f32-u16-lambda-and-3src-list" 400
    (let ((k (logand s 127)))
      (map-into s32-d (lambda (a b) (+ a b)) s32-1 s32-2)
      (map-into f32-d (lambda (a b) (+ (* a 2.0f0) b)) f32-1 f32-2)
      (map-into u16-d (lambda (a b) (logand #xffff (+ a b))) u16-1 u16-2)
      (map-into ml-d (lambda (a b c) (+ a b c)) ml-1 ml-2 ml-3)
      (logand #xffffff (+ (aref s32-d k) (truncate (aref f32-d k)) (aref u16-d k) (nth k ml-d)))))

  ;; 54. sort typed keyed, sort displaced u8, merge displaced f64/str & 'list from vecs
  (row21 "seq21/sort-typed-keyed-and-merge-disp-and-list-from-vecs" 120
    (let* ((u8-buf (copy-seq u8-uns))
           (disp-u8 (make-array 128 :element-type '(unsigned-byte 8) :displaced-to u8-buf :displaced-index-offset 16))
           (s1 (sort (copy-seq f64-uns) #'< :key #'abs))
           (s2 (sort disp-u8 #'<))
           (f1-cp (copy-seq f64-s1)) (f2-cp (copy-seq f64-s2))
           (d1 (make-array 64 :element-type 'double-float :displaced-to f1-cp :displaced-index-offset 8))
           (d2 (make-array 64 :element-type 'double-float :displaced-to f2-cp :displaced-index-offset 8))
           (m1 (merge '(vector double-float) d1 d2 #'<))
           (b1-cp (copy-seq bstr-s1)) (b2-cp (copy-seq bstr-s2))
           (ds1 (make-array 64 :element-type 'base-char :displaced-to b1-cp :displaced-index-offset 8))
           (ds2 (make-array 64 :element-type 'base-char :displaced-to b2-cp :displaced-index-offset 8))
           (m2 (merge 'string ds1 ds2 #'char<))
           (m3 (merge 'list (copy-seq sv-m1) (copy-seq sv-m2) #'<)))
      (logand #xffffff (+ (abs (truncate (aref s1 (logand s 63))))
                          (aref s2 (logand s 63))
                          (truncate (aref m1 (logand s 63)))
                          (char-code (char m2 (logand s 63)))
                          (nth (logand s 63) m3)))))

  ;; 55. reduce with lambda :key on f64 and displaced/fp integer ops
  (row21 "seq21/reduce-lambda-key-f64-and-disp-int-ops" 400
    (let ((r1 (reduce #'+ f64-r :key (lambda (x) (* x x)) :initial-value (float (logand s 7) 1d0)))
          (r2 (reduce #'max disp-u32))
          (r3 (reduce #'logxor disp-u32))
          (r4 (reduce #'min fp-s16)))
      (logand #xffffff (+ (truncate r1) r2 r3 r4))))

  ;; 56. find/position/nsubstitute typed :test #'equalp, nsubstitute-if s32, list find-if/position-if
  (row21 "seq21/find-pos-sub-typed-equalp-and-list-if" 300
    (let* ((thresh (+ 230 (logand s 7)))
           (p1 (position (float thresh 1d0) f64-e :test #'equalp))
           (f1 (find #\Z bstr-e :test #'equalp))
           (s1 (nsubstitute 0.0d0 (float thresh 1d0) (copy-seq f64-e) :test #'equalp))
           (s2 (nsubstitute-if 0 #'evenp (copy-seq s32-e)))
           (f2 (find-if (lambda (x) (> x thresh)) lst-256))
           (p2 (position-if (lambda (x) (> x thresh)) lst-256)))
      (logand #xffffff (+ (or p1 0) (if f1 (char-code f1) 0)
                          (truncate (aref s1 thresh)) (aref s2 1) (or f2 0) (or p2 0)))))

  ;; 57. mismatch :from-end CI/list & equalp f64, search sv :test #'string= / :key #'car
  (row21 "seq21/mismatch-from-end-ci-and-search-sv-string-key" 300
    (logand #xffffff (+ (or (mismatch ms1 ms2 :from-end t :test #'char-equal) 0)
                        (or (mismatch mf1 mf2 :test #'equalp) 0)
                        (or (mismatch ml1 ml2 :from-end t) 0)
                        (or (search sv-pat sv-txt :test #'string=) 0)
                        (or (search sv-ppat sv-ptxt :key #'car) 0)
                        (logand s 3))))

  ;; 58. runtime eql and equalp on sv/trees/s64-vs-f64
  (row21 "list21/eql-runtime-and-equalp-sv-trees-s64-f64" 500
    (let ((hits 0))
      (dotimes (i 16)
        (let ((j (logand (+ i s) 15)))
          (when (eql (svref rt-a j) (svref rt-b j)) (incf hits))))
      (logand #xffffff (+ hits
                          (if (equalp sv-eq1 sv-eq2) 100 0)
                          (if (equalp tr-eq1 tr-eq2) 200 0)
                          (if (equalp v-s64 v-f64) 400 0)))))

  ;; 59. set-exclusive-or :test-not & equalp hash-tables (string keys & differing caps)
  (row21 "list21/set-xor-test-not-unnormalized-and-equalp-ht-diffcap" 120
    (let ((r1 (set-exclusive-or lx1 lx2 :test-not #'/=))
          (r2 (set-exclusive-or sx1 sx2 :test-not #'string/=))
          (e1 (equalp ht-str1 ht-str2))
          (e2 (equalp ht-dc1 ht-dc2)))
      (logand #xffffff (+ (length r1) (* 3 (length r2)) (if e1 100 0) (if e2 200 0) (logand s 3)))))

  ;; 60. subst/nsubst/sublis keyed equal & tree-equal #'= / lambda
  (row21 "list21/subst-key-test-not-sublis-keyed-tree-equal-num" 150
    (let* ((safe-car (lambda (x) (if (and (consp x) (stringp (car x))) (car x) nil)))
           (r1 (subst "X" "target" st-str :test #'equal))
           (r2 (nsubst '("HIT" . 0) "k3" (copy-tree st-pair) :key safe-car :test #'equal))
           (r3 (sublis al8-eq st-pair :key safe-car :test #'equal))
           (e1 (tree-equal df-t1 df-t2 :test #'=))
           (e2 (tree-equal df-t1 df-t2 :test (lambda (a b) (= a b)))))
      (logand #xffffff (+ (if (consp r1) 1 0) (if (consp r2) 2 0) (if (consp r3) 4 0)
                          (if e1 8 0) (if e2 16 0) (logand s 3))))))

;;; ============================================================================
;;; 6. HASH21 — Hash Tables & Packages (10 rows)
;;; ============================================================================

(defstruct r21-cpx-st
  (z0 #C(1.0d0 2.0d0) :type (complex double-float))
  (z1 #C(3.0d0 4.0d0) :type (complex double-float))
  (z2 #C(5.0f0 6.0f0) :type (complex single-float))
  (z3 #C(7.0f0 8.0f0) :type (complex single-float)))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (dolist (nm '("R21-DISP-W130" "R21-DEL-HOME" "R21-USE-CL-IMP" "R21-USE-FOR" "R21-BIG" "R21-FOR" "R21-ORIG"))
    (when (find-package nm) (delete-package nm)))
  (let* ((p-orig (make-package "R21-ORIG" :use nil))
         (p-for  (make-package "R21-FOR" :use nil))
         (p-big  (make-package "R21-BIG" :use nil))
         (fsym   (intern "FOREIGN-1" p-orig)))
    (import (list fsym) p-for)
    (export (list fsym) p-for)
    (dotimes (i 256) (export (intern (format nil "BG-~D" i) p-big) p-big))
    (make-package "R21-USE-FOR" :use (list p-for p-big))
    (let ((pu-cl (make-package "R21-USE-CL-IMP" :use (list "CL"))))
      (import (list fsym) pu-cl)
      (intern "LOCAL-1" pu-cl))))

(let* ((ht-wb (make-hash-table :test #'equal))
       (wks (make-array 32))
       (bks (make-array 32))
       (l3-ks (make-array 96))
       (l3-qs (make-array 96))
       (ht-l3 (make-hash-table :test #'equal))
       (pn-ks (make-array 96))
       (pn-qs (make-array 96))
       (ht-pn (make-hash-table :test #'equal))
       (w1 (make-string 120 :element-type 'character :initial-element (code-char #x1f00)))
       (w2 (make-string 120 :element-type 'character :initial-element (code-char #x1f08)))
       (dw-ks (make-array 64))
       (dw-qs (make-array 64))
       (ht-dw (make-hash-table :test #'equalp))
       (clr-ks (let ((v (make-array 2500)))
                 (dotimes (i 2500 v)
                   (setf (svref v i) (format nil "prefix-key-string-payload-~6,'0D" i)))))
       (ht-clr (make-hash-table :test #'equal :size 5000))
       (cpx-ks (make-array 64))
       (cpx-qs (make-array 64))
       (ht-cpx (make-hash-table :test #'equalp))
       (bns (let ((v (make-array 128)))
              (dotimes (i 128 v) (setf (svref v i) (+ (ash 1 70) (* i 97))))))
       (ht-bn (make-hash-table :test #'eql :size 256))
       (pkg-dw (make-package "R21-DISP-W130" :use nil))
       (big-dw (concatenate 'string "XX" (string (code-char #x03b1))
                            (make-string 140 :element-type 'character :initial-element #\A) "YY"))
       (dws (make-array 8))
       (pu-for (find-package "R21-USE-FOR"))
       (pu-cl  (find-package "R21-USE-CL-IMP")))
  (dotimes (i 32)
    (let* ((nm (format nil "key-~2,'0D" i))
           (ws (make-array (length nm) :element-type 'character :initial-contents nm))
           (bs (make-array (length nm) :element-type 'base-char :initial-contents nm)))
      (setf (svref wks i) (cons ws i)
            (svref bks i) (cons bs i)
            (gethash (svref wks i) ht-wb) (+ i 1))))
  (dotimes (i 96)
    (setf (svref l3-ks i) (list (list :tag :sub i (+ i 1)))
          (svref l3-qs i) (list (list :tag :sub i (+ i 1)))
          (gethash (svref l3-ks i) ht-l3) (+ i 1))
    (let ((d (list :absolute "d1" "d2" "d3" "d4" "d5" (format nil "leaf~D" i))))
      (setf (svref pn-ks i) (make-pathname :directory d :name "mod" :type "lisp")
            (svref pn-qs i) (make-pathname :directory (copy-list d) :name "mod" :type "lisp")
            (gethash (svref pn-ks i) ht-pn) (+ i 1))))
  (dotimes (i 120)
    (setf (char w1 i) (code-char (+ #x1e00 (* (mod (* i 5) 24) 2)))
          (char w2 i) (code-char (+ #x1e01 (* (mod (* i 5) 24) 2)))))
  (dotimes (i 64)
    (setf (svref dw-ks i) (make-array 24 :element-type 'character :displaced-to w1 :displaced-index-offset i)
          (svref dw-qs i) (make-array 24 :element-type 'character :displaced-to w2 :displaced-index-offset i)
          (gethash (svref dw-ks i) ht-dw) (+ i 1))
    (let ((st (make-r21-cpx-st :z0 (complex (float i 1d0) 0.5d0)
                               :z1 (complex 1.5d0 (float i 1d0))
                               :z2 (complex (float i 1f0) 0.25f0)
                               :z3 (complex 0.75f0 (float i 1f0)))))
      (setf (svref cpx-ks i) st
            (svref cpx-qs i) (copy-r21-cpx-st st)
            (gethash st ht-cpx) (+ i 1))))
  (dotimes (i 8)
    (setf (svref dws i) (make-array (+ 130 i) :element-type 'character
                                    :displaced-to big-dw :displaced-index-offset 2)))

  ;; 61. equal HT cons wide-str vs base-str (BUG)
  (row21 "hash21/equal-ht-cons-wide-vs-base-string-bug" 200
    (let ((sum 0))
      (dotimes (i 32 sum)
        (incf sum (or (gethash (svref bks (logand (+ i s) 31)) ht-wb) 0)))))

  ;; 62. equal HT nested 3-element list cddr collision
  (row21 "hash21/equal-ht-nested-3elem-list-cddr-collision" 40
    (let ((sum 0))
      (dotimes (i 96 sum)
        (incf sum (or (gethash (svref l3-qs (mod (+ i s) 96)) ht-l3) 0)))))

  ;; 63. equal HT deep pathname dir limit-6 collision
  (row21 "hash21/equal-ht-deep-pathname-dir-limit6-collision" 25
    (let ((sum 0))
      (dotimes (i 96 sum)
        (incf sum (or (gethash (svref pn-qs (mod (+ i s) 96)) ht-pn) 0)))))

  ;; 64. equalp HT displaced wide string high-Unicode CI
  (row21 "hash21/equalp-ht-displaced-wide-str-high-unicode-ci" 60
    (let ((sum 0))
      (dotimes (i 64 sum)
        (incf sum (or (gethash (svref dw-qs (logand (+ i s) 63)) ht-dw) 0)))))

  ;; 65. clrhash large-cap shrink and equal string refill
  (row21 "hash21/clrhash-large-cap-shrink-and-equal-str-refill" 12
    (clrhash ht-clr)
    (dotimes (i 2500)
      (setf (gethash (svref clr-ks i) ht-clr) (+ i s)))
    (+ (hash-table-count ht-clr) (gethash (svref clr-ks (+ 1000 s)) ht-clr)))

  ;; 66. equalp HT raw c128/c64 struct hash boxing
  (row21 "hash21/equalp-ht-raw-c128-c64-struct-hash-boxing" 120
    (let ((sum 0))
      (dotimes (i 64 sum)
        (incf sum (or (gethash (svref cpx-qs (logand (+ i s) 63)) ht-cpx) 0)))))

  ;; 67. eql HT new bignum insert double probe
  (row21 "hash21/eql-ht-new-bignum-insert-double-probe" 250
    (clrhash ht-bn)
    (dotimes (i 128) (setf (gethash (svref bns i) ht-bn) (+ i s)))
    (gethash (svref bns (logand s 63)) ht-bn))

  ;; 68. intern/find-symbol displaced long wide string (BUG)
  (row21 "hash21/pkg-intern-find-displaced-long-wide-str-bug" 200
    (let* ((dw (svref dws (logand s 7)))
           (s1 (intern dw pkg-dw))
           (s2 (find-symbol dw pkg-dw))
           (s3 (intern dw pkg-dw)))
      (+ (if (eq s1 s2) 1 0) (if (eq s1 s3) 2 0))))

  ;; 69. delete-package clears home symbol-package (BUG)
  (row21 "hash21/pkg-delete-package-symbol-home-bug" 100
    (let* ((p (make-package "R21-DEL-HOME" :use nil))
           (sym (intern (format nil "SYM-~D" s) p)))
      (delete-package p)
      (if (null (symbol-package sym)) 1 0)))

  ;; 70. with-package-iterator foreign-export seen + do-symbols imported-pkg
  (row21 "hash21/pkg-wpi-foreign-seen-and-do-symbols-import" 60
    (let ((cnt s))
      (with-package-iterator (next pu-for :internal :external :inherited)
        (loop (multiple-value-bind (more sym acc pkg) (next)
                (declare (ignore acc pkg))
                (unless more (return))
                (incf cnt (length (symbol-name sym))))))
      (do-symbols (sym pu-cl)
        (when (symbolp sym) (incf cnt)))
      cnt)))

;;; ============================================================================
;;; 7. CLOS21, COND21 & LOOP21 — Structs, CLOS, Types, Conditions & Loop (14 rows)
;;; ============================================================================

(defstruct r21-l0 (a (cons 1 2)) (b (cons 3 4)) (c 10 :type fixnum))
(defstruct (r21-l1 (:include r21-l0)) (d 20 :type fixnum))
(defstruct (r21-l2 (:include r21-l1)) (e 30 :type fixnum))
(defstruct (r21-l3 (:include r21-l2)) (f 40 :type fixnum))

(defstruct r21-raw24
  (a0 0.0d0 :type double-float) (a1 1.0d0 :type double-float)
  (a2 2.0d0 :type double-float) (a3 3.0d0 :type double-float)
  (a4 4.0d0 :type double-float) (a5 5.0d0 :type double-float)
  (a6 6.0d0 :type double-float) (a7 7.0d0 :type double-float)
  (a8 8.0d0 :type double-float) (a9 9.0d0 :type double-float)
  (a10 10.0d0 :type double-float) (a11 11.0d0 :type double-float)
  (u0 0 :type (unsigned-byte 64)) (u1 1 :type (unsigned-byte 64))
  (u2 2 :type (unsigned-byte 64)) (u3 3 :type (unsigned-byte 64))
  (u4 4 :type (unsigned-byte 64)) (u5 5 :type (unsigned-byte 64))
  (u6 6 :type (unsigned-byte 64)) (u7 7 :type (unsigned-byte 64))
  (t0 10) (t1 20) (t2 30) (t3 40))

(defclass r21-acc-base () ((val :initarg :val :initform 0 :accessor r21-acc-val)))
(defclass r21-acc-sub (r21-acc-base) ((writes :initform 0 :accessor r21-acc-writes)))
(defmethod (setf r21-acc-val) :after (new-val (o r21-acc-sub))
  (declare (ignore new-val))
  (incf (slot-value o 'writes)))
(defmethod r21-acc-val :around ((o r21-acc-sub))
  (+ 1 (call-next-method)))

(defclass r21-kn-a () ((x :initarg :x :initform 3 :reader r21-kn-x)))
(defclass r21-kn-b (r21-kn-a) ((y :initarg :y :initform 5 :reader r21-kn-y)))
(defgeneric r21-kn-op (obj &key scale tag))
(defmethod r21-kn-op ((o r21-kn-a) &key (scale (+ 1 1)) (tag "base") &aux (base (r21-kn-x o)))
  (+ (* base scale) (length tag)))
(defmethod r21-kn-op ((o r21-kn-b) &key (scale (+ 1 1)) (tag "sub") &aux (extra (r21-kn-y o)))
  (+ extra (length tag) (call-next-method o :scale (+ scale 1) :tag tag)))

(defclass r21-m0 () ((v :initarg :v :initform 1 :reader r21-mv)))
(defclass r21-m1 (r21-m0) ())
(defclass r21-m2 (r21-m0) ())
(defgeneric r21-gf4 (a b c d))
(defmethod r21-gf4 ((a r21-m0) (b r21-m0) (c integer) d) (+ (r21-mv a) (r21-mv b) c d))
(defmethod r21-gf4 ((a r21-m1) (b r21-m2) (c integer) d) (+ (* 2 (r21-mv a)) (* 3 (r21-mv b)) c d))
(defgeneric r21-gf6 (a b c d e f))
(defmethod r21-gf6 ((a r21-m0) b c d e f) (+ (r21-mv a) b c d e f))
(defmethod r21-gf6 ((a r21-m1) (b r21-m0) c d e f) (+ (r21-mv a) (r21-mv b) c d e f))

(defclass r21-eqc () ((v :initarg :v :initform 1 :reader r21-eqv)))
(defparameter *r21-sentinel* (make-instance 'r21-eqc :v 99))
(defgeneric r21-eql-num (x))
(defmethod r21-eql-num ((x (eql 0.0d0))) 100.0d0)
(defmethod r21-eql-num ((x float)) (+ x 1.0d0))
(defmethod r21-eql-num ((x integer)) (+ x 2))
(defgeneric r21-eql-inst (a b))
(defmethod r21-eql-inst ((a (eql *r21-sentinel*)) (b r21-eqc)) (+ 1000 (r21-eqv b)))
(defmethod r21-eql-inst ((a r21-eqc) (b r21-eqc)) (+ (r21-eqv a) (r21-eqv b)))

(defgeneric r21-bi2 (a b))
(defmethod r21-bi2 ((a vector) (b vector)) (+ (length a) (length b)))
(defmethod r21-bi2 ((a array) (b array)) (+ (array-total-size a) (array-total-size b)))
(defmethod r21-bi2 ((a string) (b string)) (+ (length a) (length b) 1))
(defmethod r21-bi2 ((a stream) (b pathname)) (if (and a b) 7 0))

(define-method-combination r21-weighted ()
  ((primary () :required t))
  (:arguments &whole all-args)
  `(+ (length ,all-args) ,@(mapcar (lambda (m) `(call-method ,m)) primary)))
(defclass r21-mc0 () ((v :initarg :v :initform 1 :reader r21-mcv)))
(defclass r21-mc1 (r21-mc0) ((w :initarg :w :initform 2 :reader r21-mcw)))
(defgeneric r21-mc-plus (o &rest nums) (:method-combination +))
(defmethod r21-mc-plus + ((o r21-mc0) &rest nums) (let ((t0 (r21-mcv o))) (dolist (n nums t0) (incf t0 n))))
(defmethod r21-mc-plus + ((o r21-mc1) &rest nums) (+ (r21-mcw o) (length nums)))
(defgeneric r21-mc-wt (o a b) (:method-combination r21-weighted))
(defmethod r21-mc-wt ((o r21-mc0) a b) (+ (r21-mcv o) a b))
(defmethod r21-mc-wt ((o r21-mc1) a b) (+ (r21-mcw o) (* a 2) b))

(defclass r21-mi-cls ()
  ((a :initarg :a :initform 1 :accessor r21-mi-a)
   (b :initarg :b :initform 2 :accessor r21-mi-b)
   (shared :initarg :shared :initform 10 :allocation :class :accessor r21-mi-sh)))
(defmethod initialize-instance :around ((o r21-mi-cls) &rest args)
  (declare (ignore args))
  (call-next-method))
(defmethod initialize-instance :after ((o r21-mi-cls) &key (scale 1))
  (setf (r21-mi-a o) (* (r21-mi-a o) scale)))
(defclass r21-cc-x () ((a :initarg :a :initform 1 :accessor r21-cc-a)))
(defclass r21-cc-y () ((a :initarg :a :initform 1 :accessor r21-cc-a)
                       (z :initarg :z :initform 0 :accessor r21-cc-z)))

(defstruct r21-raw-st
  (z #C(1.5d0 2.5d0) :type (complex double-float))
  (x 3.25d0 :type double-float)
  (tag :ok))

(defstruct r21-tp-st (a 1 :type fixnum))
(defclass r21-tp-cl () ((a :initform 1)))

(deftype r21-range (lo hi) `(integer ,lo ,hi))
(deftype r21-u8-vec () '(simple-array (unsigned-byte 8) (*)))
(defstruct r21-st-base (a 0))
(defstruct (r21-st-sub (:include r21-st-base)) (b 1))

(define-condition r21-sig-a (condition) ((v :initarg :v :initform 1 :reader r21-sv)))
(define-condition r21-sig-b (condition) ((v :initarg :v :initform 2 :reader r21-sv)))

(let* ((raw24-1 (make-array 8))
       (raw24-2 (make-array 8))
       (acc-b (make-instance 'r21-acc-base :val 1))
       (acc-sub (make-instance 'r21-acc-sub :val 2))
       (kn-ob (make-instance 'r21-kn-b :x 4 :y 7))
       (m0 (make-instance 'r21-m0 :v 2))
       (m1 (make-instance 'r21-m1 :v 3))
       (m2 (make-instance 'r21-m2 :v 5))
       (hof-gf (vector #'r21-gf4 #'r21-gf6))
       (eq-insts (coerce (loop for i below 64 collect (make-instance 'r21-eqc :v i)) 'vector))
       (eq-b0 (make-instance 'r21-eqc :v 3))
       (bi-sv (vector 1 2 3 4))
       (bi-base (make-array 16 :element-type '(unsigned-byte 8) :initial-element 1))
       (bi-disp (make-array 8 :element-type '(unsigned-byte 8) :displaced-to bi-base :displaced-index-offset 2))
       (bi-m2 (make-array '(4 4) :initial-element 0))
       (bi-astr (make-array 8 :element-type 'character :fill-pointer 5 :adjustable t :initial-element #\a))
       (bi-pn (make-pathname :name "foo" :type "lisp"))
       (bi-st (make-string-output-stream))
       (mc-o1 (make-instance 'r21-mc1 :v 3 :w 5))
       (mi-ri (make-instance 'r21-mi-cls :a 2 :b 3))
       (cc-o (make-instance 'r21-cc-x :a 5))
       (raw-st (make-r21-raw-st))
       (tp-vals (vector 42 15.5d0 3/4 (make-r21-tp-st :a 5) (make-instance 'r21-tp-cl)
                        (make-string-input-stream "abc") (compile nil '(lambda (x) (+ x 1)))
                        (ash 1 90) "hi" :kw))
       (sv32 (coerce (loop for i below 32 collect i) 'simple-vector))
       (lst32 (loop for i below 32 collect (logand i #xff)))
       (ca (make-condition 'r21-sig-a :v 5))
       (cb (make-condition 'r21-sig-b :v 7))
       (fxv (make-array 256 :element-type 'fixnum :initial-element 1))
       (sfv (make-array 256 :element-type 'single-float :initial-element 1.5f0))
       (f1 (make-array 256 :element-type 'double-float :initial-element 1.25d0))
       (f2 (make-array 256 :element-type 'double-float :initial-element 2.5d0))
       (f3 (make-array 256 :element-type 'double-float :initial-element 0.75d0))
       (f4 (make-array 256 :element-type 'double-float :initial-element 0.5d0)))
  (dotimes (i 8)
    (setf (svref raw24-1 i) (make-r21-raw24 :a0 (float i 1d0) :u0 i :t3 i)
          (svref raw24-2 i) (make-r21-raw24 :a0 (float i 1d0) :u0 i :t3 i)))
  (dotimes (i 256)
    (setf (aref fxv i) (logxor (* i 17) 91)
          (aref sfv i) (float (+ 1 (mod (* i 13) 100)) 1.0f0)))

  ;; 71. defstruct deep :include non-constant initform thrash
  (row21 "clos21/defstruct-deep-include-nonconst-initform-thrash" 3000
    (let ((o (make-r21-l3 :f s)))
      (+ (car (r21-l3-a o)) (car (r21-l3-b o)) (r21-l3-c o) (r21-l3-f o))))

  ;; 72. defstruct raw24 equalp (>16 slots) and copy (>8 words)
  (row21 "clos21/defstruct-raw24-equalp-and-copy-gt8" 2000
    (let* ((idx (logand s 7))
           (x (svref raw24-1 idx))
           (y (svref raw24-2 idx))
           (c (copy-r21-raw24 x)))
      (+ (if (equalp x y) 1 0) (if (equalp c y) 2 0) (r21-raw24-t3 c))))

  ;; 73. GF accessor with :after/:around method disabling reader/writer cache
  (row21 "clos21/gf-accessor-with-after-around-method" 400
    (setf (r21-acc-writes acc-sub) 0)
    (let ((acc 0))
      (dotimes (i 64)
        (setf (r21-acc-val acc-b) (logand #xff (+ s i)))
        (setf (r21-acc-val acc-sub) (logand #xff (+ s i 1)))
        (incf acc (+ (r21-acc-val acc-b) (r21-acc-val acc-sub))))
      (logand #xffffff (+ acc (r21-acc-writes acc-sub)))))

  ;; 74. GF &key non-literal default & &aux method
  (row21 "clos21/gf-key-nonlit-default-and-aux-method" 400
    (let ((sum 0))
      (dotimes (i 64)
        (incf sum (r21-kn-op kn-ob :scale (+ 1 (logand (+ s i) 3)))))
      (logand #xffffff sum)))

  ;; 75. GF 4-arg multi-spec & 6-arg trampoline
  (row21 "clos21/gf-4arg-multi-spec-and-6arg-trampoline" 300
    (let ((sum 0)
          (f4 (svref hof-gf 0))
          (f6 (svref hof-gf 1)))
      (dotimes (i 64)
        (let ((k (logand (+ s i) 7)))
          (incf sum (funcall f4 m1 m2 k 1))
          (incf sum (r21-gf4 m0 m1 k 2))
          (incf sum (funcall f6 m1 m2 k 1 2 3))))
      (logand #xffffff sum)))

  ;; 76. GF eql boxed double-float & instance eql polymorphic
  (row21 "clos21/gf-eql-boxed-num-and-instance-eql-poly" 200
    (let ((fsum 0.0d0) (isum 0))
      (dotimes (i 64)
        (incf fsum (r21-eql-num (+ 1.25d0 (float (logand (+ s i) 15) 1.0d0))))
        (incf isum (r21-eql-inst (svref eq-insts i) eq-b0)))
      (logand #xffffff (+ (truncate fsum) isum))))

  ;; 77. GF 2-arg builtin sv, array-hdr, stream, pathname
  (row21 "clos21/gf-builtin-2arg-sv-array-hdr-stream-pathname" 250
    (let ((sum 0))
      (dotimes (i 64)
        (let ((x (if (evenp (+ s i)) bi-sv bi-disp)))
          (incf sum (r21-bi2 x bi-sv))
          (incf sum (r21-bi2 bi-m2 bi-m2))
          (incf sum (r21-bi2 bi-astr bi-astr))
          (incf sum (r21-bi2 bi-st bi-pn))))
      (logand #xffffff sum)))

  ;; 78. GF short method-combination &rest & long MC :arguments &whole
  (row21 "clos21/gf-short-mc-rest-and-long-mc-arguments" 250
    (let ((sum 0))
      (dotimes (i 64)
        (let ((k (logand (+ s i) 7)))
          (incf sum (r21-mc-plus mc-o1 k 2 3))
          (incf sum (r21-mc-wt mc-o1 k 4))))
      (logand #xffffff sum)))

  ;; 79. make-instance :around+:after, reinitialize-instance :class slot, change-class initargs
  (row21 "clos21/make-instance-reinit-change-class-slow-protocol" 100
    (let ((sum 0))
      (dotimes (i 32)
        (let* ((k (+ 1 (logand (+ s i) 7)))
               (o (make-instance 'r21-mi-cls :a k :b 3 :scale 2)))
          (reinitialize-instance mi-ri :a k :shared (+ k 1))
          (change-class cc-o 'r21-cc-y :z k)
          (incf sum (+ (r21-mi-a o) (r21-mi-a mi-ri) (r21-cc-z cc-o)))
          (change-class cc-o 'r21-cc-x)))
      (logand #xffffff sum)))

  ;; 80. slot-value on raw-slot defstruct with :c128 + :f64 + tagged slot (BUG)
  (row21 "clos21/slot-value-raw-struct-correctness-bug" 2000
    (let ((sum 0.0d0))
      (dotimes (i 64)
        (let ((v (+ 1.0d0 (float (logand (+ s i) 7) 1.0d0))))
          (setf (slot-value raw-st 'x) v)
          (incf sum (slot-value raw-st 'x))
          (unless (eq (slot-value raw-st 'tag) :ok)
            (error "Corrupted tagged slot after :c128: ~S" (slot-value raw-st 'tag)))))
      (logand #xffffff (truncate sum))))

  ;; 81. const typep & typecase on real/rational/struct/string-stream/compiled-fn/s128
  (row21 "clos21/typep-const-real-rational-struct-stream-and-typecase" 250
    (let ((acc 0))
      (dotimes (i 64)
        (let ((v (svref tp-vals (mod (+ s i) 10))))
          (when (typep v '(real 0.0d0 100.0d0)) (incf acc 1))
          (when (typep v '(rational 0 100)) (incf acc 2))
          (when (and (not (streamp v)) (typep v 'structure-object)) (incf acc 4))
          (when (typep v 'string-stream) (incf acc 8))
          (when (typep v 'compiled-function) (incf acc 16))
          (when (typep v '(signed-byte 128)) (incf acc 32))
          (incf acc (typecase v
                      ((real 0 50) 1)
                      (string-stream 3)
                      (structure-object 2)
                      (compiled-function 4)
                      (standard-object 5)
                      (string 6)
                      (symbol 7)
                      (integer 8)
                      (t 0)))))
      (logand #xffffff acc)))

  ;; 82. dynamic subtypep deftype/and/complex/struct & coerce fixnum/t/deftype/bounded-f64
  (row21 "clos21/subtypep-dyn-deftype-and-or-complex-and-coerce-fixnum-t" 250
    (let* ((k (logand s 15))
           (b1 (subtypep (list 'r21-range 0 (+ 50 k)) 'fixnum))
           (b2 (subtypep (list 'and (list 'integer 0 (+ 40 k)) (list 'integer k 100)) '(integer 0 100)))
           (b3 (subtypep (list 'complex (list 'integer 0 (+ 10 k))) '(complex rational)))
           (b4 (subtypep 'r21-st-sub 'r21-st-base))
           (v1 (coerce sv32 '(simple-array fixnum (*))))
           (v2 (coerce lst32 '(simple-array t (32))))
           (v3 (coerce lst32 'r21-u8-vec))
           (f1 (coerce (+ 1 k) '(double-float 0.0d0 1000.0d0))))
      (logand #xffffff (+ (if b1 1 0) (if b2 2 0) (if b3 4 0) (if b4 8 0)
                          (aref v1 k) (aref v2 k) (aref v3 k) (truncate f1)))))

  ;; 83. capturing handler-bind + prebuilt signal + multi-arg restart-case + with-condition-restarts
  (row21 "cond21/handler-bind-capturing-signal-and-multi-arg-restart-case" 150
    (let ((seen 0))
      (dotimes (i 32)
        (let ((k (logand (+ s i) 15)))
          (incf seen
                (restart-case
                    (with-condition-restarts ca (list (find-restart 'r21-pair ca))
                      (restart-case
                          (with-condition-restarts cb (list (find-restart 'r21-inner cb))
                            (handler-bind ((r21-sig-b (lambda (c) (incf seen (r21-sv c))))
                                           (r21-sig-a (lambda (c)
                                                        (incf seen (count-if (lambda (rr) (member (restart-name rr) '(r21-pair r21-fallback)))
                                                                             (compute-restarts c)))
                                                        (let ((r (find-restart 'r21-pair c)))
                                                          (when r (invoke-restart r (r21-sv c) k))))))
                              (signal cb)
                              (signal ca)
                              0))
                        (r21-inner (x) x)
                        (r21-inner2 () -1)))
                  (r21-pair (a b) (+ a b))
                  (r21-fallback () 0)))))
      (logand #xffffff seen)))

  ;; 84. untyped loop minmax fixnum/sf, for = then, 4x across & initially, float from..to no-by
  (row21 "loop21/untyped-minmax-fixnum-sf-for-eq-then-and-across-initially" 300
    (let* ((m1 (loop for i of-type fixnum from 0 below 256 maximize (aref fxv i)))
           (m2 (loop for x across sfv minimize x))
           (r1 (loop for i of-type fixnum below 256
                     for acc = (float (1+ (logand s 7)) 1.0d0) then (+ (* acc 0.99d0) 0.01d0)
                     finally (return acc)))
           (r2 (loop for a = (float (1+ (logand s 3)) 1.0d0) then (+ (* 0.5d0 a) (* 0.5d0 b))
                     and b = 2.0d0 then (- (* 1.01d0 b) (* 0.01d0 a))
                     repeat 256
                     finally (return (+ a b))))
           (s1 (loop with k of-type double-float = 0.0d0
                     for x across f1
                     initially (setq k 0.25d0)
                     sum (+ x k) of-type double-float))
           (s2 (loop for a across f1 for b across f2 for c across f3 for d across f4
                     sum (+ a b c d) of-type double-float))
           (s3 (loop for x of-type double-float from (float (logand s 3) 1.0d0) to 256.0d0
                     sum x of-type double-float)))
      (logand #xffffff (+ m1 (truncate m2) (truncate (* r1 100.0d0))
                          (truncate (* r2 10.0d0)) (truncate s1) (truncate s2) (truncate s3))))))

;;; ============================================================================
;;; 8. EVAL21 & IO21 — Eval/JIT, Format, Reader, Printer, Streams & Pathnames (12 rows)
;;; ============================================================================

(defclass r21-ev-box ()
  ((x :initarg :x :accessor r21-box-x)
   (y :initarg :y :accessor r21-box-y)))

(defstruct r21-pp-node name val)

(setf (logical-pathname-translations "R21LOG")
      '(("**;*.*.*" "/tmp/r21/**/*.*")))

(defvar *r21-ev-box* nil)
(defvar *r21-ev-v* nil)
(defvar *r21-ev-mat* nil)
(defvar *r21-ev-tree* nil)
(defvar *r21-ev-cnt-v* nil)
(defvar *r21-ev-cnt-ht* nil)

(let* ((ev-box (make-instance 'r21-ev-box :x 3 :y 5))
       (ev-v (vector 1 2 3))
       (ev-mat (make-array '(2 2) :initial-element 0))
       (ev-tree (list (list (list 1 2) 3) (list 4 5)))
       (ev-psym (make-symbol "R21-PL"))
       (ev-cnt-v (vector 0 0))
       (ev-cnt-ht (make-hash-table :test #'eq))
       (l-a (loop for i from 1 to 16 collect i))
       (l-b (loop for i from 10 to 25 collect i))
       (dyn-f (copy-seq "~16,8F|~16,2F|~12,4,3F"))
       (dyn-e (copy-seq "~16,6,2E|~15,4,2,0E"))
       (dyn-r (copy-seq "~36,8,'0R|~12,8,'0R|~7,10,'_R"))
       (lb-items '(alpha 10 beta 20 gamma 30 delta 40 epsilon 50 zeta 60))
       (flt-rat-str "1.2345678901234567d0 6.02214076d23 1.380649d-23 2.5d-100 1.75d150 355/113 -104348/33215 9.8765432109876543d-45")
       (rt-brack (let ((rt (copy-readtable nil)))
                   (set-macro-character #\[ (lambda (s c) (declare (ignore c)) (read-delimited-list #\] s t)) nil rt)
                   (set-macro-character #\] (get-macro-character #\) rt) nil rt)
                   rt))
       (wide-rd-in (concatenate 'string "(#12(1 2 3 4) #:unint-sym #P\"/usr/local/foo.lisp\" #\\Newline #\\Space #\\Tab #*0101101001011010 \"hi " (string (code-char #x03bb)) " world\" [10 20 30])"))
       (hex-syms-in "(alpha beta gamma delta epsilon zeta eta theta #x1a2b ff 100)")
       (pn-r21 (make-pathname :directory '(:absolute "tmp" "r21") :name "mod" :type "lisp"))
       (wstr-r21 (concatenate 'string "a\"b\\c" (string (code-char #x03bb)) "d\"e"))
       (big-rat (/ (+ (expt 10 24) 7) 3))
       (pot-sym (intern "12345" *package*))
       (code-tree (list 'defun 'compute '(x y)
                        (list 'let '((a (+ x 1)) (b (* y 2)))
                              (list 'cond '((> a b) (list a b))
                                    (list t (vector 1 2 3 (make-r21-pp-node :name 'k :val 42)))))))
       (in-txt "0123456789abcdefghijklmnopqrstuvwxyz0123456789:END-OF-STREAM-DATA")
       (sv-chars (coerce "abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ01" 'simple-vector))
       (dst-str (make-string 40))
       (fp-buf (make-array 80 :element-type 'character :adjustable t :fill-pointer 0))
       (pn-base (make-pathname :directory '(:absolute "usr" "local" "share" "src") :name "base" :type "lisp"))
       (pn-back (make-pathname :directory '(:relative :back :back "lib" "mod") :name "x" :type "fasl"))
       (log-buf "xxR21LOG:SRC;CORE;SUB;MOD.LISP.3yy"))

  ;; 85. eval with-accessors, with-simple-restart, ctypecase place, wifs :index place
  (row21 "eval21/eval-with-accessors-with-simple-restart-ctypecase-place-and-wifs-index" 60
    (setf *r21-ev-box* ev-box *r21-ev-v* ev-v (r21-box-x ev-box) 3)
    (let ((r1 (eval `(with-accessors ((a r21-box-x) (b r21-box-y)) *r21-ev-box* (+ a b ,s))))
          (r2 (eval `(let ((n ,s))
                       (with-simple-restart (r21-skip "skip")
                         (+ n 10)))))
          (r3 (eval `(let ((v *r21-ev-v*))
                       (setf (svref v 0) ,s)
                       (ctypecase (svref v 0)
                         (fixnum (+ (svref v 0) 7))
                         (string 0)))))
          (r4 (eval `(let ((v *r21-ev-v*))
                       (with-input-from-string (in "abcdef" :index (svref v 1))
                         (read-char in)
                         (read-char in))
                       (svref v 1)))))
      (logand #xffffff (+ r1 r2 r3 r4))))

  ;; 86. eval setf on (the ...), (apply #'aref ...), caaar/cdadr, CLOS accessor, symbol-plist
  (row21 "eval21/eval-setf-the-apply-caaar-clos-accessor-and-symbol-plist" 60
    (setf *r21-ev-box* ev-box *r21-ev-mat* ev-mat *r21-ev-tree* ev-tree)
    (let ((r1 (eval `(let ((x 0)) (setf (the fixnum x) (+ ,s 3)) x)))
          (r2 (eval `(let ((m *r21-ev-mat*) (idx '(1 1)))
                       (setf (apply #'aref m idx) (+ ,s 5))
                       (aref m 1 1))))
          (r3 (eval `(let ((tr *r21-ev-tree*))
                       (setf (caaar tr) ,s (cdadr tr) (list ,(1+ s)))
                       (+ (caaar tr) (cadadr tr)))))
          (r4 (eval `(let ((b *r21-ev-box*))
                       (setf (r21-box-x b) ,s)
                       (r21-box-x b))))
          (r5 (eval `(let ((sym ',ev-psym))
                       (setf (symbol-plist sym) (list :k ,s))
                       (getf (symbol-plist sym) :k)))))
      (logand #xffffff (+ r1 r2 r3 r4 r5))))

  ;; 87. eval short dotimes with push/pop/compound incf-decf/mv-setq/mv-list/nth-value
  (row21 "eval21/eval-loop-push-pop-incf-compound-and-mv-setq-list-nth" 40
    (setf *r21-ev-cnt-v* ev-cnt-v *r21-ev-cnt-ht* ev-cnt-ht
          (svref ev-cnt-v 0) 0 (gethash :k ev-cnt-ht) 100)
    (logand #xffffff
            (eval `(let ((acc nil) (q 0) (r 0) (tot 0) (v *r21-ev-cnt-v*) (ht *r21-ev-cnt-ht*))
                     (dotimes (i 24 tot)
                       (push (+ i ,s) acc)
                       (incf (svref v 0) 2)
                       (decf (gethash :k ht 0) 1)
                       (multiple-value-setq (q r) (floor (+ i ,s 10) 7))
                       (let ((ml (multiple-value-list (truncate (+ i ,s 5) 3)))
                             (nv (nth-value 1 (floor (+ i ,s 3) 5))))
                         (setq tot (+ tot (pop acc) q r (car ml) (cadr ml) nv
                                      (svref v 0) (gethash :k ht)))))))))

  ;; 88. eval loop repeat/downto/while/maximize/parallel-for/always
  (row21 "eval21/eval-loop-repeat-downto-while-maximize-and-parallel-for" 50
    (let ((r1 (eval `(let ((n ,s)) (loop repeat 12 sum (+ n 3)))))
          (r2 (eval `(let ((n ,s)) (loop for i from 16 downto 1 sum (+ i n)))))
          (r3 (eval `(let ((xs ',l-a) (n ,s))
                       (loop for x in xs while (< x 12) maximize (+ x n)))))
          (r4 (eval `(let ((xs ',l-a) (ys ',l-b) (n ,s))
                       (loop for a in xs for b in ys sum (+ a b n)))))
          (r5 (eval `(let ((xs ',l-a))
                       (if (loop for x in xs always (> x 0)) ,s 0)))))
      (logand #xffffff (+ r1 r2 r3 r4 r5))))

  ;; 89. eval over-budget >96 cons form & compile alternating lambda templates
  (row21 "eval21/eval-over-budget-form-and-compile-alternating-templates" 40
    (let* ((ev-res
             (eval `(let* ((a (+ ,s 1)) (b (+ a 2)) (c (+ b 3)) (d (+ c 4))
                           (e (+ d 5)) (f (+ e 6)) (g (+ f 7)) (h (+ g 8)))
                      (multiple-value-bind (q r) (floor (+ a b c d e f g h) 11)
                        (cond
                          ((= r 0) (+ q a)) ((= r 1) (+ q b)) ((= r 2) (+ q c))
                          ((= r 3) (+ q d)) ((= r 4) (+ q e)) ((= r 5) (+ q f))
                          ((= r 6) (+ q g)) ((= r 7) (+ q h)) ((= r 8) (+ q a b))
                          ((= r 9) (+ q c d)) (t (+ q e f)))))))
           (f1 (compile nil `(lambda (x) (+ (* x ,(+ s 1)) ,(+ s 2)))))
           (f2 (compile nil `(lambda (x &optional (y 3)) (let ((z (+ x y))) (- (* z ,(+ s 1)) 1))))))
      (logand #xffffff (+ ev-res (funcall f1 5) (funcall f2 4) (funcall f2 4 7)))))

  ;; 90. format high-prec ~F, width/exp ~E, non-pow2 ~R
  (row21 "io21/format-high-prec-f-width-exp-e-and-non-pow2-radix-r" 250
    (let* ((d1 (+ 3.141592653589793d0 (* s 0.00012345d0)))
           (d2 (+ 1.23456789d9 (* s 1234.5d0)))
           (d3 (+ 0.00456789d0 (* s 1.0d-5)))
           (s1 (format nil dyn-f d1 d2 d3))
           (s2 (format nil dyn-e d1 d2))
           (s3 (format nil dyn-r (+ 1000000 s) (+ 500000 s) (+ 99999 s))))
      (logand #xffffff (+ (sdigest21 s1) (sdigest21 s2) (sdigest21 s3)))))

  ;; 91. format logical block ~<...~:>, ~T, ~@*, ~@[...~], ~:@{...~}, wide literal control
  (row21 "io21/format-logical-block-goto-at-cond-tab-and-wide-control" 200
    (let* ((*print-right-margin* 32)
           (s1 (format nil "~:<[~;~@{~W~^, ~_~}~;]~:>" lb-items))
           (s2 (format nil "~A~16T~@[val=~D~]~28T~:*~A~&~:@{(~A:~D)~^ ~}"
                       "key" (if (evenp s) s nil) (list (list 'a s) (list 'b (+ s 1)) (list 'c (+ s 2)))))
           (s3 (format nil #.(concatenate 'string (string (code-char #x03b1))
                                          "=~D " (string (code-char #x03b2)) "=~A")
                       s "ok")))
      (logand #xffffff (+ (sdigest21 s1) (sdigest21 s2) (sdigest21 s3)))))

  ;; 92. read-from-string high-prec/extreme-exp floats & ratios with :preserve-whitespace
  (row21 "io21/read-high-prec-extreme-exp-floats-and-ratios-preserve-ws" 200
    (let ((pos 0) (len (length flt-rat-str)) (acc (logand s 255)))
      (loop while (< pos len) do
        (multiple-value-bind (val next)
            (read-from-string flt-rat-str nil :eof :start pos :preserve-whitespace t)
          (when (eq val :eof) (return))
          (setq pos next)
          (cond
            ((floatp val)
             (multiple-value-bind (sig exp) (integer-decode-float val)
               (setq acc (logand #xffffff (+ acc (logand sig #xffff) (logand exp #xff))))))
            ((rationalp val)
             (setq acc (logand #xffffff (+ acc (abs (numerator val)) (denominator val))))))))
      acc))

  ;; 93. read #12(...), #:sym, #P, wide #\/#*/*, custom macro-char, *read-base* 16
  (row21 "io21/read-sharp-vec-uninterned-pathname-wide-chars-bits-and-macro-char" 150
    (let* ((*readtable* rt-brack)
           (r1 (read-from-string wide-rd-in))
           (r2 (let ((*read-base* 16)) (read-from-string hex-syms-in))))
      (logand #xffffff (+ s
                          (length (first r1)) (aref (first r1) 11)
                          (length (symbol-name (second r1)))
                          (length (pathname-name (third r1)))
                          (char-code (fourth r1)) (char-code (fifth r1)) (char-code (sixth r1))
                          (length (seventh r1)) (bit (seventh r1) 1)
                          (length (eighth r1)) (length (ninth r1))
                          (length r2) (tenth r2) (nth 10 r2)))))

  ;; 94. printer *print-readably*, *print-case* :downcase, wide escapes, *print-pretty* code
  (row21 "io21/printer-print-readably-pretty-code-wide-strings-and-foreign-syms" 150
    (let ((s1 (let ((*print-readably* t) (*print-case* :downcase))
                (prin1-to-string (list pn-r21 wstr-r21 big-rat pot-sym #\Space #\Newline 'cl:car s))))
          (s2 (write-to-string code-tree :pretty t :right-margin 44 :lines 10)))
      (logand #xffffff (+ (if (> (length s1) 20) 1 0) (if (> (length s2) 20) 2 0) s))))

  ;; 95. streams predicates/close, echo-stream read-sequence/peek-char, sv write-sequence
  (row21 "io21/streams-predicates-close-echo-rw-seq-and-target-peek" 300
    (let* ((si (make-string-input-stream in-txt))
           (eo (make-string-output-stream))
           (ec (make-echo-stream si eo))
           (bc (make-broadcast-stream eo))
           (tw (make-two-way-stream ec bc))
           (pred-bits 0))
      (when (open-stream-p tw) (incf pred-bits 1))
      (when (input-stream-p tw) (incf pred-bits 2))
      (when (output-stream-p tw) (incf pred-bits 4))
      (unless (interactive-stream-p tw) (incf pred-bits 8))
      (when (stream-element-type tw) (incf pred-bits 16))
      (let* ((n1 (read-sequence dst-str ec :start 0 :end 32))
             (tgt (if (evenp s) #\: #\:))
             (pk (peek-char tgt ec nil #\Null))
             (ls (if (listen ec) 1 0))
             (c1 (read-char-no-hang ec nil #\Null)))
        (setf (fill-pointer fp-buf) 0)
        (with-output-to-string (ws fp-buf)
          (write-sequence sv-chars ws :start 0 :end 48)
          (when (fresh-line ws) (incf pred-bits 32))
          (unless (fresh-line ws) (incf pred-bits 64)))
        (close tw) (close bc) (close ec) (close eo) (close si)
        (logand #xffffff (+ pred-bits n1 (char-code pk) ls (char-code c1)
                            (length fp-buf) (length (get-output-stream-string eo)))))))

  ;; 96. pathnames :defaults, logical version parse/namestring, :back merge, :case :common (BUGS)
  (row21 "io21/pathnames-make-defaults-logical-version-and-back-merge" 200
    (let* ((p1 (make-pathname :name (if (evenp s) "alpha" "beta") :defaults pn-base))
           (p2 (make-pathname :name (if (evenp s) "alpha" "beta") :defaults pn-base))
           (lp (parse-namestring log-buf nil *default-pathname-defaults* :start 2 :end 32))
           (lns (namestring lp))
           (mg (merge-pathnames pn-back pn-base))
           (eq1 (equal p1 p2))
           (cm-name (pathname-name (make-pathname :name "FOO" :case :common) :case :common))
           (mg-log (merge-pathnames "sub;foo.lisp" (logical-pathname "R21LOG:SRC;"))))
      (logand #xffffff (+ (length lns)
                          (length (pathname-directory mg))
                          (if (integerp (pathname-version lp)) (pathname-version lp) 0)
                          (if eq1 1 0)
                          (length (pathname-name p1))
                          (if (string= cm-name "FOO") 16 0)
                          (if (equal (pathname-directory mg-log) '(:absolute "SRC" "SUB")) 32 0))))))

(dolist (b (nreverse *adv-benches*))
  (adv-run (car b) (cdr b)))
