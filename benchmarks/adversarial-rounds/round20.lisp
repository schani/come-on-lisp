;;;; Adversarial micro-benchmarks, round 20: COL, SBCL and compiled CLISP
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

(defmacro repeat20 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row20 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat20 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun bstr20 (s)
  (if (every (lambda (c) (typep c 'base-char)) s)
      (make-array (length s) :element-type 'base-char :initial-contents s)
      (make-array (length s) :element-type 'character :initial-contents s)))

(defun wstr20 (s)
  (make-array (length s) :element-type 'character :initial-contents s))

(defun fold20 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest20 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest20 (s)
  (let ((h 0))
    (dotimes (i (length s) h)
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP20 — Compiler, Type Specialization, Optimization & Codegen (9 rows)
;;; ============================================================================

(defstruct (r20-vrec (:type vector)) (a 1) (b 2) (c 3) (d 4))
(defstruct (r20-lrec (:type list)) (a 1) (b 2) (c 3) (d 4))

(declaim (inline r20-large-inline))
(defun r20-large-inline (x y z)
  (declare (type double-float x y z))
  (let* ((a (+ x y)) (b (- x z)) (c (* y z))
         (d (+ (* a b) (* b c))) (e (- (* c a) (* a d 0.01d0)))
         (f (+ (abs d) (abs e) 1.0d0))
         (g (/ (+ a b c) f))
         (h (+ (* g x) (* g y 0.5d0) (* g z 0.25d0)))
         (p (+ (* h h) (* a a 0.1d0) (* b b 0.1d0)))
         (q (- (* p 0.5d0) (* c 0.25d0)))
         (r (+ (if (> q 0.0d0) q (- q)) (* x 0.125d0)))
         (u (+ (* r 0.5d0) (* (+ a c) 0.25d0) (* (- b y) 0.125d0)))
         (v (+ (* u 0.75d0) (* (+ x z) 0.125d0) (* (- y z) 0.0625d0))))
    (declare (type double-float a b c d e f g h p q r u v))
    (+ v (* (+ a b c) 0.0625d0) (* (+ d e) 0.001d0))))

(let ((u64a (make-array 256 :element-type '(unsigned-byte 64)))
      (u64b (make-array 256 :element-type '(unsigned-byte 64)))
      (s64a (make-array 256 :element-type '(signed-byte 64)))
      (f64a (make-array 256 :element-type 'double-float))
      (f32a (make-array 256 :element-type 'single-float))
      (c128a (make-array 128 :element-type '(complex double-float)))
      (c64a (make-array 128 :element-type '(complex single-float)))
      (ch-arr (make-array 256 :element-type 'character :initial-element #\a))
      (bc-arr (make-array 256 :element-type 'base-char :initial-element #\a)))
  (dotimes (i 256)
    (setf (aref u64a i) (logand #xffffffffffffffff (+ #x9e3779b97f4a7c15 (* i #x100000001b3)))
          (aref u64b i) (logand #xffffffffffffffff (+ #xbf58476d1ce4e5b9 (* i #x94d049bb133111eb)))
          (aref s64a i) (- (logand #x3fffffffffffffff (+ 1000000000000 (* i 987654321))) #x1fffffffffffffff)
          (aref f64a i) (+ 1.25d0 (* (logand i 31) 0.25d0))
          (aref f32a i) (+ 1.25f0 (* (logand i 31) 0.25f0))
          (aref ch-arr i) (code-char (+ 65 (mod i 26)))
          (aref bc-arr i) (code-char (+ 97 (mod i 26)))))
  (dotimes (i 128)
    (setf (aref c128a i) (complex (+ 0.75d0 (* (logand i 15) 0.05d0)) (+ 0.35d0 (* (logand (+ i 3) 15) 0.04d0)))
          (aref c64a i) (complex (+ 0.75f0 (* (logand i 15) 0.05f0)) (+ 0.35f0 (* (logand (+ i 3) 15) 0.04f0)))))

  ;; 1. u64 boole/lognor/logorc1/logeqv + s64 high-bit dpb
  (defun r20-comp-u64-boole-dpb (ua ub sa seed)
    (declare (type (simple-array (unsigned-byte 64) (*)) ua ub)
             (type (simple-array (signed-byte 64) (*)) sa)
             (type (unsigned-byte 16) seed))
    (let ((acc 0) (n (length ua)))
      (declare (type (unsigned-byte 64) acc) (type fixnum n))
      (dotimes (i n)
        (let* ((u1 (aref ua i))
               (u2 (aref ub i))
               (sv (aref sa i))
               (b1 (logand #xffffffffffffffff (lognor u1 u2)))
               (b2 (logand #xffffffffffffffff (logorc1 u1 u2)))
               (b3 (logand #xffffffffffffffff (logeqv u1 u2)))
               (dp (dpb (the (unsigned-byte 15) (logand #x7fff (+ seed i))) (byte 15 48) sv)))
          (declare (type (unsigned-byte 64) u1 u2 b1 b2 b3) (type (signed-byte 64) sv dp))
          (setf acc (logand #xffffffffffffffff (logxor acc b1 b2 b3 (logand #xffffffffffffffff dp))))))
      (logand #xffffff (logxor acc (ash acc -32)))))

  (row20 "comp20/u64-boole-ops-and-s64-high-bit-dpb" 120
    (r20-comp-u64-boole-dpb u64a u64b s64a s))

  ;; 2. u64/s64 positive and bidirectional runtime ash
  (defun r20-comp-u64-s64-ash (ua sa k1 k2)
    (declare (type (simple-array (unsigned-byte 64) (*)) ua)
             (type (simple-array (signed-byte 64) (*)) sa)
             (type (integer 0 15) k1)
             (type (integer -15 15) k2))
    (let ((acc 0) (n (length ua)))
      (declare (type (unsigned-byte 64) acc) (type fixnum n))
      (dotimes (i n)
        (let* ((u (aref ua i))
               (sv (aref sa i))
               (a1 (the (unsigned-byte 64) (ash (the (unsigned-byte 48) (logand u #xffffffffffff)) k1)))
               (a2 (the (signed-byte 64) (ash (the (signed-byte 48) (ash sv -16)) k2)))
               (a3 (the (unsigned-byte 64) (ash (the (unsigned-byte 56) (logand u #xffffffffffffff)) 7))))
          (declare (type (unsigned-byte 64) u a1 a3) (type (signed-byte 64) sv a2))
          (setf acc (logand #xffffffffffffffff (logxor acc a1 (logand #xffffffffffffffff a2) a3)))))
      (logand #xffffff (logxor acc (ash acc -32)))))

  (row20 "comp20/u64-s64-runtime-pos-and-signed-ash" 150
    (r20-comp-u64-s64-ash u64a s64a (logand s 15) (- (logand s 15) 7)))

  ;; 3. Mixed float/fixnum rem and mod
  (defun r20-comp-mixed-rem-mod (da sa k)
    (declare (type (simple-array double-float (*)) da)
             (type (simple-array single-float (*)) sa)
             (type (integer 1 17) k))
    (let ((dacc 0.0d0) (sacc 0.0f0) (n (length da)))
      (declare (type double-float dacc) (type single-float sacc) (type fixnum n))
      (dotimes (i n)
        (let* ((d (aref da i))
               (sf (aref sa i))
               (r1 (rem (* d 5.0d0) k))
               (m1 (mod (* d 5.0d0) k))
               (r2 (rem (* sf 5.0f0) k))
               (m2 (mod (- i 64) d)))
          (declare (type double-float d r1 m1 m2) (type single-float sf r2))
          (incf dacc (+ r1 m1 m2))
          (incf sacc r2)))
      (logand #xffffff (+ (round (* dacc 10.0d0)) (round (* sacc 10.0f0))))))

  (row20 "comp20/mixed-float-fixnum-rem-and-mod" 150
    (r20-comp-mixed-rem-mod f64a f32a (+ 1 (logand s 15))))

  ;; 4. Mixed float/fixnum and u64/s64 min/max
  (defun r20-comp-mixed-minmax (da sa ua s64v k)
    (declare (type (simple-array double-float (*)) da)
             (type (simple-array single-float (*)) sa)
             (type (simple-array (unsigned-byte 64) (*)) ua)
             (type (simple-array (signed-byte 64) (*)) s64v)
             (type (integer -500 500) k))
    (let ((facc 0.0d0) (iacc 0) (n (length da)))
      (declare (type double-float facc) (type fixnum iacc n))
      (dotimes (i n)
        (let* ((m1 (min (aref da i) k))
               (m2 (max (aref sa i) k))
               (m3 (min (aref ua i) (aref s64v i))))
          (incf facc (+ (float m1 1d0) (float m2 1d0)))
          (setf iacc (logand #xffffff (+ iacc (logand #xffff m3))))))
      (logand #xffffff (+ iacc (round facc)))))

  (row20 "comp20/mixed-float-fixnum-and-u64-s64-min-max" 150
    (r20-comp-mixed-minmax f64a f32a u64a s64a (- (* s 4) 100)))

  ;; 5. c128/c64 const expt, signum, sqrt, and mixed division
  (defun r20-comp-cpx-expt-signum-sqrt (ca cb k d)
    (declare (type (simple-array (complex double-float) (*)) ca)
             (type (simple-array (complex single-float) (*)) cb)
             (type (integer 1 16) k)
             (type double-float d))
    (let ((acc #C(0.0d0 0.0d0)) (n (length ca)))
      (declare (type (complex double-float) acc) (type fixnum n))
      (dotimes (i n)
        (let* ((z128 (aref ca i))
               (z64 (aref cb i))
               (e1 (expt z128 2))
               (e2 (expt z64 3))
               (sg (signum z128))
               (sq (sqrt z128))
               (q1 (/ z128 k))
               (q2 (/ z64 d)))
          (declare (type (complex double-float) z128 e1 sg sq q1 q2)
                   (type (complex single-float) z64 e2))
          (setf acc (+ acc e1 sg sq q1 q2 (complex (float (realpart e2) 1d0) (float (imagpart e2) 1d0))))))
      (logand #xffffff (+ (fdigest20 (realpart acc)) (* 3 (fdigest20 (imagpart acc)))))))

  (row20 "comp20/c128-c64-const-expt-signum-sqrt-and-mixed-div" 120
    (r20-comp-cpx-expt-signum-sqrt c128a c64a (+ 1 (logand s 7)) (+ 1.5d0 (* (logand s 7) 0.25d0))))

  ;; 6. Local unboxing limits: 5-f64 MV return, 2-c128 MV return, 9-f64 args, and nested lambda call
  (defun r20-comp-local-unbox-limits (da ca)
    (declare (type (simple-array double-float (*)) da)
             (type (simple-array (complex double-float) (*)) ca))
    (let ((acc 0.0d0) (n (length ca)))
      (declare (type double-float acc) (type fixnum n))
      (labels ((ret5 (x)
                 (declare (type double-float x))
                 (values x (* x 2.0d0) (+ x 1.0d0) (* x 0.5d0) (- x 0.25d0)))
               (ret2c (z)
                 (declare (type (complex double-float) z))
                 (values (+ z #C(1.0d0 0.0d0)) (* z #C(0.5d0 0.5d0))))
               (sum9 (a0 a1 a2 a3 a4 a5 a6 a7 a8)
                 (declare (type double-float a0 a1 a2 a3 a4 a5 a6 a7 a8))
                 (+ a0 a1 a2 a3 a4 a5 a6 a7 a8))
               (pair-op (a b)
                 (declare (type double-float a b))
                 (+ (* a 1.5d0) (* b 0.5d0))))
        (let ((inner (lambda (x) (declare (type double-float x)) (pair-op x 1.25d0))))
          (dotimes (i n)
            (let ((x (aref da i)) (z (aref ca i)))
              (declare (type double-float x) (type (complex double-float) z))
              (multiple-value-bind (v0 v1 v2 v3 v4) (ret5 x)
                (multiple-value-bind (c0 c1) (ret2c z)
                  (let ((s9 (sum9 v0 v1 v2 v3 v4 x 1.0d0 2.0d0 3.0d0))
                        (in (the double-float (funcall inner x))))
                    (declare (type double-float s9 in))
                    (incf acc (+ s9 in (realpart c0) (imagpart c1))))))))))
      (fdigest20 acc)))

  (row20 "comp20/local-unbox-rejects-5vals-c128-mv-9fp-and-nested-lambda" 150
    (r20-comp-local-unbox-limits f64a c128a))

  ;; 7. LICM over float arith chains + GVN over fextremum, u64-minmax, and umulh
  (defun r20-comp-licm-fp-gvn-umulh (da ua ub a b c d)
    (declare (type (simple-array double-float (*)) da)
             (type (simple-array (unsigned-byte 64) (*)) ua ub)
             (type double-float a b c d))
    (let ((facc 0.0d0) (uacc 0) (n (length da)))
      (declare (type double-float facc) (type (unsigned-byte 64) uacc) (type fixnum n))
      (dotimes (i n)
        (let* ((inv (+ (sqrt (+ (* a b) (/ c d))) (/ (- a c) (+ b d))))
               (x (aref da i))
               (mn1 (min x 4.0d0)) (mn2 (min x 4.0d0))
               (u1 (aref ua i)) (u2 (aref ub i))
               (um1 (min u1 u2)) (um2 (min u1 u2))
               (hi1 (logand #xffffffffffffffff (ash (* u1 u2) -64)))
               (hi2 (logand #xffffffffffffffff (ash (* u1 u2) -64))))
          (declare (type double-float inv x mn1 mn2) (type (unsigned-byte 64) u1 u2 um1 um2 hi1 hi2))
          (incf facc (+ (* x inv) mn1 mn2))
          (setf uacc (logand #xffffffffffffffff (logxor uacc um1 um2 hi1 hi2)))))
      (logand #xffffff (+ (fdigest20 facc) (logand #xffffff uacc)))))

  (row20 "comp20/licm-float-arith-chains-and-gvn-fextremum-u64minmax-umulh" 200
    (r20-comp-licm-fp-gvn-umulh f64a u64a u64b (+ 2.5d0 (* s 0.1d0)) 3.25d0 4.5d0 1.75d0))

  ;; 8. defstruct (:type vector) / (:type list) accessors + large inline helper
  (defun r20-comp-typed-struct-inline (da seed)
    (declare (type (simple-array double-float (*)) da) (type fixnum seed))
    (let ((vr (make-r20-vrec :a seed :b 2 :c 3 :d 4))
          (lr (make-r20-lrec :a seed :b 5 :c 6 :d 7))
          (isum 0) (fsum 0.0d0))
      (declare (type fixnum isum) (type double-float fsum))
      (dotimes (i 128)
        (incf (r20-vrec-a vr) 1)
        (incf (r20-lrec-b lr) 1)
        (setf isum (logand #xffffff (+ isum (r20-vrec-a vr) (r20-vrec-c vr) (r20-lrec-b lr) (r20-lrec-d lr))))
        (incf fsum (r20-large-inline (aref da i) 1.5d0 0.75d0)))
      (logand #xffffff (+ isum (fdigest20 fsum)))))

  (row20 "comp20/defstruct-type-vector-list-and-inline-rest-large" 200
    (r20-comp-typed-struct-inline f64a s))

  ;; 9. u64 unbounded ceiling/round MV + (array character (*)) / (array base-char (*)) aref/setf
  (defun r20-comp-u64-ceil-arr1-char (ua ub cs bs)
    (declare (type (simple-array (unsigned-byte 64) (*)) ua ub)
             (type (array character (*)) cs)
             (type (array base-char (*)) bs))
    (let ((acc 0) (n (length ua)))
      (declare (type fixnum acc n))
      (dotimes (i n)
        (let ((u1 (aref ua i))
              (u2 (logior (aref ub i) 1)))
          (declare (type (unsigned-byte 64) u1 u2))
          (multiple-value-bind (q1 r1) (ceiling u1 u2)
            (multiple-value-bind (q2 r2) (round u1 u2)
              (let ((c1 (aref cs i)) (c2 (aref bs i)))
                (setf (aref cs i) c1 (aref bs i) c2)
                (setf acc (logand #xffffff (+ acc (logand #xff q1) (logand #xff r1)
                                              (logand #xff q2) (logand #xff r2)
                                              (char-code c1) (char-code c2)))))))))
      acc))

  (row20 "comp20/u64-unbounded-ceiling-round-mv-and-arr1-char-aref" 120
    (r20-comp-u64-ceil-arr1-char u64a u64b ch-arr bc-arr)))

;;; ============================================================================
;;; 2. GC20 — GC Widening, Old-Gen Barriers, Large Arrays, Structs & MV/Apply (9 rows)
;;; ============================================================================

(defstruct r20-mix8
  (x 0.0d0 :type double-float)
  a b c d e f g)

(declaim (notinline r20-prod8 r20-sum40 r20-sum-rest))
(defun r20-prod8 (x)
  (declare (type fixnum x))
  (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7)))

(defun r20-sum40 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
                  v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
                  v20 v21 v22 v23 v24 v25 v26 v27 v28 v29
                  v30 v31 v32 v33 v34 v35 v36 v37 v38 v39)
  (+ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
     v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
     v20 v21 v22 v23 v24 v25 v26 v27 v28 v29
     v30 v31 v32 v33 v34 v35 v36 v37 v38 v39))

(defun r20-sum-rest (&rest xs)
  (let ((acc 0))
    (dolist (x xs acc) (incf acc x))))

(let* ((alpha (code-char #x03b1))
       (old-sv-2mb (make-array 131072 :initial-element 0))
       (old-cons-20k (make-list 20000 :initial-element 1))
       (list50 (loop for i below 50 collect (+ i 1)))
       (list28 (loop for i below 28 collect (+ i 1)))
       (list20 (loop for i below 20 collect (+ i 1)))
       (sp-syms (loop for i below 50 collect (intern (format nil "*R20-SP-~D*" i))))
       (sp-vals (loop for i below 50 collect (+ i 1))))
  ;; Push old-sv-2mb and old-cons-20k into old-gen once
  (let ((churn 0))
    (dotimes (i 2000) (incf churn (length (make-array 64 :initial-element i)))))

  ;; 10. Widen base-strings that survived full GC with substantial live old-gen
  (row20 "gc20/widen-full-gc-survivor-base-strings-large-old-heap" 4
    (let ((ballast (make-array 256))
          (pool (make-array 24))
          (sum 0))
      (dotimes (i 256) (setf (svref ballast i) (make-array 512 :initial-element i)))
      (dotimes (i 24) (setf (svref pool i) (copy-seq "abcdefghijklmnopqrstuvwxyz012345")))
      ;; Churn enough to promote and trigger GC
      (dotimes (j 400)
        (let ((tmp (make-array 512 :initial-element j)))
          (incf sum (svref tmp 0))))
      (dotimes (i 24)
        (let ((st (svref pool i)))
          (setf (char st (logand (+ i s) 31)) alpha)
          (incf sum (char-code (char st (logand (+ i s) 31))))))
      (incf sum (svref (svref ballast 0) 0))
      (logand #xffffff sum)))

  ;; 11. Widen early-epoch promoted base-strings after subsequent minor GCs
  (row20 "gc20/widen-early-epoch-promoted-base-strings-across-minor-gcs" 6
    (let ((pool (make-array 24))
          (later (make-array 128))
          (sum 0))
      (dotimes (i 24) (setf (svref pool i) (copy-seq "0123456789abcdef0123456789abcdef")))
      ;; Minor GC #1 promotes pool
      (dotimes (j 600) (incf sum (car (cons j nil))))
      ;; Promote unrelated vectors across several minor GCs
      (dotimes (i 128)
        (setf (svref later i) (make-array 256 :initial-element (+ i s)))
        (when (zerop (logand i 15))
          (dotimes (j 400) (incf sum (car (cons j nil))))))
      (dotimes (i 24)
        (let ((st (svref pool i)))
          (setf (char st (logand (+ i s) 31)) alpha)
          (incf sum (char-code (char st (logand (+ i s) 31))))))
      (incf sum (svref (svref later 0) 0))
      (logand #xffffff sum)))

  ;; 12. Large live 256KB arrays surviving ephemeral 512KB allocations
  (row20 "gc20/large-512k-live-arrays-full-gc-mmap-thrash-copy16" 4
    (let ((live (make-array 4))
          (sum 0))
      (dotimes (i 4)
        (setf (svref live i) (make-array 32768 :element-type '(unsigned-byte 64) :initial-element (+ i s))))
      (dotimes (j 4)
        (let ((tmp (make-array 65536 :element-type '(unsigned-byte 64) :initial-element j)))
          (incf sum (logand #xffff (aref tmp 0)))))
      (dotimes (i 4) (incf sum (logand #xffff (aref (svref live i) 0))))
      (logand #xffffff sum)))

  ;; 13. Fixnum mutations across 64 pages of old-gen simple-vector interleaved with minor GCs
  (row20 "gc20/old-2mb-simple-vector-fixnum-mutation-mprotect-traps" 8
    (let ((sum 0))
      (dotimes (round 4)
        (do ((i (logand (+ s round) 15) (+ i 2048)))
            ((>= i 131072))
          (setf (svref old-sv-2mb i) (+ i s round))
          (incf sum (svref old-sv-2mb i)))
        (dotimes (j 2000)
          (let ((c (cons j (cons (+ j 1) nil))))
            (incf sum (car c)))))
      (logand #xffffff sum)))

  ;; 14. Mixed raw+tagged 8-slot struct graph GC scanning
  (row20 "gc20/ten-thousand-mixed-raw-tagged-8slot-structs-gc-scan" 6
    (let ((arr (make-array 1024))
          (sum 0))
      (dotimes (i 1024)
        (let ((prev (if (> i 0) (svref arr (1- i)) nil)))
          (setf (svref arr i)
                (make-r20-mix8 :x (float (+ i s) 1d0)
                               :a i :b (cons i s) :c prev :d (+ i 1) :e (+ i 2) :f (+ i 3) :g (+ i 4)))))
      (dotimes (j 1500)
        (let ((tmp (make-array 32 :initial-element j)))
          (incf sum (svref tmp 0))))
      (dotimes (i 1024)
        (incf sum (car (r20-mix8-b (svref arr i)))))
      (logand #xffffff sum)))

  ;; 15. multiple-value-call with 5 producers returning 40 values
  (row20 "gc20/mvcall-5-producers-40-values-heap-vector-alloc" 800
    (logand #xffffff
            (multiple-value-call #'r20-sum40
              (r20-prod8 s) (r20-prod8 (+ s 1)) (r20-prod8 (+ s 2))
              (r20-prod8 (+ s 3)) (r20-prod8 (+ s 4)))))

  ;; 16. apply with 3 leading args + 28-element list and runtime fn + 20-element list
  (row20 "gc20/apply-3leading-plus-28-list-args-double-walk-vec" 800
    (let ((fn (if (evenp s) #'r20-sum-rest #'r20-sum-rest)))
      (logand #xffffff (+ (apply #'r20-sum-rest s 1 2 list28)
                          (apply fn s 3 list20)))))

  ;; 17. progv binding 50 specials + inner read/write/churn + throw unwind
  (row20 "gc20/progv-50-specials-read-write-and-throw-unwind" 120
    (logand #xffffff
            (catch 'r20-sp-tag
              (progv sp-syms sp-vals
                (let ((acc 0) (s0 (first sp-syms)) (s49 (car (last sp-syms))))
                  (dotimes (i 32)
                    (set s0 (+ (symbol-value s0) 1))
                    (incf acc (+ (symbol-value s0) (symbol-value s49))))
                  (dotimes (j 64) (incf acc (car (cons j nil))))
                  (throw 'r20-sp-tag acc))))))

  ;; 18. Old cons list young-car mutations + values-list of 50 values
  (row20 "gc20/old-40k-cons-list-young-cdr-mutations-and-values-list-50" 15
    (let ((sum 0) (p old-cons-20k) (idx 0))
      (do () ((null p))
        (when (zerop (logand idx 255))
          (rplaca p (cons idx s)))
        (let ((v (car p)))
          (incf sum (if (consp v) (car v) v)))
        (setq p (cdr p) idx (1+ idx)))
      (dotimes (k 80)
        (multiple-value-bind (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) (values-list list50)
          (incf sum (+ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9))))
      (logand #xffffff sum))))

;;; ============================================================================
;;; 3. ARR20 — Arrays & Vectors (9 rows)
;;; ============================================================================

(let* ((bc-fp (make-array 64 :element-type 'base-char :adjustable t :fill-pointer 0))
       (ch-fp (make-array 64 :element-type 'character :adjustable t :fill-pointer 0))
       (bt-fp (make-array 64 :element-type 'bit :adjustable t :fill-pointer 0))
       (u64-fp (make-array 64 :element-type '(unsigned-byte 64) :adjustable t :fill-pointer 0))
       (f64-fp (make-array 64 :element-type 'double-float :fill-pointer 64 :initial-element 1.5d0))
       (s64-fp (make-array 64 :element-type '(signed-byte 64) :fill-pointer 64 :initial-element -7))
       (u64-p2 (make-array 64 :element-type '(unsigned-byte 64) :fill-pointer 64 :initial-element 9))
       (c64-fp (make-array 64 :element-type '(complex single-float) :fill-pointer 64 :initial-element #C(1.0f0 2.0f0)))
       (u2-fp (make-array 64 :element-type '(unsigned-byte 2) :fill-pointer 64 :initial-element 2))
       (b2d-src (make-array '(64 32) :element-type 'bit :initial-element 0))
       (d1a (make-array 512 :element-type 'bit :displaced-to b2d-src :displaced-index-offset 17))
       (d1b (make-array 512 :element-type 'bit :displaced-to b2d-src :displaced-index-offset 600))
       (d2a (make-array '(16 32) :element-type 'bit :displaced-to b2d-src :displaced-index-offset 13))
       (d2b (make-array '(16 32) :element-type 'bit :displaced-to b2d-src :displaced-index-offset 657))
       (d2r (make-array '(16 32) :element-type 'bit :displaced-to b2d-src :displaced-index-offset 1200))
       (f64-adj (make-array 32 :element-type 'double-float :adjustable t :initial-element 1.0d0))
       (u2-2d (make-array '(6 8) :element-type '(unsigned-byte 2) :initial-element 1))
       (b5d-na (make-array '(2 2 2 2 4) :element-type 'bit :initial-element 0))
       (a3-ch (make-array '(4 4 4) :element-type 'character :initial-element #\a))
       (a3-bc (make-array '(4 4 4) :element-type 'base-char :initial-element #\b))
       (a3-bt (make-array '(4 4 4) :element-type 'bit :initial-element 0))
       (a3-u2 (make-array '(4 4 4) :element-type '(unsigned-byte 2) :initial-element 0))
       (a3-u64 (make-array '(4 4 4) :element-type '(unsigned-byte 64) :initial-element 0))
       (a3-c64 (make-array '(4 4 4) :element-type '(complex single-float) :initial-element #C(0.0f0 0.0f0)))
       (u8-rows (coerce (loop repeat 8 collect (make-array 16 :element-type '(unsigned-byte 8) :initial-element 5)) 'vector))
       (nested3d-u7 (loop repeat 4 collect (loop repeat 8 collect (loop for k below 8 collect k))))
       (a7d (make-array '(2 2 2 2 2 2 2) :element-type '(unsigned-byte 16) :initial-element 3))
       (a9d (make-array '(2 2 2 2 2 2 2 2 2) :element-type '(unsigned-byte 8) :initial-element 7))
       (hof7 (vector #'aref (lambda (v a i0 i1 i2 i3 i4 i5 i6) (setf (aref a i0 i1 i2 i3 i4 i5 i6) v))
                     #'array-row-major-index #'array-in-bounds-p)))
  (dotimes (i 2048) (setf (row-major-aref b2d-src i) (logand (logxor i (ash i -3)) 1)))

  ;; 19. vector-push and vector-push-extend on base-char, character, bit, and u64
  (row20 "arr20/vector-push-and-vpe-char-bchar-bit-u64" 300
    (setf (fill-pointer bc-fp) 0 (fill-pointer ch-fp) 0
          (fill-pointer bt-fp) 0 (fill-pointer u64-fp) 0)
    (let ((c (code-char (+ 65 (mod s 26)))))
      (dotimes (i 32)
        (vector-push c bc-fp)
        (vector-push c ch-fp)
        (vector-push (logand i 1) bt-fp)
        (vector-push-extend (+ i s) u64-fp 16)))
    (logand #xffffff (+ (fill-pointer bc-fp) (fill-pointer ch-fp) (fill-pointer bt-fp)
                        (logand #xffff (aref u64-fp 31)))))

  ;; 20. vector-pop on f64, s64, u64, c64, and u2 fill-pointer vectors
  (row20 "arr20/vector-pop-f64-s64-u64-c64-u2" 300
    (setf (fill-pointer f64-fp) 32 (fill-pointer s64-fp) 32
          (fill-pointer u64-p2) 32 (fill-pointer c64-fp) 32 (fill-pointer u2-fp) 32)
    (let ((sum 0))
      (dotimes (i 32)
        (incf sum (+ (truncate (vector-pop f64-fp))
                     (vector-pop s64-fp)
                     (logand #xff (vector-pop u64-p2))
                     (truncate (realpart (vector-pop c64-fp)))
                     (vector-pop u2-fp))))
      (logand #xffffff sum)))

  ;; 21. make-array with constant compound (integer 0 255), (mod 256), (integer -128 127), short-float, standard-char
  (row20 "arr20/make-array-const-compound-integer-mod-shortfloat-stdchar" 300
    (let ((a1 (make-array 64 :element-type '(integer 0 255) :initial-element (logand s #xff)))
          (a2 (make-array 64 :element-type '(mod 256) :initial-element 3))
          (a3 (make-array 64 :element-type '(integer -128 127) :initial-element -1))
          (a4 (make-array 32 :element-type 'short-float :initial-element 1.0f0))
          (a5 (make-array 32 :element-type 'standard-char :initial-element #\a)))
      (logand #xffffff (+ (aref a1 0) (aref a2 0) (aref a3 0) (truncate (aref a4 0)) (char-code (aref a5 0))))))

  ;; 22. make-array 2D/3D adjustable and runtime :adjustable boolean flag
  (row20 "arr20/make-array-2d-3d-4d-adjustable-and-dyn-adj-flag" 300
    (let ((flag (evenp s)))
      (let ((a2 (make-array '(8 8) :element-type 'double-float :adjustable t :initial-element 1.0d0))
            (a3 (make-array '(2 4 4) :element-type '(unsigned-byte 16) :adjustable t :initial-element 5))
            (a1 (make-array 32 :element-type '(unsigned-byte 8) :adjustable flag :initial-element 1)))
        (logand #xffffff (+ (truncate (aref a2 7 7)) (aref a3 1 3 3) (aref a1 0))))))

  ;; 23. bit-and/bit-xor/bit-ior in-place on 1D & 2D bit arrays displaced to 2D bit array
  (row20 "arr20/bit-ops-displaced-to-2d-and-2level-2d-in-place" 300
    (bit-and d1a d1b t)
    (bit-xor d2a d2b t)
    (bit-ior d2a d2b d2r)
    (logand #xffffff (+ (aref d1a (logand s 63)) (* 3 (aref d2a 3 7)) (* 5 (aref d2r 3 7)))))

  ;; 24. adjust-array with :element-type + :initial-element (no disp), 2D u2, and 5D bit
  (row20 "arr20/adjust-array-et-ie-no-disp-and-u2-1d-2d-5d-bit" 250
    (let ((r1 (adjust-array f64-adj 64 :element-type 'double-float :initial-element 2.0d0))
          (r2 (adjust-array u2-2d '(8 10) :initial-element 2))
          (r3 (adjust-array b5d-na '(2 2 2 3 4) :initial-element 1)))
      (adjust-array r1 32)
      (logand #xffffff (+ (truncate (aref r1 0)) (aref r2 7 9) (aref r3 1 1 1 2 3)))))

  ;; 25. 3D (setf aref) on character, base-char, bit, u2, u64, c64
  (row20 "arr20/setf-aref-3d-4d-char-bchar-bit-u2-u64-c64-c128" 250
    (let ((ch (code-char (+ 65 (mod s 26))))
          (sum 0))
      (dotimes (i 4)
        (dotimes (j 4)
          (let ((k (logand (+ i j s) 3)))
            (setf (aref a3-ch i j k) ch
                  (aref a3-bc i j k) ch
                  (aref a3-bt i j k) (logand k 1)
                  (aref a3-u2 i j k) (logand k 3)
                  (aref a3-u64 i j k) (+ i j k s)
                  (aref a3-c64 i j k) (complex (float i 1f0) (float j 1f0)))
            (incf sum (+ (char-code (aref a3-ch i j k)) (aref a3-u2 i j k))))))
      (logand #xffffff (+ sum (logand #xff (aref a3-u64 1 1 1))))))

  ;; 26. make-array :initial-contents 2D cross-type rows & 3D narrow u7
  (row20 "arr20/make-array-ic-2d-3d-cross-type-rows-and-narrow-u7-u15" 200
    (let ((a1 (make-array '(8 16) :element-type 't :initial-contents u8-rows))
          (a2 (make-array '(8 16) :element-type '(unsigned-byte 32) :initial-contents u8-rows))
          (a3 (make-array '(4 8 8) :element-type '(unsigned-byte 7) :initial-contents nested3d-u7)))
      (logand #xffffff (+ (aref a1 3 4) (aref a2 5 6) (aref a3 2 3 4)))))

  ;; 27. HOF 7D aref/aset/rmi/inbounds, direct 9D aref, and 70-arg (vector ...)
  (row20 "arr20/hof-7d-aref-aset-rmi-inbounds-9d-direct-and-vector-70" 400
    (let ((f-a (svref hof7 0)) (f-s (svref hof7 1)) (f-r (svref hof7 2)) (f-i (svref hof7 3))
          (b (logand s 1))
          (v70 (vector 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19
                       20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39
                       40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59
                       60 61 62 63 64 65 66 67 68 s)))
      (funcall f-s (+ s 1) a7d b 0 1 0 1 0 1)
      (logand #xffffff (+ (funcall f-a a7d b 0 1 0 1 0 1)
                          (funcall f-r a7d b 0 1 0 1 0 1)
                          (if (funcall f-i a7d b 0 1 0 1 0 1) 1 0)
                          (aref a9d b 0 1 0 1 0 1 0 1)
                          (svref v70 69))))))

;;; ============================================================================
;;; 4. STR20 — Strings & Characters (9 rows)
;;; ============================================================================

(let* ((alpha (code-char #x03b1))
       (greek-a (code-char #x0391))
       (b200-a (concatenate 'string (make-string 160 :element-type 'base-char :initial-element #\a) "abcdefghij" (make-string 30 :element-type 'base-char :initial-element #\z)))
       (b200-b (concatenate 'string (make-string 160 :element-type 'base-char :initial-element #\a) "abcdefghiK" (make-string 30 :element-type 'base-char :initial-element #\z)))
       (w-lead1 (concatenate 'string (string alpha) (make-string 240 :element-type 'base-char :initial-element #\a) "xyz"))
       (w-lead2 (concatenate 'string (string greek-a) (make-string 240 :element-type 'base-char :initial-element #\A) "xyZ"))
       (b6k (make-string 6144 :element-type 'base-char :initial-element #\m))
       (cap-src (bstr20 "hello-world_foo.bar/baz:qux,one;two three-four_five.six/seven:eight,nine;ten hello-world_foo.bar/baz:qux,one;two three-four_five.six/seven:eight,nine;ten"))
       (cap-lat1 (concatenate 'string (make-string 180 :element-type 'base-char :initial-element #\a) (string (code-char #x00ff)) " hello world"))
       (bag-list (list #\Space #\Tab #\_ #\- #\. #\, #\; #\: #\/ #\!))
       (bag-vec (coerce bag-list 'vector))
       (trim-s (bstr20 " _-.,;:/!hello-middle-core!/:;,.-_ "))
       (uni-bag36 (coerce (loop for i below 36 collect (code-char (+ #x03b1 i))) 'string))
       (trim-u (concatenate 'string (string alpha) (string (code-char #x03b2)) "core-word" (string (code-char #x03c0))))
       (dec1500 (make-string 1500 :element-type 'base-char :initial-element #\7))
       (hex24 (bstr20 "deadbeef123456789abcdef0"))
       (rad7-j (bstr20 "6543210654321065432109zz"))
       (rad36-j (bstr20 "ZZZZ9999AAAA1111BBBB!!"))
       (adj-s (make-array 24 :element-type 'base-char :adjustable t :fill-pointer 24 :initial-contents "xx__token__yy__token__zz"))
       (disp-s (make-array 20 :element-type 'base-char :displaced-to adj-s :displaced-index-offset 2))
       (h-cne (vector #'char-not-equal #'char/=))
       (f-dcp #'digit-char-p)
       (f-dc #'digit-char)
       (h-chars (vector #\0 #\9 #\a #\f #\z)))

  ;; 28. String order subrange >64 chars (128-char slice)
  (row20 "str20/string-order-subrange-gt64-double-unwrap" 1200
    (let ((st (+ 40 (logand s 3))))
      (logand #xffffff
              (+ (if (string< b200-a b200-b :start1 st :end1 (+ st 136) :start2 st :end2 (+ st 136)) 1 0)
                 (if (string<= b200-a b200-b :start1 st :end1 (+ st 136) :start2 st :end2 (+ st 136)) 2 0)
                 (or (string/= b200-a b200-b :start1 st :end1 (+ st 136) :start2 st :end2 (+ st 136)) 0)
                 (if (string-lessp b200-a b200-b :start1 st :end1 (+ st 136) :start2 st :end2 (+ st 136)) 4 0)
                 (or (string-not-equal b200-a b200-b :start1 st :end1 (+ st 136) :start2 st :end2 (+ st 136)) 0)))))

  ;; 29. Wide CI string comparison with leading non-ASCII + 240-char ASCII tail
  (row20 "str20/wide-ci-leading-nonascii-disables-neon-ascii-tail" 1200
    (logand #xffffff
            (+ (if (string-equal w-lead1 w-lead2) 1 0)
               (if (string-lessp w-lead1 w-lead2) 2 0)
               (or (string-not-equal w-lead1 w-lead2) 0))))

  ;; 30. string-upcase/downcase/capitalize/trim on >4096 char base-strings + char designators
  (row20 "str20/string-case-trim-gt4096-double-write-and-char-upcase" 80
    (let ((u (string-upcase b6k))
          (d (string-downcase b6k))
          (tr (string-trim " " b6k))
          (cu (string-upcase (code-char (+ 97 (mod s 26)))))
          (cd (string-downcase (code-char (+ 65 (mod s 26))))))
      (logand #xffffff (+ (char-code (char u 100)) (char-code (char d 100))
                          (length tr) (char-code (char cu 0)) (char-code (char cd 0))))))

  ;; 31. nstring-capitalize on punctuation-heavy base-string + string-capitalize subrange with #x00FF
  (row20 "str20/nstring-capitalize-base-no-lut-and-subrange-widen-retry" 300
    (let ((cp (copy-seq cap-src))
          (c2 (string-capitalize cap-lat1 :start 10 :end 190)))
      (nstring-capitalize cp)
      (logand #xffffff (+ (sdigest20 cp) (char-code (char c2 180))))))

  ;; 32. string-trim with runtime 10-char list/vector bags + constant 36-char Unicode bag
  (row20 "str20/string-trim-runtime-8char-list-vec-bag-and-gt32-uni-bag" 500
    (let ((t1 (string-trim bag-list trim-s))
          (t2 (string-left-trim bag-vec trim-s))
          (t3 (string-right-trim bag-list trim-s))
          (t4 (string-trim uni-bag36 trim-u)))
      (logand #xffffff (+ (sdigest20 t1) (length t2) (length t3) (sdigest20 t4)))))

  ;; 33. parse-integer 1500-digit decimal, 24-digit hex, and radix 7/36 with :junk-allowed t
  (row20 "str20/parse-integer-gt1024-digits-rad7-36-junk-and-hex24" 100
    (let ((v1 (parse-integer dec1500))
          (v2 (parse-integer hex24 :radix 16))
          (v3 (parse-integer rad7-j :radix 7 :junk-allowed t))
          (v4 (parse-integer rad36-j :radix 36 :junk-allowed t)))
      (logand #xffffff (+ (fold20 v1) (fold20 v2) (fold20 v3) (fold20 v4)))))

  ;; 34. 18-arg char</char-equal/char/= + HOF 8-arg char-not-equal
  (row20 "str20/char-cmp-18args-past-cm-cap-and-hof-7arg-char-not-equal" 800
    (let ((c0 (code-char (+ 96 (if (evenp s) 1 0))))
          (c17 (code-char (+ 114 (logand s 1))))
          (fn (svref h-cne (logand s 1))))
      (logand #xffffff
              (+ (if (char< c0 #\b #\c #\d #\e #\f #\g #\h #\i #\j #\k #\l #\m #\n #\o #\p #\q c17) 1 0)
                 (if (char-equal c0 #\A #\a #\A #\a #\A #\a #\A #\a #\A #\a #\A #\a #\A #\a #\A #\a #\A) 2 0)
                 (if (char/= c0 #\b #\c #\d #\e #\f #\g #\h #\i #\j #\k #\l #\m #\n #\o #\p #\q c17) 4 0)
                 (if (funcall fn c0 #\b #\c #\d #\e #\f #\g #\h) 8 0)))))

  ;; 35. (setf char) on adj/disp strings + short-literal string=/string-equal with :start1/:end1 on adj/disp
  (row20 "str20/setf-char-adj-disp-wt20-and-short-literal-start-end-adj" 1200
    (let ((ch (code-char (+ 97 (mod s 26)))))
      (setf (char adj-s 0) ch)
      (setf (char disp-s 0) #\_)
      (logand #xffffff (+ (char-code (char adj-s 0))
                          (if (string= adj-s "token" :start1 4 :end1 9) 1 0)
                          (if (string-equal disp-s "TOKEN" :start1 2 :end1 7) 2 0)))))

  ;; 36. HOF digit-char-p / digit-char across radices + name-char "U+03B1"
  (row20 "str20/name-char-unicode-uplus-and-hof-digit-char-p-digit-char" 1200
    (let* ((ch (svref h-chars (mod s 5)))
           (rad (case (mod s 3) (0 10) (1 16) (2 36)))
           (d (or (funcall f-dcp ch rad) 0))
           (dc (funcall f-dc (mod s rad) rad))
           (uc (name-char "U+03B1")))
      (logand #xffffff (+ d (char-code dc) (if (or (null uc) (eql uc alpha)) 1 0))))))

;;; ============================================================================
;;; 5. NUM20 — Numerics, Bignums, Ratios, Floats & Complex (9 rows)
;;; ============================================================================

(let* ((b384a (+ (ash 1 24500) (ash #x9e3779b97f4a7c15 12000) #x123456789abcdef1))
       (b384b (+ (ash 1 24490) (ash #xbf58476d1ce4e5b9 11900) #xfedcba9876543211))
       (b560  (+ (ash 1 35800) (ash #xdeadbeef12345678 18000) #x1122334455667789))
       (b280  (+ (ash 1 17900) (ash #x94d049bb133111eb 9000)  #x9988776655443321))
       (b128a (+ (ash 1 8180)  (ash #x123456789abcdef0 4000)  #xabcdef0123456789))
       (b128b (+ (ash 1 8176)  (ash #xfedcba9876543210 3900)  #x13579bdf2468ace1))
       (b140  (+ (ash 1 8950)  (ash #x9e3779b97f4a7c15 4400)  #x5a5a5a5a5a5a5a5b))
       (b96   (+ (ash 1 6100)  (ash #x5555555555555555 3000)  #x3333333333333333))
       (b128p (+ (ash 1 128) 7))
       (b256p (+ (ash 1 255) #x123456789abcdef0123456789abcdef1))
       (b1024p (+ (ash 1 1020) (ash #x9e3779b9 500) 77))
       (b80   (+ (ash 1 75) 13))
       (b300  (+ (ash 1 19100) (ash #x123456789abcdef0 9500) #x5555555555555555))
       (cmp-vals (vector 1.0d0 2.0d0 5/2 3.0d0 4.0d0)))

  ;; 37. Large 384-limb bignum multiply & squaring
  (row20 "num20/bignum-large-mul-and-square-384-limbs" 12
    (let ((sq (* (+ b384a s) (+ b384a s)))
          (pr (* (+ b384a s) b384b)))
      (logand #xffffff (+ (fold20 sq) (fold20 pr)))))

  ;; 38. Large 560-by-280 limb bignum truncate & rem
  (row20 "num20/bignum-large-div-rem-560-by-280-limbs-malloc" 10
    (multiple-value-bind (q r) (truncate (+ b560 s) b280)
      (let ((r2 (rem (+ b560 s 1) b280)))
        (logand #xffffff (+ (fold20 q) (fold20 r) (fold20 r2))))))

  ;; 39. 128-limb equal & 140-vs-96 unequal bignum gcd
  (row20 "num20/bignum-gcd-128-limbs-lehmer-per-iter-malloc" 8
    (let ((g1 (gcd (+ b128a (* s 17)) (+ b128b (* s 31))))
          (g2 (gcd (+ b140 (* s 13)) (+ b96 (* s 29)))))
      (logand #xffffff (+ (fold20 g1) (fold20 g2)))))

  ;; 40. Bignum expt >8192 bits + Gaussian ratio negative power
  (row20 "num20/bignum-expt-gt8192-bits-and-gaussian-ratio-neg-pow" 12
    (let ((e1 (expt 3 (+ 5500 (logand s 7))))
          (e2 (expt (+ b128p s) 66))
          (e3 (expt #C(3/5 4/7) -5)))
      (logand #xffffff (+ (fold20 e1) (fold20 e2) (fold20 (numerator (realpart e3)))))))

  ;; 41. expt on (complex rational) to float/ratio and integer to ratio
  (row20 "num20/expt-complex-rational-to-float-ratio-and-int-to-ratio" 300
    (let ((e1 (expt (complex (+ 3 (logand s 3)) 4) 0.5d0))
          (e2 (expt #C(1/2 3/4) 1/2))
          (e3 (expt (+ 5 (logand s 7)) 1/3))
          (e4 (expt 27 1/3)))
      (logand #xffffff (+ (fdigest20 (realpart e1)) (fdigest20 (realpart e2))
                          (fdigest20 e3) (fdigest20 e4)))))

  ;; 42. 1-arg log on positive bignums + 2-arg log with ratio base
  (row20 "num20/log-1arg-pos-bignum-and-2arg-ratio-base" 400
    (let ((l1 (log (+ b256p s)))
          (l2 (log (+ b1024p s)))
          (l3 (log (+ 123.45d0 s) 3/2))
          (l4 (log (+ 1000 s) 5/3)))
      (logand #xffffff (+ (fdigest20 l1) (fdigest20 l2) (fdigest20 l3) (fdigest20 l4)))))

  ;; 43. Mixed rem/mod/floor/round/ceiling across float, ratio, and bignum
  (row20 "num20/mixed-rem-mod-and-2arg-floor-round-float-ratio-bignum" 300
    (let ((r1 (rem (+ 17.5d0 (* s 0.25d0)) 3/7))
          (m1 (mod 22/7 (+ 1.25d0 (* (logand s 3) 0.25d0)))))
      (multiple-value-bind (q1 rem1) (floor (+ b80 s) 3/7)
        (multiple-value-bind (q2 rem2) (round (+ 19.25d0 (* s 0.25d0)) 5/6)
          (multiple-value-bind (q3 rem3) (ceiling (+ b80 s) 3.5d0)
            (declare (ignore rem1 rem2 rem3))
            (logand #xffffff (+ (round (* r1 100.0d0)) (round (* m1 100.0d0))
                                (fold20 q1) q2 (fold20 q3))))))))

  ;; 44. Mixed-precision complex arith (c128/c64/complex-rational/dfloat)
  (row20 "num20/mixed-precision-complex-arith-c128-c64-rational-float" 400
    (let* ((z128 (complex (+ 1.25d0 (* s 0.05d0)) 0.75d0))
           (z64 (complex (+ 1.5f0 (* (logand s 7) 0.05f0)) 0.5f0))
           (cr (complex (/ (+ 3 (logand s 3)) 5) 4/7))
           (a1 (+ z128 z64))
           (a2 (* z128 z64))
           (a3 (/ z128 z64))
           (a4 (+ z128 cr))
           (a5 (* cr 1.5d0))
           (a6 (/ cr 2.5d0))
           (a7 (/ z64 1.5d0)))
      (logand #xffffff (+ (fdigest20 (realpart a1)) (fdigest20 (realpart a2))
                          (fdigest20 (realpart a3)) (fdigest20 (realpart a4))
                          (fdigest20 (realpart a5)) (fdigest20 (realpart a6))
                          (fdigest20 (realpart a7))))))

  ;; 45. 10-arg numeric comparisons, 5-arg mixed ratio bailout, and large bignum ash >2047
  (row20 "num20/9arg-numeric-cmp-5arg-mixed-ratio-bail-and-ash-gt2047" 120
    (let ((c1 (< s (+ s 1) (+ s 2) (+ s 3) (+ s 4) (+ s 5) (+ s 6) (+ s 7) (+ s 8) (+ s 9)))
          (c2 (= s s s s s s s s s s))
          (c3 (< (svref cmp-vals 0) (svref cmp-vals 1) (svref cmp-vals 2) (svref cmp-vals 3) (svref cmp-vals 4)))
          (sh1 (ash (+ b300 s) 2500))
          (sh2 (ash (+ b300 s) -1000)))
      (logand #xffffff (+ (if c1 1 0) (if c2 2 0) (if c3 4 0) (fold20 sh1) (fold20 sh2))))))

;;; ============================================================================
;;; 6. SEQ20 — Sequences (8 rows)
;;; ============================================================================

(let* ((sv-strs (coerce (loop for i below 96 collect (format nil "key-~D" i)) 'vector))
       (sv-pairs (coerce (loop for i below 96 collect (cons i (+ i 10))) 'vector))
       (sv-base (coerce (loop for i below 128 collect i) 'vector))
       (disp-sv (make-array 96 :displaced-to sv-base :displaced-index-offset 7))
       (sym-text (coerce (loop for i below 96 collect (if (<= 60 i 63) (intern (format nil "M~D" (- i 60))) 'x)) 'vector))
       (sym-pat (vector 'm0 'm1 'm2 'm3))
       (str-pat (vector "key-60" "key-61" "key-62"))
       (txt-str (bstr20 "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaNEEDLEbbbbbbbbbbbbbbbb"))
       (txt-lst (loop for i below 96 collect (format nil "k~D" i)))
       (pat-lst (list "k60" "k61" "k62"))
       (lst220 (loop for i below 220 collect i))
       (disp-str-sv (make-array 64 :displaced-to sv-strs :displaced-index-offset 4))
       (fp-pair-sv (make-array 64 :adjustable t :fill-pointer 48 :initial-contents (loop for i below 64 collect (cons (mod i 11) i))))
       (sub-str (bstr20 "AbCdEfGhIjKlMnOpQrStUvWxYz0123456789AbCdEfGhIjKlMnOpQrStUvWxYz"))
       (s64-sub (let ((v (make-array 64 :element-type '(signed-byte 64))))
                  (dotimes (i 64 v) (setf (aref v i) (- i 32)))))
       (bv-src (make-array 128 :element-type 'bit :initial-element 0))
       (disp-bv (make-array 96 :element-type 'bit :displaced-to bv-src :displaced-index-offset 7))
       (u2-fp-src (make-array 96 :element-type '(unsigned-byte 2) :adjustable t :fill-pointer 64 :initial-element 0))
       (u8-fp-src (make-array 96 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 64 :initial-element 0))
       (u32-v (let ((v (make-array 96 :element-type '(unsigned-byte 32))))
                (dotimes (i 96 v) (setf (aref v i) (+ i 1)))))
       (u8-rep (make-array 128 :element-type '(unsigned-byte 8) :initial-element 0))
       (bv-rep (make-array 128 :element-type 'bit :initial-element 1))
       (u2-rep (make-array 124 :element-type '(unsigned-byte 2) :initial-element 2))
       (u64-rep (let ((v (make-array 96 :element-type '(unsigned-byte 64))))
                  (dotimes (i 96 v) (setf (aref v i) (+ i 1)))))
       (s32-base (let ((v (make-array 128 :element-type '(signed-byte 32))))
                   (dotimes (i 128 v) (setf (aref v i) (+ i 1)))))
       (disp-s32 (make-array 96 :element-type '(signed-byte 32) :displaced-to s32-base :displaced-index-offset 9))
       (u8-mul (make-array 32 :element-type '(unsigned-byte 8) :initial-element 2))
       (seq-types (vector 'list 'string 'bit-vector '(vector double-float))))
  (dotimes (i 128) (setf (sbit bv-src i) (logand i 1)))
  (dotimes (i 64)
    (setf (aref u2-fp-src i) (logand i 3)
          (aref u8-fp-src i) (mod i 11)))

  ;; 46. position on sv with equal/equalp/key and displaced sv
  (row20 "seq20/position-sv-equal-equalp-key-and-disp-sv" 300
    (logand #xffffff (+ (or (position "key-75" sv-strs :test #'equal) 0)
                        (or (position "KEY-75" sv-strs :test #'equalp) 0)
                        (or (position 75 sv-pairs :key #'car) 0)
                        (or (position 75 disp-sv) 0))))

  ;; 47. search on sv with eq/equal, string with equalp, and list with equal
  (row20 "seq20/search-sv-eq-equal-equalp-and-str-equalp" 250
    (logand #xffffff (+ (or (search sym-pat sym-text :test #'eq) 0)
                        (or (search str-pat sv-strs :test #'equal) 0)
                        (or (search "needle" txt-str :test #'equalp) 0)
                        (or (search pat-lst txt-lst :test #'equal) 0))))

  ;; 48. find-if / position-if-not with :key on sv + count-if on list range :from-end t
  (row20 "seq20/find-position-if-key-and-count-if-list-range" 300
    (let ((pred (if (evenp s) #'evenp #'oddp)))
      (logand #xffffff (+ (car (find-if #'evenp sv-pairs :key #'car))
                          (or (position-if-not #'minusp sv-pairs :key #'cdr) 0)
                          (count-if pred lst220 :start 8 :end 200 :from-end t)))))

  ;; 49. substitute/nsubstitute on displaced/fp sv with equal/key + substitute-if on string/s64
  (row20 "seq20/substitute-disp-sv-equal-key-and-sub-if-str-bit-s64" 200
    (let* ((fp-cp (make-array 48 :adjustable t :fill-pointer 48 :initial-contents fp-pair-sv))
           (r1 (substitute "X" "key-20" disp-str-sv :test #'equal))
           (r2 (nsubstitute '(0 . 0) 5 fp-cp :key #'car))
           (r3 (substitute-if #\_ #'upper-case-p sub-str))
           (r4 (substitute-if 0 #'evenp s64-sub)))
      (logand #xffffff (+ (length r1) (car (aref r2 5)) (char-code (char r3 0)) (aref r4 1)))))

  ;; 50. remove-if/delete-if on displaced bitvec / fp u2 + delete fp u8 :count + remove-if :from-end :count
  (row20 "seq20/remove-delete-if-disp-bit-u2-and-fp-delete-count" 200
    (let* ((u2-cp (make-array 64 :element-type '(unsigned-byte 2) :adjustable t :fill-pointer 64 :initial-contents u2-fp-src))
           (u8-cp (make-array 64 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 64 :initial-contents u8-fp-src))
           (r1 (remove-if #'zerop disp-bv))
           (r2 (delete-if #'zerop u2-cp))
           (r3 (delete 7 u8-cp :count 4))
           (r4 (remove-if #'evenp u32-v :from-end t :count 8)))
      (logand #xffffff (+ (length r1) (length r2) (length r3) (length r4)))))

  ;; 51. Cross-type replace (u8<->bit, u32<-u64) + (setf subseq) u8<-u2
  (row20 "seq20/replace-cross-type-bit-u2-u64-and-setf-subseq" 250
    (replace u8-rep bv-rep)
    (replace bv-rep u8-rep)
    (replace u32-v u64-rep)
    (setf (subseq u8-rep 4 128) u2-rep)
    (logand #xffffff (+ (aref u8-rep 10) (sbit bv-rep 10) (aref u32-v 10))))

  ;; 52. reduce logxor u32, mul u8 range, max s64, sum displaced s32
  (row20 "seq20/reduce-logxor-mul-max-typed-and-disp-int-sum" 400
    (logand #xffffff (+ (reduce #'logxor u32-v)
                        (reduce #'* u8-mul :start 2 :end 18)
                        (reduce #'max s64-sub)
                        (reduce #'+ disp-s32))))

  ;; 53. make-sequence with sized types and runtime type specifiers
  (row20 "seq20/make-sequence-sized-and-runtime-type-with-ie" 400
    (let* ((idx (logand s 3))
           (rt (svref seq-types idx))
           (iv (case idx (0 s) (1 #\a) (2 1) (3 1.5d0)))
           (m1 (make-sequence '(vector (unsigned-byte 16) 32) 32 :initial-element 7))
           (m2 (make-sequence '(simple-string 32) 32 :initial-element #\x))
           (m3 (make-sequence rt 32 :initial-element iv)))
      (logand #xffffff (+ (aref m1 0) (char-code (char m2 0)) (length m3))))))

;;; ============================================================================
;;; 7. LIST20 — Lists, Equalp Multi-D & Plists (7 rows)
;;; ============================================================================

(let* ((a2-f64 (make-array '(8 8) :element-type 'double-float :initial-element 1.5d0))
       (a2-f32 (make-array '(8 8) :element-type 'single-float :initial-element 1.5f0))
       (a2-src (make-array '(16 16) :element-type '(unsigned-byte 16) :initial-element 9))
       (a2-d1 (make-array '(8 8) :element-type '(unsigned-byte 16) :displaced-to a2-src :displaced-index-offset 5))
       (a2-d2 (make-array '(8 8) :element-type '(unsigned-byte 16) :displaced-to a2-src :displaced-index-offset 5))
       (a2-c1 (make-array '(4 4) :element-type '(complex double-float) :initial-element #C(1.0d0 2.0d0)))
       (a2-c2 (make-array '(4 4) :element-type '(complex double-float) :initial-element #C(1.0d0 2.0d0)))
       (ht-e1 (let ((h (make-hash-table :test #'eql))) (dotimes (i 16 h) (setf (gethash i h) (* i 3)))))
       (ht-e2 (let ((h (make-hash-table :test #'eql))) (dotimes (i 16 h) (setf (gethash i h) (* i 3)))))
       (v-u8 (make-array 64 :element-type '(unsigned-byte 8) :initial-element 1))
       (v-u32 (make-array 64 :element-type '(unsigned-byte 32) :initial-element 1))
       (v-s16 (make-array 64 :element-type '(signed-byte 16) :initial-element 5))
       (v-s32 (make-array 64 :element-type '(signed-byte 32) :initial-element 5))
       (v-bit (make-array 64 :element-type 'bit :initial-element 1))
       (v-c128 (make-array 32 :element-type '(complex double-float) :initial-element #C(1.5d0 2.5d0)))
       (v-c64 (make-array 32 :element-type '(complex single-float) :initial-element #C(1.5f0 2.5f0)))
       (sf-l1 (loop for i below 48 collect (float i 1f0)))
       (sf-l2 (loop for i below 48 collect (float (+ i 24) 1f0)))
       (pl-1 (loop for i below 48 collect (cons (format nil "k~D" i) i)))
       (pl-2 (loop for i below 48 collect (cons (format nil "k~D" (+ i 24)) i)))
       (l12 (loop for i below 12 collect (* i 7)))
       (l200 (loop for i below 200 collect (* i 3)))
       (al-str (loop for i below 32 collect (cons (format nil "k~D" i) i)))
       (al8-str (loop for i below 8 collect (cons (format nil "w~D" i) (format nil "R~D" i))))
       (t-str (list (list "w0" "W3" (list "w7" "miss")) (list "W1" (list "w5" "other"))))
       (al6-sym '((a . 1) (b . 2) (c . 3) (d . 4) (e . 5) (f . 6)))
       (long512 (loop for i below 512 collect i))
       (pl-sym (make-symbol "R20-PLIST"))
       (pl-keys (loop for i below 16 collect (intern (format nil "R20-PK~D" i))))
       (st-num (copy-tree '((1 . 2) . ((3 . 4) . (5 . 6))))))

  ;; 54. equalp on 2D f64/f32, displaced 2D, 2D c128, and equalp hash-tables
  (row20 "list20/equalp-2d-cross-type-disp-c128-and-hash-tables" 250
    (logand #xffffff (+ (if (equalp a2-f64 a2-f32) 1 0)
                        (if (equalp a2-d1 a2-d2) 2 0)
                        (if (equalp a2-c1 a2-c2) 4 0)
                        (if (equalp ht-e1 ht-e2) 8 0))))

  ;; 55. equalp on cross-type 1D typed vectors (u8 vs u32, s16 vs s32, bit vs u8, c128 vs c64)
  (row20 "list20/equalp-cross-type-typed-int-and-cpx-1d-vecs" 400
    (logand #xffffff (+ (if (equalp v-u8 v-u32) 1 0)
                        (if (equalp v-s16 v-s32) 2 0)
                        (if (equalp v-bit v-u8) 4 0)
                        (if (equalp v-c128 v-c64) 8 0))))

  ;; 56. Set ops: single-float intersection :test #'=, keyed union :test #'equal, asymmetric 12x200 nset-xor
  (row20 "list20/set-ops-sfloat-ratio-key-car-and-nset-xor-asym" 100
    (let ((r1 (intersection sf-l1 sf-l2 :test #'=))
          (r2 (union pl-1 pl-2 :key #'car :test #'equal))
          (r3 (nset-exclusive-or (copy-list l12) (copy-list l200) :test #'eql)))
      (logand #xffffff (+ (length r1) (* 3 (length r2)) (* 5 (length r3))))))

  ;; 57. member/assoc :test-not with :key #'car + adjoin with runtime :key & :test
  (row20 "list20/member-assoc-adjoin-test-not-key-and-user-pred" 300
    (let* ((kfn #'car)
           (tfn (lambda (a b) (string= a b)))
           (m1 (member "k0" al-str :key #'car :test-not #'equal))
           (a1 (assoc "k0" al-str :test-not #'string=))
           (ad (adjoin (cons "k99" 99) al-str :key kfn :test tfn)))
      (logand #xffffff (+ (length m1) (if a1 (cdr a1) 0) (length ad)))))

  ;; 58. sublis len-8 equalp base-strings + nsublis :test-not #'eq + keyed string-equal
  (row20 "list20/sublis-test-not-and-len8-equalp-base-strings" 250
    (let* ((ks (lambda (x) (if (stringp x) x "")))
           (r1 (sublis al8-str t-str :test #'equalp))
           (r2 (nsublis al6-sym (copy-tree '(a . b)) :test-not #'eq))
           (r3 (sublis al8-str t-str :key ks :test #'string-equal)))
      (logand #xffffff (+ (sdigest20 (caar r1)) (if (consp r2) 1 r2) (sdigest20 (caar r3))))))

  ;; 59. (last list 0) on 512-elem list + 6-arg nconc with interleaved NILs
  (row20 "list20/last-0-long-and-nconc-6lists-with-nils" 400
    (let* ((z (last long512 0))
           (nc (nconc (list 1 2 3) nil (list 4 5 6) nil (list 7 8) (list 9 s))))
      (logand #xffffff (+ (if z 1 0) (length nc) (car (last nc))))))

  ;; 60. Symbol plist get/(setf get)/remprop + runtime subst-if / nsubst-if-not with :key
  (row20 "list20/get-setf-get-remprop-plist-and-subst-if-runtime" 250
    (let ((sum 0)
          (pfn (if (evenp s) #'evenp #'oddp))
          (kfn (lambda (x) (if (integerp x) x 0))))
      (dolist (k pl-keys) (setf (get pl-sym k) s))
      (dolist (k pl-keys) (incf sum (or (get pl-sym k) 0)))
      (dolist (k pl-keys) (remprop pl-sym k))
      (let ((s1 (subst-if 0 pfn st-num :key kfn))
            (s2 (nsubst-if-not 0 pfn (copy-tree st-num) :key kfn)))
        (logand #xffffff (+ sum (if (consp s1) (car (car s1)) s1) (if (consp s2) 1 s2)))))))

;;; ============================================================================
;;; 8. HASH20 — Hash Tables & Packages (8 rows)
;;; ============================================================================

(defstruct r20-wide20
  (s0 0) (s1 1) (s2 2) (s3 3) (s4 4) (s5 5) (s6 6) (s7 7)
  (s8 8) (s9 9) (s10 10) (s11 11) (s12 12) (s13 13) (s14 14) (s15 15)
  (s16 16) (s17 0) (s18 18) (s19 19))

(defstruct r20-wide20-raw
  (f0 0.0d0 :type double-float) (f1 1.0d0 :type double-float)
  (f2 2.0d0 :type double-float) (f3 3.0d0 :type double-float)
  (f4 4.0d0 :type double-float) (f5 5.0d0 :type double-float)
  (f6 6.0d0 :type double-float) (f7 7.0d0 :type double-float)
  (f8 8.0d0 :type double-float) (f9 9.0d0 :type double-float)
  (f10 10.0d0 :type double-float) (f11 11.0d0 :type double-float)
  (f12 12.0d0 :type double-float) (f13 13.0d0 :type double-float)
  (f14 14.0d0 :type double-float) (f15 15.0d0 :type double-float)
  (f16 16.0d0 :type double-float) (f17 0.0d0 :type double-float)
  (f18 18.0d0 :type double-float) (f19 19.0d0 :type double-float))

(let* ((bv512-keys (let ((v (make-array 96)))
                     (dotimes (i 96 v)
                       (let ((b (make-array 512 :element-type 'bit :initial-element 0)))
                         (dotimes (j 8) (setf (sbit b (+ 160 j)) (logand (ash i (- j)) 1)))
                         (setf (svref v i) b)))))
       (bv-disp-base (let ((b (make-array 256 :element-type 'bit :initial-element 0)))
                       (dotimes (i 256 b) (setf (sbit b i) (logand (logxor i (ash i -3) (ash i -5)) 1)))))
       (bv-disp-keys (let ((v (make-array 32)))
                       (dotimes (i 32 v)
                         (setf (svref v i) (make-array 128 :element-type 'bit :displaced-to bv-disp-base :displaced-index-offset i)))))
       (ht-bv (let ((h (make-hash-table :test #'equal)))
                (dotimes (i 96) (setf (gethash (svref bv512-keys i) h) (+ i 1)))
                (dotimes (i 32) (setf (gethash (svref bv-disp-keys i) h) (+ i 100)))
                h))
       (ws20-keys (let ((v (make-array 96)))
                    (dotimes (i 96 v) (setf (svref v i) (make-r20-wide20 :s17 i)))))
       (ws20r-keys (let ((v (make-array 96)))
                     (dotimes (i 96 v) (setf (svref v i) (make-r20-wide20-raw :f17 (float i 1d0))))))
       (ht-ws20 (let ((h (make-hash-table :test #'equalp)))
                  (dotimes (i 96) (setf (gethash (svref ws20-keys i) h) (+ i 1)))
                  (dotimes (i 96) (setf (gethash (svref ws20r-keys i) h) (+ i 200)))
                  h))
       (a2-ch-keys (let ((v (make-array 32)))
                     (dotimes (i 32 v)
                       (let ((a (make-array '(4 4) :element-type 'base-char :initial-element #\a)))
                         (setf (aref a 0 0) (code-char (+ 65 (mod i 26)))
                               (aref a 3 3) (code-char (+ 97 (mod i 26))))
                         (setf (svref v i) a)))))
       (a2-u2-keys (let ((v (make-array 16)))
                     (dotimes (i 16 v)
                       (let ((a (make-array '(4 4) :element-type '(unsigned-byte 2) :initial-element 1)))
                         (setf (aref a 0 0) (logand i 3) (aref a 0 1) (logand (ash i -2) 3))
                         (setf (svref v i) a)))))
       (a2-f64-k (make-array '(4 4) :element-type 'double-float :initial-element 2.5d0))
       (a2-f32-k (make-array '(4 4) :element-type 'single-float :initial-element 2.5f0))
       (ht-2d (let ((h (make-hash-table :test #'equalp)))
                (dotimes (i 32) (setf (gethash (svref a2-ch-keys i) h) (+ i 1)))
                (dotimes (i 16) (setf (gethash (svref a2-u2-keys i) h) (+ i 100)))
                (setf (gethash a2-f64-k h) 999)
                h))
       (eql-keys (let ((v (make-array 96)))
                   (dotimes (i 32)
                     (setf (svref v i) (+ 0.5d0 i)
                           (svref v (+ i 32)) (- (+ 0.5d0 i))
                           (svref v (+ i 64)) (case (mod i 3)
                                                (0 (complex (+ 1.5f0 i) 2.5f0))
                                                (1 (complex (/ (+ i 1) 3) 2/5))
                                                (2 (/ (+ (ash 1 70) i) 3)))))
                   v))
       (ht-eql (let ((h (make-hash-table :test #'eql)))
                 (dotimes (i 96 h) (setf (gethash (svref eql-keys i) h) (+ i 1)))))
       (rat-probes (let ((v (make-array 64)))
                     (dotimes (i 64 v) (setf (svref v i) (/ (+ i 1) 8)))))
       (ht-rf (let ((h (make-hash-table :test #'equalp :size 16 :rehash-size 32)))
                (dotimes (i 64 h)
                  (setf (gethash (if (evenp i) (/ (float (+ i 1) 1d0) 8.0d0) (/ (float (+ i 1) 1f0) 8.0f0)) h) (+ i 1)))))
       (inc-eql (make-hash-table :test #'eql :size 256))
       (inc-eqp (make-hash-table :test #'equalp :size 256))
       (push-eq (make-hash-table :test #'equal :size 256))
       (pair-ks (coerce (loop for i below 64 collect (cons i (+ i 1))) 'vector)))

  ;; 61. equal HT: 512-bit bit-vectors differing in midword + displaced bit-vectors
  (row20 "hash20/equal-ht-bitvec-midword-collision-and-disp-bitvec" 30
    (let ((sum 0))
      (dotimes (i 96) (incf sum (or (gethash (svref bv512-keys i) ht-bv) 0)))
      (dotimes (i 32) (incf sum (or (gethash (svref bv-disp-keys i) ht-bv) 0)))
      (logand #xffffff sum)))

  ;; 62. equalp HT: 20-slot tagged & raw-double structs differing in slot 17
  (row20 "hash20/equalp-ht-wide-struct-slot16-collision-and-raw-slots" 25
    (let ((sum 0))
      (dotimes (i 96) (incf sum (or (gethash (svref ws20-keys i) ht-ws20) 0)))
      (dotimes (i 96) (incf sum (or (gethash (svref ws20r-keys i) ht-ws20) 0)))
      (logand #xffffff sum)))

  ;; 63. equalp HT: 2D base-char arrays, 2D u2 arrays, and cross-type 2D f64 vs f32
  (row20 "hash20/equalp-ht-2d-char-u2-and-cross-type-2d-arrays" 80
    (let ((sum 0))
      (dotimes (i 32) (incf sum (or (gethash (svref a2-ch-keys i) ht-2d) 0)))
      (dotimes (i 16) (incf sum (or (gethash (svref a2-u2-keys i) ht-2d) 0)))
      (incf sum (or (gethash a2-f32-k ht-2d) 0))
      (logand #xffffff sum)))

  ;; 64. eql HT: +/- double-floats, c64, complex-rational, and bignum ratios
  (row20 "hash20/eql-ht-cpx-sfloat-ratio-and-neg-dfloat-sign-collision" 60
    (let ((sum 0))
      (dotimes (i 96) (incf sum (or (gethash (svref eql-keys i) ht-eql) 0)))
      (logand #xffffff sum)))

  ;; 65. equalp HT: ratio vs double/single float probes + integer :rehash-size growth
  (row20 "hash20/equalp-ht-ratio-vs-float-and-int-rehash-size" 80
    (let ((sum 0))
      (dotimes (i 64) (incf sum (or (gethash (svref rat-probes i) ht-rf) 0)))
      (logand #xffffff sum)))

  ;; 66. (incf (gethash k ht 0)) on eql/equalp + (push v (gethash pair equal-ht))
  (row20 "hash20/incf-push-gethash-eql-equalp-and-cons-equal" 100
    (clrhash inc-eql) (clrhash inc-eqp) (clrhash push-eq)
    (dotimes (i 64)
      (incf (gethash i inc-eql 0))
      (incf (gethash i inc-eql 0))
      (incf (gethash i inc-eqp 0))
      (incf (gethash i inc-eqp 0))
      (push i (gethash (svref pair-ks i) push-eq)))
    (logand #xffffff (+ (gethash s inc-eql) (gethash s inc-eqp) (car (gethash (svref pair-ks s) push-eq))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (dolist (nm '("R20-P1" "R20-P2" "R20-P3" "R20-SI"))
    (when (find-package nm) (delete-package nm)))
  (let ((p1 (make-package "R20-P1" :use nil))
        (p2 (make-package "R20-P2" :use nil))
        (p3 (make-package "R20-P3" :use nil))
        (ps (make-package "R20-SI" :use nil)))
    (dotimes (i 64)
      (export (intern (format nil "P1-~D" i) p1) p1)
      (export (intern (format nil "P2-~D" i) p2) p2)
      (export (intern (format nil "P3-~D" i) p3) p3))
    (dotimes (i 32) (intern (format nil "SI-~D" i) ps))))

(let* ((p1 (find-package "R20-P1"))
       (p2 (find-package "R20-P2"))
       (p3 (find-package "R20-P3"))
       (ps (find-package "R20-SI"))
       (si-syms (loop for i below 32 collect (intern (format nil "SI-~D" i) ps)))
       (w-base (concatenate 'string "XX" (string (code-char #x03b1)) "P1-12" "YY"))
       (w-disp (make-array 6 :element-type 'character :displaced-to w-base :displaced-index-offset 2))
       (long160 (concatenate 'string (make-string 155 :element-type 'base-char :initial-element #\A) "12345")))

  ;; 67. Multi-package use-package/unuse-package + batch shadowing-import
  (row20 "hash20/pkg-use-multi-pkg-and-shadowing-import-batch" 40
    (let ((dst (make-package "R20-DST" :use nil)))
      (unwind-protect
           (progn
             (use-package (list p1 p2 p3) dst)
             (shadowing-import si-syms dst)
             (let ((hit (if (find-symbol "P2-10" dst) 1 0)))
               (unuse-package (list p1 p2 p3) dst)
               (logand #xffffff (+ hit (length (package-shadowing-symbols dst))))))
        (delete-package dst))))

  ;; 68. with-package-iterator across 3 packages + displaced wide & 160-char find-symbol/intern
  (row20 "hash20/pkg-w-p-i-multi-pkg-and-disp-wide-long-intern" 100
    (let ((cnt 0))
      (with-package-iterator (next (list p1 p2 p3) :external :internal :inherited)
        (loop (multiple-value-bind (more sym acc pkg) (next)
                (declare (ignore acc pkg))
                (unless more (return))
                (incf cnt (length (symbol-name sym))))))
      (let ((s1 (intern w-disp p1))
            (s2 (find-symbol w-disp p1))
            (s3 (intern long160 p1)))
        (logand #xffffff (+ cnt (if (eq s1 s2) 1 0) (length (symbol-name s3))))))))

;;; ============================================================================
;;; 9. CLOS20 — CLOS, Types, Coerce & Conditions (7 rows)
;;; ============================================================================

(defclass r20-u0 () ((v :initarg :v :initform 1 :accessor r20-uv)))
(defclass r20-u1 (r20-u0) ()) (defclass r20-u2 (r20-u0) ())
(defclass r20-u3 (r20-u0) ()) (defclass r20-u4 (r20-u0) ())
(defclass r20-u5 (r20-u0) ())

(defgeneric r20-gf2-mix (a b))
(defmethod r20-gf2-mix ((a r20-u0) (b integer)) (+ (r20-uv a) b))
(defmethod r20-gf2-mix ((a r20-u0) (b r20-u0)) (+ (r20-uv a) (r20-uv b)))
(defmethod r20-gf2-mix ((a r20-u1) (b r20-u2)) (+ (r20-uv a) (* 2 (r20-uv b))))

(defgeneric r20-gf1-eql (x))
(defmethod r20-gf1-eql ((x (eql :special))) 999)
(defmethod r20-gf1-eql ((x r20-u0)) (+ (r20-uv x) 1))

(defgeneric r20-gf3-eql (a b c))
(defmethod r20-gf3-eql ((a (eql :k)) b c) (declare (ignore b c)) 777)
(defmethod r20-gf3-eql ((a r20-u0) (b r20-u0) (c r20-u0)) (+ (r20-uv a) (r20-uv b) (r20-uv c)))

(defclass r20-big8 ()
  ((s1 :initarg :s1 :initform 1 :accessor r20-s1) (s2 :initarg :s2 :initform 2)
   (s3 :initarg :s3 :initform 3) (s4 :initarg :s4 :initform 4)
   (s5 :initarg :s5 :initform 5) (s6 :initarg :s6 :initform 6)
   (s7 :initarg :s7 :initform 7) (s8 :initarg :s8 :initform 8 :accessor r20-s8)))

(defclass r20-csi ()
  ((a :initarg :a :initform 1 :accessor r20-ca)
   (b :initarg :b :initform 2 :accessor r20-cb)))
(defmethod shared-initialize ((o r20-csi) slots &rest initargs)
  (declare (ignore initargs))
  (call-next-method))

(defgeneric r20-opt-cnm (x &optional k))
(defmethod r20-opt-cnm ((x r20-u0) &optional (k 1)) (+ (r20-uv x) k))
(defmethod r20-opt-cnm ((x r20-u1) &optional (k 1)) (+ 10 (call-next-method x (+ k 1))))

(declaim (notinline r20-mv2))
(defun r20-mv2 (x) (values x (+ x 1)))

(let* ((uvec (vector (make-instance 'r20-u0 :v 1) (make-instance 'r20-u1 :v 2)
                     (make-instance 'r20-u2 :v 3) (make-instance 'r20-u3 :v 4)
                     (make-instance 'r20-u4 :v 5) (make-instance 'r20-u5 :v 6)))
       (u0 (svref uvec 0)) (u1 (svref uvec 1)) (u2 (svref uvec 2))
       (cls8 (find-class 'r20-big8))
       (s64-c (make-array 32 :element-type '(signed-byte 64) :initial-element 7))
       (c128-c (make-array 16 :element-type '(complex double-float) :initial-element #C(1.5d0 0.5d0)))
       (u8-b (make-array 48 :element-type '(unsigned-byte 8) :initial-element 3))
       (u8-d (make-array 32 :element-type '(unsigned-byte 8) :displaced-to u8-b :displaced-index-offset 4))
       (f64-c (make-array 32 :element-type 'double-float :initial-element 2.5d0))
       (m2-t (make-array '(4 4) :initial-element 1))
       (tp20-specs (vector '(array * 2) '(simple-array * (* *)) '(satisfies evenp) '(and (not (member a b c)) symbol)))
       (c-obj (make-condition 'simple-condition :format-control "x")))

  ;; 69. 2-arg GF mixed built-in/user class IDs + 1-arg GF with eql specializer called on instance
  (row20 "clos20/gf-2arg-spaced-class-ids-row-ht-and-1arg-eql-miss" 400
    (let ((sum (+ (r20-gf2-mix u0 s) (r20-gf2-mix u0 u1) (r20-gf2-mix u1 u2))))
      (dotimes (i 6)
        (incf sum (r20-gf1-eql (svref uvec i))))
      (logand #xffffff sum)))

  ;; 70. 3-arg GF with 1 eql specializer called on standard-class instances
  (row20 "clos20/gf-3arg-with-one-eql-specializer-no-ternary-cache" 800
    (logand #xffffff (+ (r20-gf3-eql u0 u1 u2) (r20-gf3-eql u1 u2 u0))))

  ;; 71. make-instance 8-slot with :allow-other-keys + custom primary shared-initialize
  (row20 "clos20/make-instance-8slots-allow-other-keys-and-shared-init" 250
    (let ((o1 (make-instance cls8 :s1 s :s2 2 :s3 3 :s4 4 :s5 5 :s6 6 :s7 7 :s8 8 :extra 99 :allow-other-keys t))
          (o2 (make-instance 'r20-csi :a s :b 9)))
      (logand #xffffff (+ (r20-s1 o1) (r20-s8 o1) (r20-ca o2) (r20-cb o2)))))

  ;; 72. &optional call-next-method with args + find-method with eql specializer
  (row20 "clos20/cnm-with-args-optional-method-and-find-method" 600
    (let ((m (find-method #'r20-gf1-eql nil (list (list 'eql :special)))))
      (logand #xffffff (+ (r20-opt-cnm u1 s) (if m 1 0)))))

  ;; 73. coerce s64/c128/disp-u8 to list + f64/u8 to simple-vector
  (row20 "clos20/coerce-to-list-s64-u64-c128-disp-and-coerce-to-sv" 300
    (let ((l1 (coerce s64-c 'list))
          (l2 (coerce c128-c 'list))
          (l3 (coerce u8-d 'list))
          (v1 (coerce f64-c 'simple-vector))
          (v2 (coerce u8-b 'simple-vector)))
      (logand #xffffff (+ (car l1) (truncate (realpart (car l2))) (car l3)
                          (truncate (svref v1 0)) (svref v2 0)))))

  ;; 74. Dynamic typep 2D array/satisfies/not + fresh-consed negative subtypep
  (row20 "clos20/typep-dyn-2d-array-satisfies-not-and-subtypep-cons-false" 250
    (let ((t1 (typep m2-t (svref tp20-specs 0)))
          (t2 (typep m2-t (svref tp20-specs 1)))
          (t3 (typep s (svref tp20-specs 2)))
          (t4 (typep 'ok (svref tp20-specs 3)))
          (s1 (subtypep (list 'cons 'integer t) (list 'cons 'fixnum t)))
          (s2 (subtypep (list 'not 'fixnum) (list 'not (list 'integer 0 (+ s 10))))))
      (logand #xffffff (+ (if t1 1 0) (if t2 2 0) (if t3 4 0) (if t4 8 0) (if s1 16 0) (if s2 32 0)))))

  ;; 75. handler-case multi-clause + :no-error call + 6-restart restart-bind + find-restart
  (row20 "clos20/handler-case-multi-no-error-call-and-restart-bind-6" 400
    (let ((v (handler-case (r20-mv2 s)
               (type-error () -1)
               (arithmetic-error () -2)
               (error () -3)
               (:no-error (a b) (+ a b))))
          (found 0))
      (restart-bind ((r1 (lambda () 1)) (r2 (lambda () 2)) (r3 (lambda () 3))
                     (r4 (lambda () 4)) (r5 (lambda () 5)) (r6 (lambda () 6)))
        (when (find-restart 'r1 c-obj) (incf found 1))
        (when (find-restart 'r6 c-obj) (incf found 2)))
      (logand #xffffff (+ v found)))))

;;; ============================================================================
;;; 10. IO20 — Format, Printer, Reader, Streams & Pathnames (8 rows)
;;; ============================================================================

(defstruct r20-dag-node (id 0) left right)

(let* ((pairs16 (loop for i below 16 collect (list (format nil "k~D" i) i)))
       (ints16 (loop for i below 16 collect i))
       (fmtr-d (formatter "~D "))
       (dyn-sub "~D ")
       (big1 (+ (ash 1 90) 123456789012345))
       (big2 (+ (ash 1 72) #xdeadbeef1234))
       (dyn-pad "~12,2,2,'.A ~12@S ~10@A ~12@S ~D item~:P ~:*~@P")
       (dag-root (let* ((leaf (make-r20-dag-node :id 99))
                        (mid1 (make-r20-dag-node :id 1 :left leaf :right leaf))
                        (mid2 (make-r20-dag-node :id 2 :left mid1 :right leaf)))
                   (dotimes (i 6)
                     (setf mid2 (make-r20-dag-node :id (+ i 3) :left mid2 :right mid1)))
                   mid2))
       (bv-src20 (make-array 128 :element-type 'bit :initial-element 1))
       (bv-disp20 (make-array 64 :element-type 'bit :displaced-to bv-src20 :displaced-index-offset 9))
       (w-objs (vector #C(1.5d0 -2.25d0) 3/7 'HelloWorld "a\"b\\c"))
       (rd-str "(#C(1.5d0 -2.25d0) #C(1.0f0 2.0f0) |Mixed\\|Case| foo\\ bar #+(and common-lisp (not no-such-r20-feat)) 42 #.(+ 10 20))")
       (long-ln (make-string 200 :element-type 'base-char :initial-element #\x))
       (lines-in (concatenate 'string long-ln (string #\Newline) long-ln (string #\Newline)))
       (pn-buf "xxxx/usr/local/share/src/module/file.lispyyyy")
       (pn-wild (make-pathname :directory '(:absolute "a" :wild-inferiors "b") :name :wild :type "lisp"))
       (pn-up (make-pathname :directory '(:relative :up "src" "core") :name "foo" :type "lisp"))
       (pn-eq1 (make-pathname :directory '(:absolute "tmp" "r20") :name "abc" :type "lisp"))
       (pn-eq2 (make-pathname :directory '(:absolute "tmp" "r20") :name "abc" :type "lisp")))

  ;; 76. Format ~:{...~}, ~{~} with formatter, and ~{~} with dynamic sub-control
  (row20 "io20/format-sublist-colon-iter-formatter-and-dyn-ctrl" 120
    (let ((s1 (format nil "~:{~A=~D~:^, ~}" pairs16))
          (s2 (format nil "~{~}" fmtr-d ints16))
          (s3 (format nil "~{~}" dyn-sub ints16)))
      (logand #xffffff (+ (sdigest20 s1) (sdigest20 s2) (sdigest20 s3)))))

  ;; 77. Format bignum comma/radix, @-sign, and dynamic ~V / ~# params
  (row20 "io20/format-bignum-comma-radix-at-sign-and-v-hash-params" 200
    (let ((s1 (format nil "~:D ~16,'0,'_,4:X ~@D" (+ big1 s) (+ big2 s) s))
          (s2 (format nil "~V,'0D ~V,,,VA ~#[none~;~A~;~A,~A~:;many~]"
                      6 s 8 #\. "hi" "x" "y")))
      (logand #xffffff (+ (sdigest20 s1) (sdigest20 s2)))))

  ;; 78. Format padded ~A / ~S on non-strings + plural ~:P / ~@P
  (row20 "io20/format-padded-as-non-string-and-s-padding-wots" 250
    (let ((out (format nil dyn-pad 'sym-val 1.25d0 3/7 "abc" (+ 1 (logand s 3)))))
      (sdigest20 out)))

  ;; 79. Printer *print-circle* on shared struct DAG + displaced bit-vector
  (row20 "io20/printer-circle-dag-structs-and-disp-bitvec-print" 80
    (let ((s1 (let ((*print-circle* t)) (write-to-string dag-root)))
          (s2 (write-to-string bv-disp20)))
      (logand #xffffff (+ (count #\# s1) (sdigest20 s2)))))

  ;; 80. write-to-string with many keyword controls on complex/ratio/symbol/escaped-string
  (row20 "io20/printer-write-keywords-complex-ratio-and-escaped-str" 250
    (let ((sum 0))
      (dotimes (i 4)
        (let ((out (write-to-string (svref w-objs i)
                                    :escape t :case :downcase :base 16 :radix t :level 4 :length 8 :array t)))
          (incf sum (length out))))
      (logand #xffffff sum)))

  ;; 81. Reader #C(float float), escaped symbols, compound #+, and #.
  (row20 "io20/reader-sharp-c-float-escaped-syms-and-sharp-dot-features" 120
    (let ((obj (read-from-string rd-str)))
      (logand #xffffff (+ (fdigest20 (realpart (first obj)))
                          (fdigest20 (imagpart (second obj)))
                          (sdigest20 (symbol-name (third obj)))
                          (sdigest20 (symbol-name (fourth obj)))
                          (fifth obj) (sixth obj)))))

  ;; 82. with-output-to-string :element-type 'base-char + peek-char/unread-char/read-line
  (row20 "io20/streams-wots-base-char-peek-runtime-unread-and-long-line" 250
    (let ((s1 (with-output-to-string (st nil :element-type 'base-char)
                (write-line long-ln st)))
          (pt (if (evenp s) nil t))
          (sum 0))
      (with-input-from-string (in lines-in)
        (let ((c (read-char in)))
          (unread-char c in)
          (let ((p (peek-char pt in nil #\Null))
                (l1 (read-line in nil "")))
            (incf sum (+ (char-code p) (length l1))))))
      (logand #xffffff (+ (length s1) sum))))

  ;; 83. parse-namestring :start/:end + wild/up namestring/directory-namestring + equalp pathnames
  (row20 "io20/pathnames-parse-start-end-wild-dir-namestring-and-equalp" 250
    (let* ((pn (parse-namestring pn-buf nil *default-pathname-defaults* :start 4 :end 41))
           (ns (namestring pn-wild))
           (ds (directory-namestring pn-up))
           (fs (file-namestring pn-wild))
           (eqp (equalp pn-eq1 pn-eq2)))
      (logand #xffffff (+ (length (pathname-name pn)) (if (> (length ns) 0) 1 0)
                          (if (> (length ds) 0) 2 0) (if (> (length fs) 0) 4 0)
                          (if eqp 8 0))))))

;;; ============================================================================
;;; 11. EVAL20 — Eval, Compile, Loop & Control (7 rows)
;;; ============================================================================

(defstruct r20-ev-pt (x 0) (y 0))
(defclass r20-ev-cls () ((a :initarg :a :initform 3) (b :initarg :b :initform 4)))
(defvar *r20-ev-pt* nil)
(defvar *r20-ev-vec* nil)

(let* ((ev-pkg (find-package "R20-P1"))
       (ev-ht (let ((h (make-hash-table :test #'eql))) (dotimes (i 12 h) (setf (gethash i h) (+ i 1)))))
       (ev-pt (make-r20-ev-pt :x 1 :y 2))
       (ev-vec (vector 1 2 3 4))
       (ev-cell (cons 10 20))
       (ev-obj (make-instance 'r20-ev-cls :a 5 :b 6))
       (ev-push-ht (make-hash-table :test #'eq))
       (f64-base (make-array 128 :element-type 'double-float :initial-element 1.25d0))
       (disp-f64 (make-array 64 :element-type 'double-float :displaced-to f64-base :displaced-index-offset 7))
       (c128-lp (make-array 32 :element-type '(complex double-float) :initial-element #C(1.0d0 0.5d0)))
       (lst64 (loop for i below 64 collect i))
       (sh-vec (vector 1 2 3 4)))

  ;; 84. eval do-external-symbols, with-hash-table-iterator, with-package-iterator
  (row20 "eval20/eval-do-symbols-do-external-whti-and-w-p-i" 40
    (let ((r1 (eval `(let ((n ,s)) (do-external-symbols (sym ,ev-pkg n) (incf n)))))
          (r2 (eval `(let ((n ,s))
                       (with-hash-table-iterator (nxt ,ev-ht)
                         (loop (multiple-value-bind (ok key val) (nxt)
                                 (declare (ignore key))
                                 (unless ok (return n))
                                 (incf n val)))))))
          (r3 (eval `(let ((n 0))
                       (with-package-iterator (nxt ,ev-pkg :external)
                         (loop (multiple-value-bind (ok sym) (nxt)
                                 (declare (ignore sym))
                                 (unless ok (return n))
                                 (incf n))))))))
      (logand #xffffff (+ r1 r2 r3))))

  ;; 85. eval setf struct-accessor, compound psetf, and setf (values (svref ...) (car ...))
  (row20 "eval20/eval-setf-struct-accessor-psetf-compound-and-setf-values" 50
    (setf *r20-ev-pt* ev-pt *r20-ev-vec* ev-vec)
    (let ((r1 (eval `(let ((p *r20-ev-pt*)) (setf (r20-ev-pt-x p) ,s) (r20-ev-pt-x p))))
          (r2 (eval `(let ((v *r20-ev-vec*)) (psetf (svref v 0) ,s (svref v 1) ,(1+ s)) (+ (svref v 0) (svref v 1)))))
          (r3 (eval `(let ((v *r20-ev-vec*) (c (cons 10 20)))
                       (setf (values (svref v 2) (car c)) (floor ,(+ s 10) 7))
                       (+ (svref v 2) (car c))))))
      (logand #xffffff (+ r1 r2 r3))))

  ;; 86. eval top-level lambda, with-slots, and with-standard-io-syntax
  (row20 "eval20/eval-top-lambda-with-slots-and-with-standard-io-syntax" 50
    (let ((r1 (funcall (eval `(lambda (x) (+ x ,s))) 5))
          (r2 (eval `(with-slots (a b) ,ev-obj (+ a b ,s))))
          (r3 (parse-integer (eval `(with-standard-io-syntax (prin1-to-string ,s))) :junk-allowed t)))
      (logand #xffffff (+ r1 r2 r3))))

  ;; 87. eval loop across, loop being external-symbols, and loop when inside let
  (row20 "eval20/eval-loop-across-being-symbols-and-when-in-let" 40
    (let ((r1 (eval `(let ((v ,ev-vec)) (loop for x across v sum (+ x ,s)))))
          (r2 (eval `(let ((p ,ev-pkg)) (loop for sym being the external-symbols of p count (and sym (> ,s -1))))))
          (r3 (eval `(let ((n ,s)) (loop for i below 16 when (evenp i) sum (+ i n))))))
      (logand #xffffff (+ r1 r2 r3))))

  ;; 88. eval top-level incf aref, check-type svref, pushnew gethash, and top-level nth-value
  (row20 "eval20/eval-pushnew-remf-gethash-check-type-aref-and-top-mv" 50
    (setf (aref ev-vec 0) 1 (gethash :a ev-push-ht) nil)
    (let ((r1 (eval `(incf (aref ,ev-vec 0) ,s)))
          (r2 (eval `(let ((v ,ev-vec)) (check-type (svref v 0) fixnum) (svref v 0))))
          (r3 (length (eval `(let ((ht ,ev-push-ht)) (pushnew ,s (gethash :a ht))))))
          (r4 (eval `(nth-value 1 (floor ,(+ s 20) 7)))))
      (logand #xffffff (+ r1 r2 r3 r4))))

  ;; 89. Compiled loop across displaced f64, untyped sum f64/c128, and on-by-cddr append into
  (row20 "eval20/compiled-loop-across-disp-bit-wide-and-sum-float-cpx" 200
    (let ((s1 (loop for x across disp-f64 sum x))
          (s2 (loop for x across f64-base summing x))
          (s3 (loop for z across c128-lp summing z))
          (l1 (loop for (a b) on lst64 by #'cddr append (list a b) into acc finally (return acc))))
      (logand #xffffff (+ (fdigest20 s1) (fdigest20 s2) (fdigest20 (realpart s3)) (length l1)))))

  ;; 90. compile handler-case/restart-case/typecase lambda + get-setf-expansion + psetf/shiftf
  (row20 "eval20/compile-handler-restart-typecase-and-setf-expanders" 25
    (let ((fn (compile nil `(lambda (x &optional (y 1) &key (k ,s))
                              (handler-case
                                  (restart-case
                                      (typecase x
                                        (fixnum (+ x y k))
                                        (string (length x))
                                        (t 0))
                                    (use-val (v) v))
                                (error () -1)))))
          (pl (list :x 1 :y 2)))
      (multiple-value-bind (temps vals stores) (get-setf-expansion '(ldb (byte 8 0) (aref v i)))
        (declare (ignore vals))
        (psetf (aref sh-vec 0) s (getf pl :x) (+ s 2))
        (let ((old (shiftf (aref sh-vec 0) (aref sh-vec 1) 9)))
          (logand #xffffff (+ (funcall fn 5 2 :k 3) (if (consp temps) 1 0) (length stores) old (getf pl :x))))))))

(dolist (b (nreverse *adv-benches*))
  (adv-run (car b) (cdr b)))
