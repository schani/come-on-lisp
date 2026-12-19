;;;; Adversarial micro-benchmarks, round 19: COL, SBCL and compiled CLISP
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

(defmacro repeat19 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row19 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat19 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun bstr19 (s)
  (if (every (lambda (c) (typep c 'base-char)) s)
      (make-array (length s) :element-type 'base-char :initial-contents s)
      (make-array (length s) :element-type 'character :initial-contents s)))

(defun wstr19 (s)
  (make-array (length s) :element-type 'character :initial-contents s))

(defun fold19 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest19 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest19 (s)
  (let ((h 0))
    (dotimes (i (length s) h)
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP19 — Compiler, IR Lowering, LICM, GVN & Regalloc (9 rows)
;;; ============================================================================

(defstruct r19-raw-pt
  (x 1.25d0 :type double-float)
  (y 2.5d0 :type double-float)
  (k 7 :type fixnum))

(declaim (notinline r19-f64-bump r19-hof-apply r19-dx-rest-sum))
(defun r19-f64-bump (x)
  (declare (type double-float x))
  (+ (* x 0.999d0) 0.125d0))

(defun r19-hof-apply (fn arr)
  (declare (type function fn) (type (simple-array double-float (*)) arr))
  (let ((acc 0.0d0))
    (declare (type double-float acc))
    (dotimes (i (length arr) acc)
      (incf acc (the double-float (funcall fn (aref arr i)))))))

(defun r19-dx-rest-sum (&rest xs)
  (declare (dynamic-extent xs))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dolist (x xs acc)
      (incf acc (the fixnum x)))))

(let ((fa (make-array 256 :element-type 'double-float))
      (fb (make-array 256 :element-type 'double-float))
      (sa (make-array 256 :element-type 'single-float))
      (sb (make-array 256 :element-type 'single-float))
      (c128a (make-array 128 :element-type '(complex double-float)))
      (c64a (make-array 128 :element-type '(complex single-float)))
      (c64b (make-array 128 :element-type '(complex single-float)))
      (u64a (make-array 256 :element-type '(unsigned-byte 64)))
      (u64b (make-array 256 :element-type '(unsigned-byte 64)))
      (s64a (make-array 256 :element-type '(signed-byte 64)))
      (s64b (make-array 256 :element-type '(signed-byte 64)))
      (fxa (make-array 256 :element-type 'fixnum))
      (fxb (make-array 256 :element-type 'fixnum))
      (pt (make-r19-raw-pt :x 1.75d0 :y 3.25d0 :k 19)))
  (dotimes (i 256)
    (setf (aref fa i) (+ 1.25d0 (* (logand i 31) 0.125d0))
          (aref fb i) (+ 1.5d0 (* (logand (+ i 5) 15) 0.0625d0))
          (aref sa i) (+ 1.25f0 (* (logand i 31) 0.125f0))
          (aref sb i) (+ 1.5f0 (* (logand (+ i 5) 15) 0.0625f0))
          (aref u64a i) (logand #xffffffffffffffff (+ #x9e3779b97f4a7c15 (* i #x100000001b3)))
          (aref u64b i) (logand #xffffffffffffffff (+ #xbf58476d1ce4e5b9 (* i #x94d049bb133111eb)))
          (aref s64a i) (- (logand #x3fffffffffffffff (+ 1000000000000 (* i 987654321))) #x1fffffffffffffff)
          (aref s64b i) (- (logand #x3fffffffffffffff (+ 2000000000000 (* i 123456789))) #x1fffffffffffffff)
          (aref fxa i) (- (mod (* (+ i 7) 97) 4001) 2000)
          (aref fxb i) (- (mod (* (+ i 13) 83) 4001) 2000)))
  (dotimes (i 128)
    (setf (aref c128a i) (complex (+ 0.45d0 (* (logand i 15) 0.04d0))
                                  (+ 0.25d0 (* (logand (+ i 3) 15) 0.03d0)))
          (aref c64a i) (complex (+ 0.45f0 (* (logand i 15) 0.04f0))
                                 (+ 0.25f0 (* (logand (+ i 3) 15) 0.03f0)))
          (aref c64b i) (complex (+ 0.35f0 (* (logand (+ i 5) 15) 0.03f0))
                                 (+ 0.20f0 (* (logand (+ i 1) 15) 0.02f0)))))

  ;; 1. dfloat decode-float, integer-decode-float, and scale-float with runtime fixnum k
  (defun r19-comp-dfloat-decode-scale (a k)
    (declare (type (simple-array double-float (*)) a)
             (type (integer -20 20) k))
    (let ((acc 0) (facc 0.0d0) (n (length a)))
      (declare (type fixnum acc n) (type double-float facc))
      (dotimes (i n)
        (let ((x (aref a i)))
          (declare (type double-float x))
          (multiple-value-bind (m1 e1 s1) (decode-float x)
            (multiple-value-bind (m2 e2 s2) (integer-decode-float x)
              (let ((sc (scale-float x k)))
                (declare (type double-float m1 s1 sc) (type fixnum e1 e2 s2))
                (incf facc (+ m1 (* sc 0.0001d0) s1))
                (setf acc (logand #xffffff (+ acc e1 e2 s2 (ash m2 -44)))))))))
      (logand #xffffff (+ acc (fdigest19 facc)))))

  (row19 "comp19/dfloat-decode-integer-decode-scale-runtime" 200
    (r19-comp-dfloat-decode-scale fa (- (logand s 31) 16)))

  ;; 2. expt with runtime float exponents (f64, f32) and runtime fixnum exponent
  (defun r19-comp-expt-rt (da db s1 s2 k)
    (declare (type (simple-array double-float (*)) da db)
             (type (simple-array single-float (*)) s1 s2)
             (type (integer 2 9) k))
    (let ((dacc 0.0d0) (sacc 0.0f0) (n (length da)))
      (declare (type double-float dacc) (type single-float sacc) (type fixnum n))
      (dotimes (i n)
        (let* ((x (aref da i)) (y (aref db i))
               (u (aref s1 i)) (v (aref s2 i))
               (p1 (expt x y))
               (p2 (expt u v))
               (p3 (expt (* x 0.25d0) k)))
          (declare (type double-float x y p1 p3) (type single-float u v p2))
          (incf dacc (+ p1 p3))
          (incf sacc p2)))
      (logand #xffffff (+ (fdigest19 dacc) (fdigest19 sacc)))))

  (row19 "comp19/expt-runtime-float-and-runtime-fixnum-exp" 60
    (r19-comp-expt-rt fa fb sa sb (+ 2 (logand s 7))))

  ;; 3. Mixed-float 2-arg rounding (floor/fround/ffloor) and mixed float-sign
  (defun r19-comp-mixed-round-sign (da s1)
    (declare (type (simple-array double-float (*)) da)
             (type (simple-array single-float (*)) s1))
    (let ((qsum 0) (fsum 0.0d0) (n (length da)))
      (declare (type fixnum qsum n) (type double-float fsum))
      (dotimes (i n)
        (let ((d (aref da i))
              (sf (aref s1 i))
              (iv (- i 128)))
          (declare (type double-float d) (type single-float sf) (type (integer -1000 1000) iv))
          (multiple-value-bind (q1 r1) (floor (* d 5.0d0) sf)
            (multiple-value-bind (q2 r2) (fround (* sf 3.0f0) d)
              (multiple-value-bind (q3 r3) (ffloor iv d)
                (let ((fs1 (float-sign d (- sf)))
                      (fs2 (float-sign (- sf) d)))
                  (declare (type fixnum q1) (type double-float r1 q2 r2 q3 r3 fs1 fs2))
                  (incf qsum q1)
                  (incf fsum (+ r1 q2 r2 q3 r3 fs1 fs2))))))))
      (logand #xffffff (+ qsum (round fsum)))))

  (row19 "comp19/mixed-float-2arg-rounding-and-float-sign" 150
    (r19-comp-mixed-round-sign fa sa))

  ;; 4. c64 sinh/cosh, mixed (/ c128 c64), (/ c64 fixnum), and 1-arg (complex df)
  (defun r19-comp-c64-hyper-mixed (ca cb da k)
    (declare (type (simple-array (complex double-float) (*)) ca)
             (type (simple-array (complex single-float) (*)) cb)
             (type (simple-array double-float (*)) da)
             (type (integer 1 16) k))
    (let ((acc #C(0.0d0 0.0d0)) (n (length ca)))
      (declare (type (complex double-float) acc) (type fixnum n))
      (dotimes (i n)
        (let* ((z128 (aref ca i))
               (z64 (aref cb i))
               (sh (sinh z64))
               (ch (cosh z64))
               (q1 (/ z128 z64))
               (q2 (/ z64 k))
               (c1 (complex (aref da i))))
          (declare (type (complex double-float) z128 q1 c1)
                   (type (complex single-float) z64 sh ch q2))
          (setf acc (+ acc q1 c1 (complex (float (+ (realpart sh) (realpart ch) (realpart q2)) 1d0)
                                          (float (+ (imagpart sh) (imagpart ch) (imagpart q2)) 1d0))))))
      (logand #xffffff (+ (fdigest19 (realpart acc)) (* 3 (fdigest19 (imagpart acc)))))))

  (row19 "comp19/c64-complex-hyperbolic-mixed-div-and-1arg-complex" 120
    (r19-comp-c64-hyper-mixed c128a c64a fa (+ 1 (logand s 7))))

  ;; 5. u64/s64 gcd and signed bounded fixnum lcm
  (defun r19-comp-u64-s64-gcd-lcm (ua ub sa sb xa xb)
    (declare (type (simple-array (unsigned-byte 64) (*)) ua ub)
             (type (simple-array (signed-byte 64) (*)) sa sb)
             (type (simple-array fixnum (*)) xa xb))
    (let ((acc 0) (n (length ua)))
      (declare (type fixnum acc n))
      (dotimes (i n)
        (let* ((gu (gcd (aref ua i) (aref ub i)))
               (gs (gcd (aref sa i) (aref sb i)))
               (a (the (integer -5000 5000) (aref xa i)))
               (b (the (integer -5000 5000) (aref xb i)))
               (l (lcm a b)))
          (setf acc (logand #xffffff (+ acc (logand #xffff gu) (logand #xffff gs) (logand #xffff l))))))
      acc))

  (row19 "comp19/u64-s64-gcd-lcm-and-signed-fixnum-lcm" 60
    (r19-comp-u64-s64-gcd-lcm u64a u64b s64a s64b fxa fxb))

  ;; 6. LICM over loop-invariant c64/c128 parts and word bitops
  (defun r19-comp-licm-cpx-bitops (da ua z128 z64 u-inv sh)
    (declare (type (simple-array double-float (*)) da)
             (type (simple-array (unsigned-byte 64) (*)) ua)
             (type (complex double-float) z128)
             (type (complex single-float) z64)
             (type (unsigned-byte 64) u-inv)
             (type (integer 1 15) sh))
    (let ((fsum 0.0d0) (isum 0) (n (length da)))
      (declare (type double-float fsum) (type fixnum isum n))
      (dotimes (i n)
        (let* ((re1 (realpart z128)) (im1 (imagpart z128))
               (re2 (realpart z64)) (im2 (imagpart z64))
               (lc (+ (logcount u-inv) (integer-length u-inv)))
               (shv (logand #xffff (ash u-inv (- sh))))
               (x (aref da i)))
          (declare (type double-float re1 im1 x) (type single-float re2 im2) (type fixnum lc shv))
          (incf fsum (* x (+ re1 im1 (float (+ re2 im2) 1d0))))
          (setf isum (logand #xffffff (+ isum lc shv (logand #xff (aref ua i)))))))
      (logand #xffffff (+ isum (fdigest19 fsum)))))

  (row19 "comp19/licm-c64-c128-parts-and-word-bitops" 300
    (r19-comp-licm-cpx-bitops fa u64a (aref c128a s) (aref c64a s) (aref u64a s) (+ 1 (logand s 7))))

  ;; 7. GVN over raw defstruct slots and c64/shift/abs ops
  (defun r19-comp-gvn-raw-struct-c64 (p ca cb ua s64v sh)
    (declare (type r19-raw-pt p)
             (type (simple-array (complex single-float) (*)) ca cb)
             (type (simple-array (unsigned-byte 64) (*)) ua)
             (type (simple-array (signed-byte 64) (*)) s64v)
             (type (integer 1 15) sh))
    (let ((facc 0.0d0) (iacc 0) (n (length ca)))
      (declare (type double-float facc) (type fixnum iacc n))
      (dotimes (i n)
        (let* ((z1 (aref ca i)) (z2 (aref cb i))
               (s1 (+ z1 z2)) (s2 (+ z1 z2))
               (p1 (* z1 z2)) (p2 (* z1 z2))
               (u (aref ua i))
               (sh1 (logand #xffff (ash u (- sh))))
               (sh2 (logand #xffff (ash u (- sh))))
               (ab1 (logand #xffff (abs (aref s64v i))))
               (ab2 (logand #xffff (abs (aref s64v i))))
               (st1 (+ (* (r19-raw-pt-x p) (r19-raw-pt-y p)) (r19-raw-pt-k p)))
               (st2 (+ (* (r19-raw-pt-x p) (r19-raw-pt-y p)) (r19-raw-pt-k p))))
          (declare (type (complex single-float) z1 z2 s1 s2 p1 p2)
                   (type fixnum sh1 sh2 ab1 ab2)
                   (type double-float st1 st2))
          (incf facc (+ st1 st2 (float (+ (realpart s1) (realpart s2) (realpart p1) (realpart p2)) 1d0)))
          (setf iacc (logand #xffffff (+ iacc sh1 sh2 ab1 ab2)))))
      (logand #xffffff (+ iacc (fdigest19 facc)))))

  (row19 "comp19/gvn-raw-struct-slots-and-c64-shift-ops" 250
    (r19-comp-gvn-raw-struct-c64 pt c64a c64b u64a s64a (+ 1 (logand s 7))))

  ;; 8. Loop versioning with c128 abs + f32 select, and (log double-float runtime-fixnum)
  (defun r19-comp-ver-c128-f32-log (ca s1 s2 da base-fx)
    (declare (type (simple-array (complex double-float) (*)) ca)
             (type (simple-array single-float (*)) s1 s2)
             (type (simple-array double-float (*)) da)
             (type (integer 2 16) base-fx))
    (let ((acc 0.0d0) (n (length ca)))
      (declare (type double-float acc) (type fixnum n))
      (dotimes (i n)
        (let* ((m (abs (aref ca i)))
               (sel (if (> (aref s1 i) 2.5f0) (aref s1 i) (aref s2 i)))
               (lg (log (aref da i) base-fx)))
          (declare (type double-float m lg) (type single-float sel))
          (incf acc (+ m (float sel 1d0) lg))))
      (fdigest19 acc)))

  (row19 "comp19/loop-versioning-c128-abs-select-f32-and-log-df-fixnum-base" 140
    (r19-comp-ver-c128-f32-log c128a sa sb fa (+ 2 (logand s 7))))

  ;; 9. FP regalloc across calls (10 live floats) + dynamic-extent closures & &rest
  (defun r19-comp-fp-regalloc-dx (da bias)
    (declare (type (simple-array double-float (*)) da) (type double-float bias))
    (let ((a0 1.1d0) (a1 1.2d0) (a2 1.3d0) (a3 1.4d0) (a4 1.5d0)
          (a5 1.6d0) (a6 1.7d0) (a7 1.8d0) (a8 1.9d0) (a9 2.0d0)
          (rsum 0))
      (declare (type double-float a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) (type fixnum rsum))
      (dotimes (i 64)
        (let ((v (r19-f64-bump (+ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9))))
          (declare (type double-float v))
          (incf a0 (* v 0.001d0))
          (incf a9 (* v 0.0005d0)))
        (incf rsum (r19-dx-rest-sum i (+ i 1) (+ i 2) (+ i 3) (+ i 4))))
      (flet ((add-bias (x)
               (declare (type double-float x))
               (+ x bias)))
        (declare (dynamic-extent #'add-bias))
        (let ((h (r19-hof-apply #'add-bias da)))
          (logand #xffffff (+ rsum (fdigest19 (+ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 h))))))))

  (row19 "comp19/fp-regalloc-const-remat-and-dynamic-extent-closures" 120
    (r19-comp-fp-regalloc-dx fa (+ 0.25d0 (* s 0.01d0)))))

;;; ============================================================================
;;; 2. GC19 — GC Widening, Large Evac, Symbol/Closure/Array/HT Graphs & Unwind (9 rows)
;;; ============================================================================

(defvar *r19-uwp-dyn* 0)

(defun r19-deep-catch-10arg (depth a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
  (declare (type fixnum depth a0 a1 a2 a3 a4 a5 a6 a7 a8 a9))
  (if (<= depth 0)
      (let ((sum 0))
        (dotimes (j 400)
          (let ((c (cons j (cons (+ j 1) nil))))
            (incf sum (car c))))
        (logand #xffffff (+ sum a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))
      (block r19-blk
        (catch 'r19-c
          (let ((r (r19-deep-catch-10arg (1- depth) (1+ a0) a1 a2 a3 a4 a5 a6 a7 a8 a9)))
            (if (< r 0) (return-from r19-blk 0) r))))))

(defun r19-uwp-rethrow (depth)
  (declare (type fixnum depth))
  (if (<= depth 0)
      (throw 'r19-inner 11)
      (let ((*r19-uwp-dyn* (1+ *r19-uwp-dyn*)))
        (unwind-protect
             (r19-uwp-rethrow (1- depth))
          (when (= depth 4)
            (throw 'r19-outer (+ 100 *r19-uwp-dyn*)))))))

(let ((alpha (code-char #x03b1)))

  ;; 10. Widen nursery base-strings past 64KB + widen base-strings after churn
  (row19 "gc19/widen-nursery-past-64k-and-full-gc-survivor" 15
    (let ((pool (make-array 24))
          (sum 0))
      (dotimes (i 24)
        (setf (svref pool i) (copy-seq "abcdefghijklmnopqrstuvwxyz012345")))
      ;; Allocate > 128KB of temporary garbage so nursery ap > nursery + 64KB
      (dotimes (j 300)
        (let ((tmp (make-array 128 :initial-element j)))
          (incf sum (svref tmp 0))))
      (dotimes (i 24)
        (let ((st (svref pool i)))
          (setf (char st (logand (+ i s) 31)) alpha)
          (incf sum (char-code (char st (logand (+ i s) 31))))))
      (logand #xffffff sum)))

  ;; 11. Large live vector (4KB-8KB) GC evacuation
  (row19 "gc19/large-live-vector-gc-evac-copy16" 8
    (let ((live (make-array 64))
          (sum 0))
      (dotimes (i 64)
        (let ((v (make-array 512 :element-type 'double-float :initial-element (float (+ i s) 1d0))))
          (setf (svref live i) v)))
      (dotimes (j 600)
        (let ((tmp (make-array 128 :initial-element j)))
          (incf sum (svref tmp 0))))
      (dotimes (i 64)
        (incf sum (truncate (aref (svref live i) 0))))
      (logand #xffffff sum)))

  ;; 12. Uninterned symbol graph + plist GC evacuation
  (row19 "gc19/symbol-graph-and-plist-gc-evac" 10
    (let ((syms (make-array 512))
          (sum 0))
      (dotimes (i 512)
        (let ((sym (make-symbol "R19")))
          (setf (symbol-value sym) (+ i s))
          (setf (get sym 'r19-tag) (cons i (if (> i 0) (svref syms (1- i)) nil)))
          (setf (svref syms i) sym)))
      (dotimes (j 800)
        (let ((tmp (cons j (cons (+ j 1) nil))))
          (incf sum (car tmp))))
      (dotimes (i 512)
        (incf sum (symbol-value (svref syms i))))
      (logand #xffffff sum)))

  ;; 13. 6-capture closures and 2D array-header graph GC evacuation
  (row19 "gc19/closure-and-array-header-graph-gc-evac" 10
    (let ((cls (make-array 256))
          (hdrs (make-array 256))
          (base (make-array '(8 8) :element-type '(unsigned-byte 16) :initial-element 3))
          (sum 0))
      (dotimes (i 256)
        (let ((a i) (b (+ i 1)) (c (+ i 2)) (d (+ i 3)) (e (+ i 4)) (f (+ i s)))
          (setf (svref cls i) (lambda (x) (+ x a b c d e f)))
          (setf (svref hdrs i) (make-array '(4 4) :element-type '(unsigned-byte 16)
                                           :displaced-to base :displaced-index-offset (logand i 31)))))
      (dotimes (j 800)
        (let ((tmp (make-array 32 :initial-element j)))
          (incf sum (svref tmp 0))))
      (dotimes (i 256)
        (incf sum (+ (funcall (svref cls i) 1) (aref (svref hdrs i) 0 0))))
      (logand #xffffff sum)))

  ;; 14. Deep catch + escaping block + 10-arg stack frame minor GC
  (row19 "gc19/deep-catch-block-and-10arg-stack-minor-gc" 20
    (r19-deep-catch-10arg 100 s 1 2 3 4 5 6 7 8 9))

  ;; 15. Dirty old page with interleaved small raw arrays & conses
  (row19 "gc19/dirty-old-page-mixed-small-raw-and-cons" 8
    (let ((pairs (make-array 256))
          (sum 0))
      (dotimes (i 256)
        (setf (svref pairs i)
              (cons (make-array 32 :element-type 'double-float :initial-element 1.0d0)
                    (make-array 64 :element-type '(unsigned-byte 8) :initial-element 2))))
      (dotimes (round 3)
        (dotimes (j 600)
          (let ((tmp (cons j (cons (+ j 1) nil))))
            (incf sum (car tmp))))
        (dotimes (i 256)
          (let* ((p (svref pairs i))
                 (fv (car p))
                 (uv (cdr p)))
            (setf (aref fv (logand (+ i s) 31)) (float (+ i round) 1d0))
            (setf (aref uv (logand (+ i s) 63)) (logand #xff (+ i round)))
            (incf sum (aref uv (logand (+ i s) 63))))))
      (logand #xffffff sum)))

  ;; 16. Small live objects surviving GC churn
  (row19 "gc19/full-gc-index-pages-many-small-live-objects" 8
    (let ((live (make-array 512))
          (sum 0))
      (dotimes (i 512)
        (setf (svref live i)
              (vector (copy-seq "small-str") (/ (+ i 3) (+ i 7)) (+ (ash 1 70) i s))))
      (dotimes (j 600)
        (let ((tmp (make-array 64 :initial-element j)))
          (incf sum (svref tmp 0))))
      (dotimes (i 512)
        (let ((v (svref live i)))
          (incf sum (+ (length (svref v 0)) (numerator (svref v 1))))))
      (logand #xffffff sum)))

  ;; 17. Nested UWP cleanup re-throwing to outer catch + escaping tagbody across UWP
  (row19 "gc19/uwp-nested-cleanup-rethrow-and-escaping-tagbody" 400
    (let* ((*r19-uwp-dyn* s)
           (r1 (catch 'r19-outer (catch 'r19-inner (r19-uwp-rethrow 8))))
           (acc 0))
      (tagbody
       lp
         (unwind-protect
              (progn
                (incf acc 3)
                (when (< acc 12) (go lp)))
           (incf acc 1)))
      (logand #xffffff (+ r1 acc))))

  ;; 18. Hash-table, pathname, and short base-string graph GC evacuation
  (row19 "gc19/hash-table-pathname-and-bstring-graph-gc-evac" 10
    (let ((hts (make-array 64))
          (pns (make-array 128))
          (strs (make-array 256))
          (sum 0))
      (dotimes (i 64)
        (let ((h (make-hash-table :test #'eql :size 8)))
          (setf (gethash i h) (+ i s))
          (setf (svref hts i) h)))
      (dotimes (i 128)
        (setf (svref pns i) (make-pathname :directory '(:relative "d") :name "f" :type "lisp")))
      (dotimes (i 256)
        (setf (svref strs i) (copy-seq "short-key-123")))
      (dotimes (j 800)
        (let ((tmp (make-array 32 :initial-element j)))
          (incf sum (svref tmp 0))))
      (dotimes (i 64) (incf sum (gethash i (svref hts i))))
      (dotimes (i 128) (incf sum (length (pathname-name (svref pns i)))))
      (dotimes (i 256) (incf sum (length (svref strs i))))
      (logand #xffffff sum))))

;;; ============================================================================
;;; 3. ARR19 — Arrays, Displaced, Adjust, Bit-Ops & Metadata (9 rows)
;;; ============================================================================

(let* ((u8v (let ((v (make-array 64 :element-type '(unsigned-byte 8))))
              (dotimes (i 64 v) (setf (aref v i) (logand (+ (* i 3) 1) #xff)))))
       (f64v (let ((v (make-array 64 :element-type 'double-float)))
               (dotimes (i 64 v) (setf (aref v i) (+ 1.0d0 (* i 0.25d0))))))
       (fp-u8v (let ((v (make-array 48 :element-type '(unsigned-byte 8) :fill-pointer 32 :initial-element 5)))
                 (dotimes (i 32 v) (setf (aref v i) (+ i 1)))))
       (nested5d (loop repeat 2 collect
                       (loop repeat 2 collect
                             (loop repeat 2 collect
                                   (loop repeat 2 collect
                                         (loop for m below 4 collect (float (+ m 1) 1d0)))))))
       (rt-ets (vector '(unsigned-byte 8) '(signed-byte 16) 'double-float '(complex single-float)))
       (nonadj-4d (make-array '(2 2 2 3) :element-type '(signed-byte 32) :initial-element 3))
       (nonadj-0d (make-array nil :element-type 'fixnum :initial-element 5))
       (adj-0d (make-array nil :element-type 'fixnum :adjustable t :initial-element 4))
       (disp-tgt (make-array 64 :element-type '(unsigned-byte 16) :initial-element 9))
       (nonadj-disp (make-array 16 :element-type '(unsigned-byte 16) :displaced-to disp-tgt :displaced-index-offset 2))
       (u15-adj (make-array 32 :element-type '(unsigned-byte 15) :adjustable t :initial-element 1))
       (u8-adj (make-array 32 :element-type '(unsigned-byte 8) :adjustable t :initial-element 2))
       (f64-adj (make-array 32 :element-type 'double-float :adjustable t :initial-element 1.5d0))
       (f64-init32 (make-array 32 :element-type 'double-float :initial-element 2.25d0))
       (u32-base (make-array 128 :element-type '(unsigned-byte 32) :initial-element 0))
       (m2-u16 (make-array '(8 8) :element-type '(unsigned-byte 16) :initial-element 7))
       (sbv1 (make-array 1024 :element-type 'bit :initial-element 0))
       (sbv2 (make-array 1024 :element-type 'bit :initial-element 0))
       (bv-big (make-array 300 :element-type 'bit :initial-element 0))
       (bv-d1 (make-array 200 :element-type 'bit :displaced-to bv-big :displaced-index-offset 11))
       (bv-d2 (make-array 128 :element-type 'bit :displaced-to bv-d1 :displaced-index-offset 13))
       (bv-d3 (make-array 128 :element-type 'bit :displaced-to bv-d1 :displaced-index-offset 29))
       (b2d-base (make-array 128 :element-type 'bit :initial-element 0))
       (b2d-disp (make-array '(8 8) :element-type 'bit :displaced-to b2d-base :displaced-index-offset 7))
       (b5d (make-array '(2 2 2 2 4) :element-type 'bit :initial-element 0))
       (b6d (make-array '(2 2 2 2 2 2) :element-type 'bit :initial-element 0))
       (b0d (make-array nil :element-type 'bit :initial-element 1))
       (a6d (make-array '(2 2 2 2 2 2) :element-type '(unsigned-byte 16) :initial-element 0))
       (a3d (make-array '(4 4 4) :element-type 'fixnum :initial-element 0))
       (hof-fns (vector #'array-row-major-index #'array-in-bounds-p
                        (lambda (v arr i j k) (setf (aref arr i j k) v))))
       (uaet-ts (vector '(and real integer) '(and float (double-float 0.0d0 1.0d0))
                        '(and (not null) base-char)))
       (ucpt-ts (vector '(double-float (0.0d0) (1.0d0)) '(rational 1/2 3/2)
                        '(member 1 2 3) '(real 0 10))))
  (dotimes (i 1024)
    (setf (sbit sbv1 i) (logand i 1)
          (sbit sbv2 i) (logand (ash i -1) 1)))
  (dotimes (i 300) (setf (sbit bv-big i) (logand (logxor i (ash i -2)) 1)))

  ;; 19. make-array :initial-contents cross-type vec, fill-pointer vec, and 5D nested list
  (row19 "arr19/make-array-ic-cross-type-vec-fp-and-5d" 250
    (let ((a1 (make-array 64 :element-type '(unsigned-byte 16) :initial-contents u8v))
          (a2 (make-array 64 :element-type 't :initial-contents f64v))
          (a3 (make-array 32 :element-type '(unsigned-byte 8) :initial-contents fp-u8v))
          (a4 (make-array '(2 2 2 2 4) :element-type 'double-float :initial-contents nested5d)))
      (logand #xffffff (+ (aref a1 (logand s 63))
                          (truncate (aref a2 (logand s 63)))
                          (aref a3 (logand s 31))
                          (truncate (aref a4 1 1 1 1 3))))))

  ;; 20. make-array with runtime :element-type on 3D, 4D, and adjustable+fill-pointer 1D
  (row19 "arr19/make-array-runtime-et-3d-4d-and-adj-fp" 300
    (let* ((idx (logand s 3))
           (et (svref rt-ets idx))
           (ie (case idx (0 7) (1 -3) (2 1.5d0) (3 #C(1.0f0 0.5f0))))
           (a3 (make-array '(3 4 5) :element-type et :initial-element ie))
           (a4 (make-array '(2 2 3 4) :element-type et :initial-element ie))
           (af (make-array 32 :element-type et :adjustable t :fill-pointer 0)))
      (logand #xffffff (+ (array-total-size a3) (array-total-size a4) (fill-pointer af)
                          (let ((v (aref a3 1 2 3)))
                            (if (complexp v) (truncate (realpart v)) (truncate v)))))))

  ;; 21. adjust-array non-adjustable 4D, 0D, adjustable 0D, and non-adjustable re-displace
  (row19 "arr19/adjust-array-nonadj-4d-0d-and-nonadj-redisp" 300
    (let ((a4 (adjust-array nonadj-4d '(2 3 3 4) :initial-element s))
          (a0 (adjust-array nonadj-0d nil :initial-element (+ s 1)))
          (b0 (adjust-array adj-0d nil :initial-contents (+ s 2)))
          (d1 (adjust-array nonadj-disp 16 :element-type '(unsigned-byte 16) :displaced-to disp-tgt :displaced-index-offset (+ 4 (logand s 15)))))
      (logand #xffffff (+ (aref a4 1 2 2 3) (aref a0) (aref b0) (aref d1 0)))))

  ;; 22. adjust-array with explicit :element-type (narrow u15, integer range) and :initial-contents
  (row19 "arr19/adjust-array-same-et-ie-narrow-and-ic-cm" 400
    (let ((r1 (adjust-array u15-adj 48 :element-type '(unsigned-byte 15) :initial-element (+ s 1)))
          (r2 (adjust-array u8-adj 48 :element-type '(integer 0 200) :initial-element (+ s 2)))
          (r3 (adjust-array f64-adj 32 :initial-contents f64-init32)))
      (adjust-array r1 32)
      (adjust-array r2 32)
      (logand #xffffff (+ (aref r1 0) (aref r2 0) (fdigest19 (aref r3 (logand s 31)))))))

  ;; 23. vector-push-extend on displaced adjustable vec + vector-push/pop displaced to 2D
  (row19 "arr19/vpe-displaced-adj-and-push-pop-disp-to-2d" 300
    (let ((dv (make-array 64 :element-type '(unsigned-byte 32) :adjustable t :fill-pointer 0
                          :displaced-to u32-base :displaced-index-offset 8))
          (d2 (make-array 32 :element-type '(unsigned-byte 16) :fill-pointer 0
                          :displaced-to m2-u16 :displaced-index-offset 5))
          (sum 0))
      (dotimes (i 24)
        (vector-push-extend (+ i s) dv 16)
        (vector-push (+ i s) d2))
      (dotimes (i 12)
        (incf sum (vector-pop d2)))
      (logand #xffffff (+ sum (fill-pointer dv) (aref dv 10)))))

  ;; 24. Allocating bit-and/bit-xor on 1024-bit sbv + 2-level unaligned displaced bit-orc1/eqv/nand/nor
  (row19 "arr19/bit-ops-sbv-zero-fill-dead-4d-cm-and-displaced-32bit" 300
    (let ((r1 (bit-and sbv1 sbv2))
          (r2 (bit-xor sbv1 sbv2))
          (r3 (bit-orc1 bv-d2 bv-d3))
          (r4 (bit-eqv bv-d2 bv-d3))
          (r5 (bit-nand bv-d2 bv-d3))
          (r6 (bit-nor bv-d2 bv-d3)))
      (logand #xffffff (+ (sbit r1 (logand s 63)) (* 3 (sbit r2 (logand s 63)))
                          (* 5 (sbit r3 (logand s 63))) (* 7 (sbit r4 (logand s 63)))
                          (* 11 (sbit r5 (logand s 63))) (* 13 (sbit r6 (logand s 63)))))))

  ;; 25. bit/sbit on displaced 2D, 5D, 6D, and 0D bit arrays
  (row19 "arr19/bit-sbit-displaced-nd-and-0d-5d-6d-access" 400
    (let ((sum 0))
      (dotimes (i 8)
        (let ((v (logand (+ i s) 1)))
          (setf (bit b2d-disp i (logand (+ i 3) 7)) v)
          (incf sum (bit b2d-disp i (logand (+ i 3) 7)))
          (setf (sbit b5d (logand i 1) (logand (ash i -1) 1) (logand (ash i -2) 1) 1 (logand i 3)) v)
          (incf sum (sbit b5d (logand i 1) (logand (ash i -1) 1) (logand (ash i -2) 1) 1 (logand i 3)))
          (setf (sbit b6d (logand i 1) (logand (ash i -1) 1) (logand (ash i -2) 1) 0 1 0) v)
          (incf sum (sbit b6d (logand i 1) (logand (ash i -1) 1) (logand (ash i -2) 1) 0 1 0))))
      (setf (bit b0d) (logand s 1))
      (logand #xffffff (+ sum (bit b0d)))))

  ;; 26. HOF 6D array-row-major-index / array-in-bounds-p, dynamic (setf aref), and 20-arg (vector ...)
  (row19 "arr19/hof-6d-rmi-inbounds-setf-aref-and-vector-gt16" 4000
    (let ((f-rmi (svref hof-fns 0))
          (f-ib (svref hof-fns 1))
          (f-aset (svref hof-fns 2))
          (b0 (logand s 1)) (b1 (logand (ash s -1) 1)) (b2 (logand (ash s -2) 1))
          (v20 (vector 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 s)))
      (funcall f-aset (+ s 5) a3d b0 b1 b2)
      (logand #xffffff (+ (if (funcall f-ib a6d b0 b1 b2 1 0 1) 1 0)
                          (funcall f-rmi a6d b0 b1 b2 1 0 1)
                          (aref a3d b0 b1 b2)
                          (svref v20 (logand s 15))
                          (svref v20 19)))))

  ;; 27. Compound UAET (and ...) and UCPT (exclusive float bounds, rational, member, real)
  (row19 "arr19/uaet-and-ucpt-compound-and-float-bounds" 400
    (let ((sum 0))
      (dotimes (i 3)
        (when (upgraded-array-element-type (svref uaet-ts i)) (incf sum 1)))
      (dotimes (i 4)
        (when (upgraded-complex-part-type (svref ucpt-ts i)) (incf sum 2)))
      (logand #xffffff sum))))

;;; ============================================================================
;;; 4. STR19 — Strings & Characters (9 rows)
;;; ============================================================================

(let* ((alpha (code-char #x03b1))
       (greek-a (code-char #x0391))
       (ideog-sp (code-char #x3000))
       (bstr-long (bstr19 "xx__header__middle__tail__header__zz"))
       (wstr-long (wstr19 "xx__HEADER__middle__tail__header__zz"))
       (w1-long (concatenate 'string (make-string 128 :initial-element alpha) "AlphaBetaGammaDelta"))
       (w2-long (concatenate 'string (make-string 128 :initial-element greek-a) "alphabetaGAMMAdelta"))
       (w-ord1 (concatenate 'string (string alpha) "abcdefghijklmno"))
       (w-ord2 (concatenate 'string (string alpha) "abcdefghijklmnp"))
       (disp-ord (make-array 14 :element-type 'base-char :displaced-to bstr-long :displaced-index-offset 4))
       (w-1grk (concatenate 'string (make-string 200 :initial-element #\a) (string alpha) "xyz"))
       (disp-w1grk (make-array 170 :element-type 'character :displaced-to w-1grk :displaced-index-offset 30))
       (b-lat1 (concatenate 'string (make-string 50 :element-type 'base-char :initial-element #\a)
                            (string (code-char #x00ff)) "bcdef"))
       (rt-bag-uni (coerce (list #\Space #\Tab ideog-sp alpha) 'string))
       (b-trim (bstr19 "   \t  hello-world-trim-target   \t "))
       (disp-bag (make-array 3 :element-type 'character :displaced-to rt-bag-uni :displaced-index-offset 1))
       (w-trim (concatenate 'string (string ideog-sp) (string alpha) "core-text" (string alpha)))
       (bin32 (bstr19 "10110101101011011010110110101101"))
       (w-dec24 (wstr19 "123456789012345678901234"))
       (hex16-j (bstr19 "deadbeef12345678xyz"))
       (dec22-j (bstr19 "9876543210987654321098zzz"))
       (ci-list (list #\a #\B #\c #\D #\e #\F #\g #\H))
       (eq-list (list #\a #\A #\a #\A #\a #\A))
       (nonascii-12 (loop for i below 12 collect (code-char (+ #x03b1 i))))
       (w-name (wstr19 "Space"))
       (disp3-1ch (make-array 1 :element-type 'character
                              :displaced-to (make-array 2 :element-type 'character
                                                        :displaced-to (make-array 4 :element-type 'character
                                                                                  :displaced-to w-ord1
                                                                                  :displaced-index-offset 1)
                                                        :displaced-index-offset 1)
                              :displaced-index-offset 0))
       (adj-fp1 (make-array 4 :element-type 'character :adjustable t :fill-pointer 1
                            :displaced-to w-ord1 :displaced-index-offset 2))
       (mut-bstr (copy-seq "abcdefghijklmnopqrstuvwxyz")))

  ;; 28. string=/string-equal with literal first + wide subrange CI
  (row19 "str19/string-eq-literal-first-and-wide-subrange-ci" 1200
    (let ((off (+ 4 (logand s 1))))
      (logand #xffffff
              (+ (if (string= "header" bstr-long :start2 off :end2 (+ off 6)) 1 0)
                 (if (string-equal "header" wstr-long :start2 off :end2 (+ off 6)) 2 0)
                 (if (string= wstr-long "header" :start1 26 :end1 32) 4 0)
                 (if (string-equal w1-long w2-long :start1 4 :end1 140 :start2 4 :end2 140) 8 0)))))

  ;; 29. string</string-lessp/string>= on wide, displaced subrange, and literal
  (row19 "str19/string-order-wide-disp-subrange-and-literal" 1200
    (logand #xffffff
            (+ (if (string< w-ord1 w-ord2 :start1 2 :end1 15 :start2 2 :end2 15) 1 0)
               (if (string-lessp disp-ord bstr-long :start1 1 :end1 12 :start2 5 :end2 16) 2 0)
               (if (string>= w-ord1 bstr-long :start1 2 :end1 10 :start2 4 :end2 12) 4 0)
               (if (string< bstr-long "zz") 8 0))))

  ;; 30. string-upcase/downcase on wide subrange & displaced with 1 non-ASCII + latin-1 #xFF
  (row19 "str19/string-case-wide-subrange-and-disp-nonascii-3pass" 400
    (let ((u1 (string-upcase w-1grk :start 4 :end 204))
          (d1 (string-downcase disp-w1grk))
          (u2 (string-upcase b-lat1 :start 2 :end 55)))
      (logand #xffffff (+ (char-code (char u1 200)) (char-code (char d1 169)) (char-code (char u2 50))))))

  ;; 31. string-trim base-string with Unicode bag + wide-string with displaced Unicode bag
  (row19 "str19/string-trim-base-with-unicode-bag-and-disp-uni-bag" 1200
    (let ((t1 (string-trim rt-bag-uni b-trim))
          (t2 (string-left-trim rt-bag-uni b-trim))
          (t3 (string-trim disp-bag w-trim)))
      (logand #xffffff (+ (sdigest19 t1) (length t2) (sdigest19 t3)))))

  ;; 32. parse-integer bin32, wide 24-dec bignum, hex16 junk, dec22 junk
  (row19 "str19/parse-integer-bin32-wide-bignum-and-junk-hex16" 1000
    (let ((v1 (parse-integer bin32 :radix 2))
          (v2 (parse-integer w-dec24))
          (v3 (parse-integer hex16-j :radix 16 :junk-allowed t))
          (v4 (parse-integer dec22-j :junk-allowed t)))
      (logand #xffffff (+ (fold19 v1) (fold19 v2) (fold19 v3) (fold19 v4)))))

  ;; 33. make-string large (>64K) base-string + hot short runtime :initial-element
  (row19 "str19/make-string-large-double-memset-and-runtime-ie" 60
    (let ((big (make-string 70000 :element-type 'base-char :initial-element #\a))
          (ch (code-char (+ 65 (mod s 26))))
          (sum 0))
      (dotimes (i 20)
        (let ((sm (make-string 24 :element-type 'base-char :initial-element ch)))
          (incf sum (char-code (schar sm (logand i 15))))))
      (logand #xffffff (+ sum (char-code (schar big 69999))))))

  ;; 34. apply #'char-lessp / #'char-equal, HOF 5-arg char<, and 12-char non-ASCII char/=
  (row19 "str19/char-apply-ci-order-and-nonascii-neq-overflow" 800
    (let ((f-lt #'char<))
      (logand #xffffff (+ (if (apply #'char-lessp ci-list) 1 0)
                          (if (apply #'char-equal eq-list) 2 0)
                          (if (funcall f-lt #\a #\b #\c #\d #\e) 4 0)
                          (if (apply #'char/= nonascii-12) 8 0)
                          (if (apply #'char-not-equal nonascii-12) 16 0)))))

  ;; 35. name-char on char designator, symbol, wide string + char-name
  (row19 "str19/name-char-char-desig-sym-wide-and-char-name-miss" 3000
    (let* ((ch (if (evenp s) #\Space #\Newline))
           (c1 (name-char #\a))
           (c2 (name-char 'space))
           (c3 (name-char w-name))
           (nm (char-name ch)))
      (logand #xffffff (+ (if (or (null c1) (eql c1 #\a)) 1 0)
                          (if c2 (char-code c2) 0)
                          (if c3 (char-code c3) 0)
                          (length nm)))))

  ;; 36. Dynamic (setf char) / (setf schar) + 3-level displaced & adj-fp1 (character ...)
  (row19 "str19/ho-setf-char-schar-and-character-3level-disp" 6000
    (let ((f-sc (lambda (c st i) (setf (char st i) c)))
          (f-ss (lambda (c st i) (setf (schar st i) c)))
          (idx (mod s 26))
          (ch (code-char (+ 97 (mod s 26)))))
      (funcall f-sc ch mut-bstr idx)
      (funcall f-ss ch mut-bstr idx)
      (logand #xffffff (+ (char-code (schar mut-bstr idx))
                          (char-code (character disp3-1ch))
                          (char-code (character adj-fp1)))))))

;;; ============================================================================
;;; 5. NUM19 — Bignums, Ratios, Floats & Complex Numbers (9 rows)
;;; ============================================================================

(let* ((b64a (+ (ash 1 4090) (ash #x9e3779b97f4a7c15 2000) #x123456789abcdef1))
       (b64b (+ (ash 1 4088) (ash #xbf58476d1ce4e5b9 1900) #xfedcba9876543211))
       (b200 (+ (ash 1 12700) (ash #xdeadbeef12345678 6000) #x1122334455667789))
       (b80  (+ (ash 1 5100) (ash #x94d049bb133111eb 2500) #x9988776655443321))
       (b128a (+ (ash 1 8180) (ash #x123456789abcdef0 4000) #xabcdef0123456789))
       (b128b (+ (ash 1 8175) (ash #xfedcba9876543210 3900) #x13579bdf2468ace1))
       (b256 (+ (ash 1 16300) (ash #x9e3779b97f4a7c15 8000) #x7777777777777777))
       (b96  (+ (ash 1 6100) (ash #x5555555555555555 3000) #x3333333333333333))
       (b40  (+ (ash 1 2550) (ash #x1111222233334444 1200) #x5555666677778889))
       (b48a (+ (ash 1 3060) (ash #x123456789abcdef1 1500) #x9876543210fedcb1))
       (b48b (+ (ash 1 3058) (ash #xfedcba9876543211 1400) #x1234567890abcde3))
       (b32a (+ (ash 1 2040) (ash #x9e3779b97f4a7c15 1000) #x5a5a5a5a5a5a5a5b))
       (b32b (+ (ash 1 2038) (ash #xbf58476d1ce4e5b9 900)  #xa5a5a5a5a5a5a5a7))
       (cpx-bn1 (complex (+ (ash 1 62) 12345) (+ (ash 1 61) 54321)))
       (cpx-bn2 (complex (+ (ash 1 62) 99999) (- (+ (ash 1 60) 11111))))
       (bn-256 (+ (ash 1 255) #x123456789abcdef0123456789abcdef1))
       (neg-bn-256 (- bn-256))
       (bn-new (+ (ash 1 75) #xabcdef123456789))
       (bn128 (+ (ash 1 120) #x123456789abcdef))
       (bn-list (loop for i below 8 collect (+ (ash 1 130) (* i #x123456789abc))))
       ;; Exact midpoint ratio near double-float rounding boundary (2^54 + 1) / 2^54 scaled by huge factor
       (mid-ratio (/ (* (+ (ash 1 54) 1) (+ (ash 1 200) 1))
                     (* (ash 1 54) (+ (ash 1 200) 1)))))

  ;; 37. Large bignum multiply: 64x64, unbalanced 200x80, and 128x128 limbs
  (row19 "num19/bignum-mul-64limb-and-unbalanced-200x80" 40
    (let ((p1 (* (+ b64a s) b64b))
          (p2 (* (+ b200 s) b80))
          (p3 (* (+ b128a s) b128b)))
      (logand #xffffff (+ (fold19 p1) (fold19 p2) (fold19 p3)))))

  ;; 38. Large bignum div/mod: 128/64, 256/128, and 200/96 limbs
  (row19 "num19/bignum-div-mod-128-by-64-limbs" 40
    (multiple-value-bind (q1 r1) (truncate (+ b128a s) b64a)
      (multiple-value-bind (q2 r2) (floor (+ b256 s) b128b)
        (let ((r3 (mod (+ b200 s) b96)))
          (logand #xffffff (+ (fold19 q1) (fold19 r1) (fold19 q2) (fold19 r2) (fold19 r3)))))))

  ;; 39. Large bignum gcd (64 vs 40, 48 vs 48) and lcm (32 vs 32)
  (row19 "num19/bignum-gcd-32to64-limbs-unequal" 20
    (let ((g1 (gcd (+ b64a (* s 17)) (+ b40 (* s 31))))
          (g2 (gcd (+ b48a (* s 13)) (+ b48b (* s 29))))
          (l1 (lcm (+ b32a s) (+ b32b (* s 3)))))
      (logand #xffffff (+ (fold19 g1) (fold19 g2) (fold19 l1)))))

  ;; 40. Rational complex mixed arithmetic & bignum Gaussian arithmetic
  (row19 "num19/complex-rational-mixed-arith-and-bignum-parts" 400
    (let* ((a (+ #C(1/3 2/5) (+ 7 s)))
           (b (- (complex (+ 3 s) 4) 5/7))
           (c (+ #C(1/3 2/5) (+ 1.25d0 (* s 0.25d0))))
           (d (+ cpx-bn1 cpx-bn2))
           (e (* #C(3/7 5/11) #C(2/9 4/13)))
           (f (/ #C(3/7 5/11) #C(2/9 4/13))))
      (logand #xffffff (+ (numerator (realpart a)) (numerator (realpart b))
                          (fdigest19 (realpart c)) (fold19 (realpart d))
                          (numerator (realpart e)) (numerator (realpart f))))))

  ;; 41. Rational complex exp, log (1 & 2 arg), sqrt, sin, cosh, and bignum-complex signum
  (row19 "num19/complex-rational-exp-log-sqrt-sin-cos-signum" 400
    (let* ((z1 (complex (/ (+ s 1) 10) 3/4))
           (z2 (complex (+ 3 s) 4))
           (e1 (exp z1))
           (l1 (log z2))
           (l2 (log #C(6/5 8/5) 10))
           (sq (sqrt #C(3/5 4/5)))
           (sn (sin z1))
           (ch (cosh z1))
           (sg (signum cpx-bn1)))
      (logand #xffffff (+ (fdigest19 (realpart e1)) (fdigest19 (realpart l1))
                          (fdigest19 (realpart l2)) (fdigest19 (realpart sq))
                          (fdigest19 (realpart sn)) (fdigest19 (realpart ch))
                          (fdigest19 (realpart sg))))))

  ;; 42. Mixed-precision complex expt & ratio^ratio
  (row19 "num19/expt-mixed-complex-precision-and-ratio-pow-ratio" 300
    (let* ((d (* (logand s 15) 0.02d0))
           (e1 (expt (complex (+ 1.2d0 d) 0.5d0) #C(0.7f0 0.3f0)))
           (e2 (expt #C(1.2f0 0.5f0) (+ 2.5d0 d)))
           (e3 (expt (complex (+ 1.2d0 d) 0.5d0) 3/4))
           (e4 (expt (+ 3 (logand s 7)) #C(0.5d0 0.25d0)))
           (e5 (expt 2.5f0 #C(0.5f0 0.25f0)))
           (e6 (expt 9/4 1/2))
           (e7 (expt 8/27 1/3)))
      (logand #xffffff (+ (fdigest19 (realpart e1)) (fdigest19 (realpart e2))
                          (fdigest19 (realpart e3)) (fdigest19 (realpart e4))
                          (fdigest19 (realpart e5)) (fdigest19 e6) (fdigest19 e7)))))

  ;; 43. Bignum deposit-field, negative dpb, bignum-value dpb, and negative mask-field
  (row19 "num19/bignum-deposit-field-neg-dpb-and-gt128-mask" 1500
    (let ((v1 (deposit-field bn-256 (byte 40 20) (+ bn-256 s)))
          (v2 (dpb (+ #xabcdef s) (byte 24 4) neg-bn-256))
          (v3 (dpb (+ bn-new s) (byte 80 32) bn-256))
          (v4 (mask-field (byte 96 48) (- neg-bn-256 s))))
      (logand #xffffff (+ (fold19 v1) (fold19 v2) (fold19 v3) (fold19 v4)))))

  ;; 44. 2-arg ffloor/fround/ftruncate/fceiling on bignum/dfloat, big-fixnum/sfloat, ratio, mixed
  (row19 "num19/fround-fceiling-ftruncate-mixed-bignum-ratio-and-cm" 600
    (let ((df (+ 12.75d0 (* s 0.25d0)))
          (sf (+ 2.5f0 (* (logand s 7) 0.25f0)))
          (fx (+ 3 (logand s 7))))
      (multiple-value-bind (q1 r1) (ffloor (+ bn128 s) 3.5d0)
        (multiple-value-bind (q2 r2) (fround (+ 50000000 s) 3.5f0)
          (multiple-value-bind (q3 r3) (ftruncate df 5/7)
            (multiple-value-bind (q4 r4) (fceiling 100000003/70000001 3/5)
              (multiple-value-bind (q5 r5) (ffloor df sf)
                (multiple-value-bind (q6 r6) (fround sf df)
                  (multiple-value-bind (q7 r7) (fceiling df fx)
                    (multiple-value-bind (q8 r8) (ftruncate fx df)
                      (declare (ignore r1 r2 r3 r4 r5 r6 r7 r8))
                      (logand #xffffff (+ (fdigest19 q1) (fdigest19 q2)
                                          (truncate q3) (truncate q4)
                                          (truncate q5) (truncate q6)
                                          (truncate q7) (truncate q8)))))))))))))

  ;; 45. Bignum min/max, midpoint big-ratio float, and out-of-domain real asin/acos/acosh
  (row19 "num19/bignum-min-max-ratio-midpoint-float-and-real-ood-inv-trig" 400
    (let ((mn (apply #'min bn-list))
          (mx (max (+ bn128 s) (+ bn128 999) (+ bn128 500) (+ bn128 1234)))
          (fd (float mid-ratio 1d0))
          (fs (float mid-ratio 1f0))
          (as (asin (+ 2.0d0 (* (logand s 7) 0.1d0))))
          (ac (acos (+ 2.0f0 (* (logand s 7) 0.1f0))))
          (ah (acosh (+ 0.5d0 (* (logand s 3) 0.05d0)))))
      (logand #xffffff (+ (fold19 mn) (fold19 mx) (fdigest19 fd) (fdigest19 fs)
                          (fdigest19 (imagpart as)) (fdigest19 (imagpart ac))
                          (fdigest19 (imagpart ah)))))))

;;; ============================================================================
;;; 6. SEQ19 — Sequences (8 rows)
;;; ============================================================================

(let* ((u32v (let ((v (make-array 128 :element-type '(unsigned-byte 32))))
               (dotimes (i 128 v) (setf (aref v i) (+ i 1)))))
       (s32v (let ((v (make-array 128 :element-type '(signed-byte 32))))
               (dotimes (i 128 v) (setf (aref v i) (- (* i 3) 100)))))
       (s64a (let ((v (make-array 128 :element-type '(signed-byte 64))))
               (dotimes (i 128 v) (setf (aref v i) (- (* i 7) 300)))))
       (s64b (let ((v (make-array 128 :element-type '(signed-byte 64))))
               (dotimes (i 128 v) (setf (aref v i) (+ (* i 5) 11)))))
       (sv1 (let ((v (make-array 128))) (dotimes (i 128 v) (setf (svref v i) (+ i 1)))))
       (sv2 (let ((v (make-array 128))) (dotimes (i 128 v) (setf (svref v i) (+ (* i 2) 3)))))
       (str1 (bstr19 "abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ01"))
       (str2 (bstr19 "zyxwvutsrqponmlkjihgfedcba9876543210ZYXWVUTSRQPONMLKJIHGFEDCBA98"))
       (f64-base (make-array 256 :element-type 'double-float :initial-element 1.25d0))
       (disp-f64-d (make-array 96 :element-type 'double-float :displaced-to f64-base :displaced-index-offset 10))
       (disp-f64-s (make-array 96 :element-type 'double-float :displaced-to f64-base :displaced-index-offset 120))
       (u2-s (make-array 128 :element-type '(unsigned-byte 2) :initial-element 1))
       (u2-d (make-array 128 :element-type '(unsigned-byte 2) :initial-element 0))
       (s64-d (make-array 128 :element-type '(signed-byte 64) :initial-element 0))
       (c64-a (make-array 64 :element-type '(complex single-float) :initial-element #C(1.0f0 2.0f0)))
       (c64-b (make-array 64 :element-type '(complex single-float) :initial-element #C(0.5f0 0.25f0)))
       (c64-d (make-array 64 :element-type '(complex single-float) :initial-element #C(0.0f0 0.0f0)))
       (dst-list (make-list 64 :initial-element 0))
       (pair-list (loop for i below 96 collect (cons (mod i 7) i)))
       (f64-cnt (let ((v (make-array 96 :element-type 'double-float)))
                  (dotimes (i 96 v) (setf (aref v i) (float (mod i 5) 1d0)))))
       (u8-cnt (let ((v (make-array 96 :element-type '(unsigned-byte 8))))
                 (dotimes (i 96 v) (setf (aref v i) (mod i 7)))))
       (fp-sv (let ((v (make-array 128 :adjustable t :fill-pointer 96)))
                (dotimes (i 96 v) (setf (aref v i) (if (zerop (mod i 5)) :hit i)))))
       (bv-base (make-array 160 :element-type 'bit :initial-element 0))
       (disp-bv (make-array 96 :element-type 'bit :displaced-to bv-base :displaced-index-offset 17))
       (ll-a (loop for i below 200 collect i))
       (ll-b (loop for i below 200 collect (if (= i 150) 999 i)))
       (sv-s1 (coerce (loop for i below 64 collect (format nil "item-~D" i)) 'vector))
       (sv-s2 (coerce (loop for i below 64 collect (if (= i 50) "DIFF" (format nil "item-~D" i))) 'vector))
       (alpha (code-char #x03b1))
       (w-rem (let ((st (make-string 96 :initial-element #\a)))
                (dotimes (i 96 st) (when (zerop (mod i 6)) (setf (char st i) alpha)))))
       (str-list (loop for i below 64 collect (if (zerop (mod i 7)) "k" "v")))
       (disp-bstr (make-array 48 :element-type 'base-char :displaced-to str1 :displaced-index-offset 8))
       (fp-wstr (let ((st (make-array 64 :element-type 'character :adjustable t :fill-pointer 48 :initial-element #\a)))
                  (dotimes (i 48 st) (setf (char st i) (code-char (+ 65 (mod i 12)))))))
       (s16-dup (let ((v (make-array 64 :element-type '(signed-byte 16))))
                  (dotimes (i 64 v) (setf (aref v i) (mod (* i 5) 19)))))
       (sv-dup (coerce (loop for i below 48 collect (format nil "s~D" (mod i 13))) 'vector))
       (sv-sort-base (let ((v (make-array 128))) (dotimes (i 128 v) (setf (svref v i) (mod (* i 37) 128)))))
       (sorted-l (loop for i below 48 collect (* i 2)))
       (sorted-s32 (let ((v (make-array 48 :element-type '(signed-byte 32))))
                     (dotimes (i 48 v) (setf (aref v i) (+ (* i 2) 1)))))
       (sorted-f32l (loop for i below 48 collect (float (* i 2) 1f0)))
       (sorted-f32v (let ((v (make-array 48 :element-type 'single-float)))
                      (dotimes (i 48 v) (setf (aref v i) (float (+ (* i 2) 1) 1f0)))))
       (s64-ms1 (let ((v (make-array 48 :element-type '(signed-byte 64))))
                  (dotimes (i 48 v) (setf (aref v i) (if (evenp i) (* i 3) (- (* i 3)))))))
       (s64-ms2 (let ((v (make-array 48 :element-type '(signed-byte 64))))
                  (dotimes (i 48 v) (setf (aref v i) (+ (* i 3) 1)))))
       (u16-cat (make-array 24 :element-type '(unsigned-byte 16) :initial-element 7))
       (dyn-u16 '(vector (unsigned-byte 16)))
       (fill-l256 (loop for i below 256 collect i)))
  (dotimes (i 160) (setf (sbit bv-base i) (logand i 1)))

  ;; 46. map cross-type and 2-arg sv/s64/string
  (row19 "seq19/map-cross-type-and-2arg-sv-s64-str" 200
    (let ((m1 (map '(vector double-float) (lambda (x) (float x 1d0)) u32v))
          (m2 (map '(vector (signed-byte 32)) #'1+ s32v))
          (m3 (map 'vector #'+ sv1 sv2))
          (m4 (map '(vector (signed-byte 64)) #'+ s64a s64b))
          (m5 (map 'string (lambda (a b) (if (char< a b) b a)) str1 str2)))
      (logand #xffffff (+ (truncate (aref m1 s)) (aref m2 s) (svref m3 s) (aref m4 s) (char-code (char m5 s))))))

  ;; 47. map-into displaced f64, u2, s64, c64, and 2-src into list
  (row19 "seq19/map-into-disp-and-s64-u2-c64-list2" 200
    (map-into disp-f64-d #'1+ disp-f64-s)
    (map-into u2-d (lambda (x) (logxor x 3)) u2-s)
    (map-into s64-d #'1+ s64a)
    (map-into c64-d #'+ c64-a c64-b)
    (map-into dst-list #'+ sv1 sv2)
    (logand #xffffff (+ (truncate (aref disp-f64-d s)) (aref u2-d s) (aref s64-d s)
                        (truncate (realpart (aref c64-d (logand s 63)))) (car dst-list))))

  ;; 48. count with :key, :test #'equalp/#'equal on typed/bit vecs, and fill-pointer sv
  (row19 "seq19/count-key-equalp-and-fp-sv" 300
    (logand #xffffff (+ (count 3 pair-list :key #'car)
                        (count 2.0d0 f64-cnt :test #'equalp)
                        (count 5 u8-cnt :test #'equal)
                        (count :hit fp-sv)
                        (count 1 disp-bv :test #'equalp))))

  ;; 49. mismatch on lists and simple-vectors with :test #'equal / #'equalp / #'string=
  (row19 "seq19/mismatch-lists-and-sv-equal-equalp" 300
    (logand #xffffff (+ (or (mismatch ll-a ll-b) 0)
                        (or (mismatch sv-s1 sv-s2 :test #'equal) 0)
                        (or (mismatch sv-s1 sv-s2 :test #'equalp) 0)
                        (or (mismatch sv-s1 sv-s2 :test #'string=) 0))))

  ;; 50. remove/delete on wide-string, s64, c64, and lists with :test/:count/:key
  (row19 "seq19/remove-delete-wide-str-s64-c64-and-list-test" 200
    (let ((r1 (remove alpha w-rem :test #'char-equal))
          (r2 (delete -100 (copy-seq s64a)))
          (r3 (remove #C(1.0f0 2.0f0) c64-a :count 8))
          (r4 (remove "k" str-list :test #'equal :count 4))
          (r5 (remove 3 pair-list :key #'car)))
      (logand #xffffff (+ (length r1) (length r2) (length r3) (length r4) (length r5)))))

  ;; 51. remove/delete-duplicates on displaced bstr, fp wstr, s16, and sv :test #'equal
  (row19 "seq19/remove-delete-duplicates-disp-str-and-sv-equal" 150
    (let ((d1 (remove-duplicates disp-bstr))
          (d2 (delete-duplicates (make-array 48 :element-type 'character :adjustable t :fill-pointer 48 :initial-contents fp-wstr)
                                 :test #'char-equal))
          (d3 (delete-duplicates (copy-seq s16-dup)))
          (d4 (delete-duplicates (copy-seq sv-dup) :test #'equal)))
      (logand #xffffff (+ (length d1) (length d2) (length d3) (length d4)))))

  ;; 52. sort/stable-sort displaced/fp sv + merge list with s32/f32 + keyed s64 merge
  (row19 "seq19/sort-disp-sv-and-merge-list-typed-disp" 100
    (let* ((buf (copy-seq sv-sort-base))
           (dsv (make-array 64 :displaced-to buf :displaced-index-offset 16))
           (fsv (make-array 64 :adjustable t :fill-pointer 64 :initial-contents dsv))
           (s1 (sort dsv #'<))
           (s2 (stable-sort fsv #'<))
           (m1 (merge '(vector (signed-byte 32)) (copy-list sorted-l) (copy-seq sorted-s32) #'<))
           (m2 (merge '(vector single-float) (copy-list sorted-f32l) (copy-seq sorted-f32v) #'<))
           (m3 (merge '(vector (signed-byte 64)) (copy-seq s64-ms1) (copy-seq s64-ms2) #'< :key #'abs)))
      (logand #xffffff (+ (aref s1 0) (aref s2 63) (aref m1 10) (truncate (aref m2 10)) (aref m3 10)))))

  ;; 53. concatenate 'list (5 seqs), runtime typed 4-seq concatenate, and fill list range
  (row19 "seq19/concatenate-list-5seq-and-fill-list-range" 250
    (let ((c1 (concatenate 'list '(1 2 3 4) #(5 6 7 8) '(9 10 11 12) #(13 14 15 16) '(17 18 19 20)))
          (c2 (concatenate dyn-u16 u16-cat u16-cat u16-cat u16-cat))
          (fl (fill (copy-list fill-l256) s :start 4 :end 20)))
      (logand #xffffff (+ (length c1) (length c2) (nth 10 fl))))))

;;; ============================================================================
;;; 7. LIST19 — Lists & Trees (8 rows)
;;; ============================================================================

(let* ((str-alist32 (loop for i below 32 collect (cons (format nil "k~D" i) (format nil "v~D" i))))
       (str-tree19 (list (list "k0" "k15" (list "k31" "miss")) (list "k7" (list "k22" "miss2"))))
       (char-alist32 (loop for i below 26 collect (cons (code-char (+ 97 i)) (code-char (+ 65 i)))))
       (char-tree19 (list (list #\a #\z (list #\m #\0)) (list #\B (list #\q #\9))))
       (flt-alist32 (loop for i below 32 collect (cons (float i 1d0) (float (+ i 100) 1d0))))
       (flt-tree19 (list (list 1.0d0 15.0d0 (list 31.0d0 99.0d0)) (list 7.0d0 (list 22.0d0 88.0d0))))
       (l80-a (loop for i below 80 collect (* i 2)))
       (l80-b (loop for i below 80 collect (+ (* i 2) 40)))
       (str80-a (loop for i below 80 collect (format nil "s~D" i)))
       (str80-b (loop for i below 80 collect (format nil "s~D" (+ i 40))))
       (pair32-a (loop for i below 32 collect (cons i (* i 2))))
       (pair32-b (loop for i below 32 collect (cons (+ i 16) (* i 3))))
       (str160 (loop for i below 160 collect (format nil "e~D" (mod i 15))))
       (str15 (loop for i below 15 collect (format nil "e~D" i)))
       (df64-a (loop for i below 64 collect (float (mod i 32) 1d0)))
       (df64-b (loop for i below 64 collect (float i 1d0)))
       (l-u2-a (loop repeat 12 collect (make-array 32 :element-type '(unsigned-byte 2) :initial-element 2)))
       (l-u2-b (loop repeat 12 collect (make-array 32 :element-type '(unsigned-byte 2) :initial-element 2)))
       (l-sv-i (loop repeat 12 collect (coerce (loop for j below 16 collect j) 'vector)))
       (l-u32  (loop repeat 12 collect (make-array 16 :element-type '(unsigned-byte 32)
                                                   :initial-contents (loop for j below 16 collect j))))
       (l-f64  (loop repeat 12 collect (make-array 16 :element-type 'double-float :initial-element 1.5d0)))
       (l-f32  (loop repeat 12 collect (make-array 16 :element-type 'single-float :initial-element 1.5f0)))
       (te-s1 (copy-tree '(("alpha" . "beta") . ("gamma" . "delta"))))
       (te-s2 (copy-tree '(("ALPHA" . "BETA") . ("GAMMA" . "DELTA"))))
       (te-s3 (copy-tree '(("x" . "y") . ("z" . "w"))))
       (te-sf1 (copy-tree '((1.5f0 . 2.5f0) . (3.5f0 . 4.5f0))))
       (te-sf2 (copy-tree '((1.5d0 . 2.5d0) . (3.5d0 . 4.5d0))))
       (te-num1 (copy-tree '((1 . 2) . (3 . 4))))
       (te-num3 (copy-tree '((5 . 6) . (7 . 8))))
       (sub-stree '(("keep" . "target") . (("target" . "other") . ("keep" . "TARGET"))))
       (sub-ftree '((1.5d0 . 3.5d0) . ((3.5d0 . 2.5d0) . (4.5d0 . 3.5d0))))
       (wstr-t1 (list (wstr19 "hello-wide-1") (list (wstr19 "hello-wide-2") (wstr19 "hello-wide-3"))))
       (wstr-t2 (list (wstr19 "hello-wide-1") (list (wstr19 "hello-wide-2") (wstr19 "hello-wide-3"))))
       (bstr-base (bstr19 "xx-disp-string-content-yy"))
       (disp-sl1 (loop repeat 10 collect (make-array 16 :element-type 'base-char :displaced-to bstr-base :displaced-index-offset 3)))
       (disp-sl2 (loop repeat 10 collect (make-array 16 :element-type 'base-char :displaced-to bstr-base :displaced-index-offset 3)))
       (bv-src (make-array 64 :element-type 'bit :initial-element 1))
       (disp-bl1 (loop repeat 10 collect (make-array 32 :element-type 'bit :displaced-to bv-src :displaced-index-offset 7)))
       (disp-bl2 (loop repeat 10 collect (make-array 32 :element-type 'bit :displaced-to bv-src :displaced-index-offset 7)))
       (l9-32 (loop for i below 9 collect (loop for j below 32 collect (+ (* i 10) j))))
       (ra-alist (loop for i below 48 collect (cons i (list 'tag (* i 3))))))

  ;; 54. sublis/nsublis with 32-entry string=, char-equal, and float =
  (row19 "list19/sublis-nsublis-string-eq-and-float-num-eq-long" 150
    (let* ((k-str (lambda (x) (if (stringp x) x "")))
           (k-ch  (lambda (x) (if (characterp x) x #\Null)))
           (k-num (lambda (x) (if (numberp x) x -1.0d0)))
           (r1 (sublis str-alist32 str-tree19 :key k-str :test #'string=))
           (r2 (nsublis str-alist32 (copy-tree str-tree19) :key k-str :test #'string=))
           (r3 (sublis char-alist32 char-tree19 :key k-ch :test #'char-equal))
           (r4 (sublis flt-alist32 flt-tree19 :key k-num :test #'=)))
      (logand #xffffff (+ (sdigest19 (caar r1)) (sdigest19 (caar r2))
                          (char-code (caar r3)) (truncate (caar r4))))))

  ;; 55. nset-exclusive-or large destructive + custom pred
  (row19 "list19/nset-exclusive-or-large-destructive-and-custom-pred" 120
    (let ((r1 (nset-exclusive-or (copy-list l80-a) (copy-list l80-b)))
          (r2 (nset-exclusive-or (copy-list str80-a) (copy-list str80-b) :test #'equal))
          (r3 (set-exclusive-or pair32-a pair32-b :test (lambda (a b) (= (car a) (car b))))))
      (logand #xffffff (+ (length r1) (* 3 (length r2)) (* 5 (length r3))))))

  ;; 56. subsetp asymmetric 160x15 (equal/string-equal) and double-float :test #'=
  (row19 "list19/subsetp-asym-n2-15-and-float-num-eq" 200
    (logand #xffffff (+ (if (subsetp str160 str15 :test #'equal) 1 0)
                        (if (subsetp str160 str15 :test #'string-equal) 2 0)
                        (if (subsetp df64-a df64-b :test #'=) 4 0))))

  ;; 57. equalp on u2 vectors and cross-type vectors (sv vs u32, f64 vs f32) in lists
  (row19 "list19/equalp-u2-and-cross-type-vecs-in-lists" 250
    (logand #xffffff (+ (if (equalp l-u2-a l-u2-b) 1 0)
                        (if (equalp l-sv-i l-u32) 2 0)
                        (if (equalp l-f64 l-f32) 4 0))))

  ;; 58. tree-equal with string-equal, :test-not #'equal / #'equalp, and sf/df equalp
  (row19 "list19/tree-equal-test-not-equal-equalp-and-string-equal" 1200
    (let ((a1 (if (evenp s) te-s1 te-s2))
          (b1 (if (evenp s) te-s2 te-s1)))
      (logand #xffffff (+ (if (tree-equal a1 b1 :test #'string-equal) 1 0)
                          (if (tree-equal a1 te-s3 :test-not #'equal) 2 0)
                          (if (tree-equal te-sf1 te-sf2 :test #'equalp) 4 0)
                          (if (tree-equal te-num1 te-num3 :test-not #'equalp) 8 0)))))

  ;; 59. subst/nsubst with string=, string-equal, =, and :test-not #'equal
  (row19 "list19/subst-nsubst-string-eq-num-eq-and-test-not-equal" 600
    (let* ((ks (lambda (x) (if (stringp x) x "")))
           (kn (lambda (x) (if (numberp x) x -1.0d0)))
           (r1 (subst "X" "target" sub-stree :key ks :test #'string=))
           (r2 (nsubst "X" "TARGET" (copy-tree sub-stree) :key ks :test #'string-equal))
           (r3 (subst 0.0d0 3.5d0 sub-ftree :key kn :test #'=))
           (r4 (subst "Z" "keep" '("keep" . "other") :test-not #'equal)))
      (logand #xffffff (+ (sdigest19 (cdar r1)) (sdigest19 (cdar r2))
                          (truncate (cdar r3)) (if (stringp r4) (length r4) (length (cdr r4)))))))

  ;; 60. equal on wide-string trees, displaced string lists, and displaced bit-vector lists
  (row19 "list19/equal-wide-string-trees-and-disp-bitvec-lists" 600
    (logand #xffffff (+ (if (equal wstr-t1 wstr-t2) 1 0)
                        (if (equal disp-sl1 disp-sl2) 2 0)
                        (if (equal disp-bl1 disp-bl2) 4 0))))

  ;; 61. 9-list mapl/maplist/mapcon/mapc + rassoc-if/member-if-not with :key #'cadr
  (row19 "list19/mapl-maplist-mapcon-mapc-9lists-and-rassoc-if-key" 150
    (let* ((a0 (nth 0 l9-32)) (a1 (nth 1 l9-32)) (a2 (nth 2 l9-32))
           (a3 (nth 3 l9-32)) (a4 (nth 4 l9-32)) (a5 (nth 5 l9-32))
           (a6 (nth 6 l9-32)) (a7 (nth 7 l9-32)) (a8 (nth 8 l9-32))
           (acc 0))
      (mapl (lambda (x0 x1 x2 x3 x4 x5 x6 x7 x8)
              (incf acc (+ (car x0) (car x1) (car x2) (car x3) (car x4) (car x5) (car x6) (car x7) (car x8))))
            a0 a1 a2 a3 a4 a5 a6 a7 a8)
      (mapc (lambda (x0 x1 x2 x3 x4 x5 x6 x7 x8)
              (incf acc (+ x0 x1 x2 x3 x4 x5 x6 x7 x8)))
            a0 a1 a2 a3 a4 a5 a6 a7 a8)
      (let ((ml (maplist (lambda (x0 x1 x2 x3 x4 x5 x6 x7 x8)
                           (+ (car x0) (car x1) (car x2) (car x3) (car x4) (car x5) (car x6) (car x7) (car x8)))
                         a0 a1 a2 a3 a4 a5 a6 a7 a8))
            (mc (mapcon (lambda (x0 x1 x2 x3 x4 x5 x6 x7 x8)
                          (when (evenp (car x0))
                            (list (+ (car x0) (car x1) (car x2) (car x3) (car x4) (car x5) (car x6) (car x7) (car x8)))))
                        a0 a1 a2 a3 a4 a5 a6 a7 a8))
            (ra (rassoc-if (lambda (v) (> v 100)) ra-alist :key #'cadr))
            (mi (member-if-not (lambda (v) (< v 100)) (mapcar #'cdr ra-alist) :key #'cadr)))
        (logand #xffffff (+ acc (car ml) (length mc) (if ra (car ra) 0) (length mi)))))))

;;; ============================================================================
;;; 8. HASH19 — Hash Tables & Packages (8 rows)
;;; ============================================================================

(defstruct r19-hash-rec (a 0) (b 0))

(let* ((diag-keys (let ((v (make-array 96)))
                    (dotimes (i 96 v)
                      (setf (svref v i) (if (< i 64)
                                            (complex (float (+ i 1) 1d0) (float (+ i 1) 1d0))
                                            (complex (float (- i 63) 1d0) (float (- 96 i) 1d0)))))))
       (ht-diag (let ((h (make-hash-table :test #'equalp)))
                  (dotimes (i 96 h) (setf (gethash (svref diag-keys i) h) (+ i 1)))))
       (big-keys (let ((v (make-array 96)))
                   (dotimes (i 96 v)
                     (setf (svref v i) (if (< i 48)
                                           (ash (+ i 1) 64)
                                           (* (float (- i 47) 1d0) 1.0d40))))))
       (ht-big (let ((h (make-hash-table :test #'equalp)))
                 (dotimes (i 96 h) (setf (gethash (svref big-keys i) h) (+ i 1)))))
       (pfx7-keys (let ((v (make-array 96)))
                    (dotimes (i 96 v)
                      (setf (svref v i) (list 'a 'b 'c 'd 'e 'f i (+ i 1))))))
       (ht-pfx7 (let ((h (make-hash-table :test #'equalp)))
                  (dotimes (i 96 h) (setf (gethash (svref pfx7-keys i) h) (+ i 1)))))
       (nar-keys (let ((v (make-array 48)))
                   (dotimes (i 48 v)
                     (setf (svref v i)
                           (case (mod i 3)
                             (0 (let ((a (make-array 16 :element-type '(unsigned-byte 7) :initial-element 1)))
                                  (setf (aref a 0) (logand i #x7f)) a))
                             (1 (let ((a (make-array 16 :element-type '(signed-byte 15) :initial-element -2)))
                                  (setf (aref a 0) i) a))
                             (2 (let ((a (make-array '(4 4) :element-type '(unsigned-byte 7) :initial-element 3)))
                                  (setf (aref a 0 0) (logand i #x7f)) a)))))))
       (ht-nar (let ((h (make-hash-table :test #'equalp)))
                 (dotimes (i 48 h) (setf (gethash (svref nar-keys i) h) (+ i 1)))))
       (ht-xvec (let ((h (make-hash-table :test #'equalp)))
                  (setf (gethash (vector 1 2 3 4 5 6 7 8) h) 11
                        (gethash (vector -10 20 -30 40 -50 60 -70 80) h) 22
                        (gethash (vector #C(1.0d0 2.0d0) #C(3.0d0 4.0d0) #C(5.0d0 6.0d0) #C(7.0d0 8.0d0)) h) 33
                        (gethash (vector #\h #\e #\l #\l #\o) h) 44)
                  h))
       (xv-u8 (make-array 8 :element-type '(unsigned-byte 8) :initial-contents '(1 2 3 4 5 6 7 8)))
       (xv-s64 (make-array 8 :element-type '(signed-byte 64) :initial-contents '(-10 20 -30 40 -50 60 -70 80)))
       (xv-c128 (make-array 4 :element-type '(complex double-float)
                            :initial-contents '(#C(1.0d0 2.0d0) #C(3.0d0 4.0d0) #C(5.0d0 6.0d0) #C(7.0d0 8.0d0))))
       (xv-str (bstr19 "hello"))
       (pfx16-keys (let ((v (make-array 48)))
                     (dotimes (i 48 v)
                       (setf (svref v i) (list 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 i (+ i 1))))))
       (ht-pfx16 (let ((h (make-hash-table :test #'equal)))
                   (dotimes (i 48 h) (setf (gethash (svref pfx16-keys i) h) (+ i 1)))))
       (bn-rat (/ (+ (ash 1 80) 17) (+ (ash 1 79) 3)))
       (bn-cpx (complex (ash 7 70) (ash 9 71)))
       (hrec (make-r19-hash-rec :a 10 :b 20)))

  ;; 62. equalp hash-table with diagonal & swapped complex keys (XOR collision bug)
  (row19 "hash19/equalp-ht-diagonal-complex-collision" 40
    (let ((sum 0))
      (dotimes (i 96)
        (incf sum (or (gethash (svref diag-keys i) ht-diag) 0)))
      (logand #xffffff sum)))

  ;; 63. equalp hash-table with (ash k 64) bignums & (* k 1.0d40) floats (limb0 collision bug)
  (row19 "hash19/equalp-ht-bignum-mult-2p64-and-large-float" 40
    (let ((sum 0))
      (dotimes (i 96)
        (incf sum (or (gethash (svref big-keys i) ht-big) 0)))
      (logand #xffffff sum)))

  ;; 64. equalp hash-table with lists sharing a 6-element prefix (depth-6 collision bug)
  (row19 "hash19/equalp-ht-lists-shared-prefix7-collision" 40
    (let ((sum 0))
      (dotimes (i 96)
        (incf sum (or (gethash (svref pfx7-keys i) ht-pfx7) 0)))
      (logand #xffffff sum)))

  ;; 65. equalp hash-table with narrow-integer (u7, s15, 2D u7) array keys
  (row19 "hash19/equalp-ht-narrow-int-vecs-and-arrays" 80
    (let ((sum 0))
      (dotimes (i 48)
        (incf sum (or (gethash (svref nar-keys i) ht-nar) 0)))
      (logand #xffffff sum)))

  ;; 66. equalp hash-table cross-type vector probes (sv vs u8/s64/c128/base-string)
  (row19 "hash19/equalp-ht-cross-type-vec-probes-sv-u8-s64-c128" 800
    (logand #xffffff (+ (or (gethash xv-u8 ht-xvec) 0)
                        (or (gethash xv-s64 ht-xvec) 0)
                        (or (gethash xv-c128 ht-xvec) 0)
                        (or (gethash xv-str ht-xvec) 0))))

  ;; 67. sxhash on bignum ratio/complex/struct + equal hash-table on 16-prefix fixnum lists
  (row19 "hash19/sxhash-bignum-ratio-cpx-and-long-list-prefix16" 80
    (let ((sum 0))
      (when (and (integerp (sxhash bn-rat)) (integerp (sxhash bn-cpx)) (integerp (sxhash hrec)))
        (incf sum 3))
      (dotimes (i 48)
        (incf sum (or (gethash (svref pfx16-keys i) ht-pfx16) 0)))
      (logand #xffffff sum))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (dolist (nm '("R19-BASE" "R19-SHAD" "R19-SRC"))
    (when (find-package nm) (delete-package nm)))
  (let ((base (make-package "R19-BASE" :use nil))
        (src (make-package "R19-SRC" :use nil)))
    (dotimes (i 160) (export (intern (format nil "E~D" i) base) base))
    (dotimes (i 16) (intern (format nil "X~D" i) src))
    (let ((shad (make-package "R19-SHAD" :use (list base))))
      (dotimes (i 16) (shadow (list (format nil "E~D" i)) shad))
      (let ((si (loop for i below 12 collect (intern (format nil "X~D" i) src))))
        (shadowing-import si shad)))))

(let* ((shad-pkg (find-package "R19-SHAD"))
       (src-pkg (find-package "R19-SRC"))
       (imp-syms (loop for i below 16 collect (intern (format nil "X~D" i) src-pkg)))
       (w-sym-name (concatenate 'string (string (code-char #x03b1)) "SYM")))

  ;; 68. do-symbols on package with >8 shadowing symbols using 160-export base
  (row19 "hash19/pkg-shadow-gt8-and-do-symbols-inherited-fallback" 150
    (let ((cnt 0))
      (do-symbols (sym shad-pkg)
        (incf cnt (length (symbol-name sym))))
      (logand #xffffff cnt)))

  ;; 69. Batch import/export/unexport of 16 symbols + wide-string unintern
  (row19 "hash19/pkg-batch-import-unexport-and-wide-unintern" 120
    (let ((tmp (make-package "R19-BTMP" :use nil)))
      (unwind-protect
           (progn
             (import imp-syms tmp)
             (export imp-syms tmp)
             (unexport imp-syms tmp)
             (let ((ws (intern w-sym-name tmp)))
               (shadow (list w-sym-name) tmp)
               (let ((u (unintern ws tmp)))
                 (logand #xffffff (+ (if u 1 0) (if (find-symbol "X5" tmp) 2 0))))))
        (delete-package tmp)))))

;;; ============================================================================
;;; 9. CLOS19 — CLOS, Types, Structs & Conditions (7 rows)
;;; ============================================================================

(defclass r19-t0 () ((v :initarg :v :initform 0 :accessor r19-tv)))
(defclass r19-t1 (r19-t0) ()) (defclass r19-t2 (r19-t0) ())
(defclass r19-t3 (r19-t0) ()) (defclass r19-t4 (r19-t0) ())

(defgeneric r19-gf3 (a b c))
(defmethod r19-gf3 ((a r19-t0) (b r19-t0) (c r19-t0)) (+ (r19-tv a) (r19-tv b) (r19-tv c)))
(defmethod r19-gf3 ((a r19-t1) (b r19-t2) (c r19-t3)) (+ (r19-tv a) (* 2 (r19-tv b)) (* 3 (r19-tv c))))
(defmethod r19-gf3 ((a r19-t2) (b r19-t3) (c r19-t4)) (+ (* 2 (r19-tv a)) (r19-tv b) (r19-tv c)))
(defmethod r19-gf3 ((a r19-t4) (b r19-t1) (c r19-t2)) (+ (r19-tv a) (r19-tv b) (* 4 (r19-tv c))))

(defclass r19-da () ((a :initarg :a :initform 1) (b :initarg :b :initform 2)
                     (c :initarg :c :initform 3) (d :initarg :d :initform 4)
                     (e :initarg :e :initform 5)))
(defclass r19-db (r19-da) ())
(defclass r19-dc (r19-da) ())
(defclass r19-dd (r19-db r19-dc) ())
(defclass r19-de (r19-dd) ())
(defclass r19-df (r19-db r19-dc) ())

(defmethod slot-missing (class (obj r19-da) slot-name operation &optional new-value)
  (declare (ignore class operation new-value))
  (if (eq slot-name 'r19-virtual) 42 0))

(defgeneric r19-diam-op (x &key scale bias))
(defmethod r19-diam-op ((x r19-da) &key (scale 1) (bias 0)) (+ (* scale (slot-value x 'a)) bias))
(defmethod r19-diam-op ((x r19-db) &key (scale 1) (bias 0))
  (+ 1 (if (next-method-p) (call-next-method x :scale (+ scale 1) :bias (+ bias 1)) 0)))
(defmethod r19-diam-op ((x r19-dc) &key (scale 1) (bias 0))
  (+ 2 (if (next-method-p) (call-next-method x :scale (+ scale 1) :bias (+ bias 2)) 0)))
(defmethod r19-diam-op ((x r19-dd) &key (scale 1) (bias 0))
  (+ 3 (if (next-method-p) (call-next-method x :scale (+ scale 1) :bias (+ bias 3)) 0)))
(defmethod r19-diam-op ((x r19-de) &key (scale 1) (bias 0))
  (+ 4 (if (next-method-p) (call-next-method x :scale (+ scale 1) :bias (+ bias 4)) 0)))

(defclass r19-cc-a () ((x :initarg :x :initform 1 :accessor r19-cc-x)))
(defclass r19-cc-b ()
  ((x :initarg :x :initform 1 :accessor r19-cc-x)
   (p :initform (cons 1 2) :accessor r19-cc-p)
   (v :initform (make-array 2 :initial-element 3) :accessor r19-cc-v)))

(deftype r19-small-pos () '(and fixnum (integer 1 500)))

(define-condition r19-warn (simple-warning) ())
(define-condition r19-err (simple-error) ())

(let* ((tvec (vector (make-instance 'r19-t0 :v 1) (make-instance 'r19-t1 :v 2)
                     (make-instance 'r19-t2 :v 3) (make-instance 'r19-t3 :v 4)
                     (make-instance 'r19-t4 :v 5)))
       (de-inst (make-instance 'r19-de :a 3 :b 4 :c 5 :d 6 :e 7))
       (diam-objs (vector (make-instance 'r19-da) (make-instance 'r19-db)
                          (make-instance 'r19-dc) (make-instance 'r19-dd)
                          (make-instance 'r19-de) (make-instance 'r19-df)))
       (cc-obj (make-instance 'r19-cc-a :x 9))
       (tp-u8 (make-array 16 :element-type '(unsigned-byte 8) :initial-element 1))
       (tp-f64 (make-array 8 :element-type 'double-float :initial-element 1.0d0))
       (tp-str (bstr19 "12345678"))
       (tp-bv (make-array 16 :element-type 'bit :initial-element 0))
       (tp-specs (vector '(vector (unsigned-byte 8) 16) '(vector double-float 8)
                         '(complex double-float) '(complex single-float)
                         '(mod 1000) '(string 8) '(bit-vector 16)))
       (st-pairs (vector '((string 10) . (vector character 10))
                         '((member :a :b :c) . (and symbol (not null)))
                         '((mod 256) . (unsigned-byte 8))
                         '((complex double-float) . (complex real))
                         '(r19-small-pos . (integer 0 1000))))
       (d-ch-base (bstr19 "xx0123456789abcdefyy"))
       (disp-ch16 (make-array 16 :element-type 'base-char :displaced-to d-ch-base :displaced-index-offset 2))
       (d-f64-base (make-array 32 :element-type 'double-float :initial-element 2.5d0))
       (disp-f64-16 (make-array 16 :element-type 'double-float :displaced-to d-f64-base :displaced-index-offset 4))
       (fp-f64-16 (make-array 24 :element-type 'double-float :fill-pointer 16 :initial-element 3.5d0)))

  ;; 70. Ternary 5x5x5 polymorphic GF dispatch (125 class triples)
  (row19 "clos19/gf-ternary-poly-cache-thrash-4x4x4" 80
    (let ((sum 0))
      (dotimes (i 5)
        (let ((ai (svref tvec i)))
          (dotimes (j 5)
            (let ((bj (svref tvec j)))
              (dotimes (k 5)
                (incf sum (r19-gf3 ai bj (svref tvec k))))))))
      (logand #xffffff sum)))

  ;; 71. Diamond MI with &key + next-method-p + call-next-method with modified &key args
  (row19 "clos19/gf-diamond-mi-cnm-next-method-p-key" 400
    (logand #xffffff (r19-diam-op de-inst :scale (+ 1 (logand s 3)) :bias s)))

  ;; 72. change-class with non-literal :initform and symbol class name
  (row19 "clos19/change-class-nonlit-initform-and-sym-dispatch" 200
    (change-class cc-obj 'r19-cc-b)
    (let ((v (+ (car (r19-cc-p cc-obj)) (aref (r19-cc-v cc-obj) 0) (r19-cc-x cc-obj))))
      (change-class cc-obj 'r19-cc-a)
      (logand #xffffff v)))

  ;; 73. with-slots across 6 diamond subclasses + slot-missing method
  (row19 "clos19/with-slots-poly-diamond-and-slot-missing" 400
    (let ((sum 0))
      (dotimes (i 6)
        (let ((o (svref diam-objs i)))
          (with-slots (a b c d e) o
            (setf a (logand #xff (+ a 1)))
            (incf sum (+ a b c d e)))
          (incf sum (slot-value o 'r19-virtual))))
      (logand #xffffff sum)))

  ;; 74. Dynamic typep on sized vector/string/bit-vector, complex, and mod
  (row19 "clos19/typep-dyn-vector-et-complex-mod-string-len" 600
    (logand #xffffff
            (+ (if (typep tp-u8 (svref tp-specs 0)) 1 0)
               (if (typep tp-f64 (svref tp-specs 1)) 2 0)
               (if (typep #C(1.0d0 2.0d0) (svref tp-specs 2)) 4 0)
               (if (typep #C(1.0f0 2.0f0) (svref tp-specs 3)) 8 0)
               (if (typep 500 (svref tp-specs 4)) 16 0)
               (if (typep tp-str (svref tp-specs 5)) 32 0)
               (if (typep tp-bv (svref tp-specs 6)) 64 0))))

  ;; 75. Dynamic subtypep on sized string, member, mod, complex, and deftype
  (row19 "clos19/subtypep-dyn-string-bitvec-member-mod-deftype" 500
    (let ((sum 0))
      (dotimes (i 5)
        (let ((pair (svref st-pairs i)))
          (when (subtypep (car pair) (cdr pair))
            (incf sum (ash 1 i)))))
      (logand #xffffff sum)))

  ;; 76. coerce displaced/fp vectors + cerror/continue, warn/muffle-warning & compute-restarts
  (row19 "clos19/coerce-disp-vecs-and-conditions-cerror-compute-restarts" 200
    (let* ((c1 (coerce disp-ch16 '(simple-string 16)))
           (c2 (coerce disp-f64-16 '(simple-vector 16)))
           (c3 (coerce fp-f64-16 '(simple-array double-float (*))))
           (rcnt 0))
      (handler-bind ((r19-err (lambda (c)
                                (incf rcnt (length (compute-restarts c)))
                                (continue c)))
                     (r19-warn (lambda (c) (muffle-warning c))))
        (cerror "ok" 'r19-err :format-control "e~D" :format-arguments (list s))
        (warn 'r19-warn :format-control "w~D" :format-arguments (list s)))
      (logand #xffffff (+ (char-code (char c1 0)) (truncate (svref c2 0))
                          (truncate (aref c3 0)) (if (> rcnt 0) 1 0))))))

;;; ============================================================================
;;; 10. IO19 — Format, Printer, Reader, Streams & Pathnames (7 rows)
;;; ============================================================================

(defun r19-fmt-tag (stream arg colonp atp &rest params)
  (declare (ignore colonp atp params))
  (write-char #\< stream)
  (princ arg stream)
  (write-char #\> stream))

(defstruct r19-io-rec
  (a 1 :type fixnum)
  (b 2.5d0 :type double-float)
  (c "hi")
  (d 3 :type fixnum)
  (e 4.25d0 :type double-float)
  (f 'ok))

(let* ((dyn-dollar "~3,2,10,'0$ ~2,1,8@$ ~/cl-user::r19-fmt-tag/")
       (dyn-just "~24<~A~;~D~;~A~;~D~>")
       (fmtr-ind (formatter "~A=~D"))
       (flt-arr (vector 1.25f0 -3.5f0 1.25d0 -9.75d0 1.25d-12 9.75d18))
       (int-arr (vector 255 65535 (+ (ash 1 70) 1234567)))
       (m2-io (make-array '(4 4) :initial-contents '((1 2 3 4) (5 6 7 8) (9 10 11 12) (13 14 15 16))))
       (m3-io (make-array '(2 2 2) :initial-contents '(((1 2) (3 4)) ((5 6) (7 8)))))
       (rec-io (make-r19-io-rec))
       (custom-rt (let ((rt (copy-readtable nil)))
                    (set-dispatch-macro-character #\# #\Z (lambda (st sc arg) (declare (ignore sc arg)) (read st t nil t)) rt)
                    rt))
       (dst-rt (copy-readtable nil))
       (rd-radix-in "(#b10110101101011011010110110101101 #o7765432101234567 #36rZZZZZZZZZ #*1011001110101 #| a #| b |# c |# `(a ,b ,@c))")
       (w-lines (concatenate 'string (string (code-char #x03b1)) "line-one" (string #\Newline)
                             (string (code-char #x03b1)) "line-two" (string #\Newline)))
       (io-base (make-array 48 :element-type 'character :initial-element #\a))
       (io-disp (make-array 24 :element-type 'character :displaced-to io-base :displaced-index-offset 4))
       (p-rel (make-pathname :directory '(:relative :back "sub" "inner") :name "file" :type "lisp"))
       (p-def (make-pathname :directory '(:absolute "usr" "local" "src") :name "def" :type "txt"))
       (p-pat (pathname "/a/b/*foo*bar*.lisp"))
       (p-src (pathname "/a/b/xxfooyybarzz.lisp"))
       (p-dst (pathname "/out/*_*_*.fasl")))

  ;; 77. Format monetary ~$ and ~/pkg:fn/ (literal + dynamic control string)
  (row19 "io19/format-monetary-dollar-and-slash-fn-directive" 300
    (let ((d1 (+ 12.25d0 (* s 0.25d0)))
          (d2 (+ 3.5d0 (* s 0.25d0))))
      (let ((s1 (format nil "~3,2,10,'0$ ~2,1,8@$ ~/cl-user::r19-fmt-tag/" d1 d2 s))
            (s2 (format nil dyn-dollar d1 d2 s)))
        (logand #xffffff (+ (sdigest19 s1) (sdigest19 s2))))))

  ;; 78. Format ~R/~:R/~@R + ~(...~) case conversion into broadcast-stream
  (row19 "io19/format-roman-english-and-case-conv-nonowned" 200
    (let* ((os (make-string-output-stream))
           (bc (make-broadcast-stream os)))
      (format bc "~R | ~:R | ~@R | ~:@(~A~) | ~:(~A~)"
              (+ 10 s) (+ 20 s) (+ 1 (mod s 39)) "hello world" "FOO BAR")
      (sdigest19 (get-output-stream-string os))))

  ;; 79. Format multi-segment justification ~<...~> + ~@? / ~? indirection
  (row19 "io19/format-justify-multi-seg-and-indirect-at-quest" 300
    (let ((s1 (format nil dyn-just "alpha" s "beta" (+ s 1)))
          (s2 (format nil "~@? ~?" fmtr-ind "k" s "~D-~A" (list (+ s 2) "v"))))
      (logand #xffffff (+ (length s1) (sdigest19 s2)))))

  ;; 80. Printer on single/double floats (fixed & sci) and bignums in base 2, 8, 36 with *print-radix*
  (row19 "io19/printer-float-sci-and-bignum-base2-base36" 150
    (let ((out (with-output-to-string (st)
                 (dotimes (i 6) (prin1 (svref flt-arr i) st) (write-char #\Space st))
                 (dolist (b '(2 8 36))
                   (let ((*print-base* b) (*print-radix* t))
                     (dotimes (i 3) (prin1 (svref int-arr i) st) (write-char #\Space st)))))))
      (logand #xffffff (+ (length out) (count #\# out)))))

  ;; 81. Printer + reader roundtrip on #2A, #3A, and #S(r19-io-rec ...)
  (row19 "io19/printer-reader-2d-3d-arrays-and-structs-roundtrip" 150
    (let* ((s1 (prin1-to-string m2-io))
           (s2 (prin1-to-string m3-io))
           (s3 (prin1-to-string rec-io))
           (r1 (read-from-string s1))
           (r2 (read-from-string s2))
           (r3 (read-from-string s3)))
      (logand #xffffff (+ (aref r1 3 3) (aref r2 1 1 1) (r19-io-rec-a r3) (truncate (r19-io-rec-b r3))))))

  ;; 82. copy-readtable + read #b/#o/#36r bignums, #* bitvec, nested #|..|#, and backquote
  (row19 "io19/reader-sharp-radix-bitvec-backquote-and-copy-rt" 150
    (copy-readtable custom-rt dst-rt)
    (let ((obj (read-from-string rd-radix-in)))
      (logand #xffffff (+ (fold19 (first obj)) (fold19 (second obj))
                          (fold19 (third obj)) (length (fourth obj)) (length (fifth obj))))))

  ;; 83. read-sequence/write-sequence :start/:end displaced, wifs :index + wide read-line, pathnames
  (row19 "io19/streams-rw-seq-start-end-wifs-index-and-pathnames" 300
    (let ((idx 0) (nread 0) (l1 ""))
      (with-input-from-string (in "0123456789abcdefghij" :start 2 :end 18 :index idx)
        (setf nread (read-sequence io-disp in :start 2 :end 14)))
      (let ((out (with-output-to-string (st)
                   (write-sequence io-disp st :start 2 :end 14))))
        (with-input-from-string (win w-lines)
          (setf l1 (read-line win)))
        (let* ((mg (merge-pathnames p-rel p-def))
               (en (enough-namestring mg p-def))
               (wp (wild-pathname-p p-pat))
               (mp (pathname-match-p p-src p-pat))
               (tr (translate-pathname p-src p-pat p-dst)))
          (logand #xffffff (+ idx nread (sdigest19 out) (sdigest19 l1)
                              (length (pathname-directory mg)) (length en)
                              (if wp 1 0) (if mp 2 0) (length (pathname-name tr)))))))))

;;; ============================================================================
;;; 11. EVAL19 — Eval, Compile, Loop & Control (7 rows)
;;; ============================================================================

(define-modify-macro r19-add-all (&rest xs) +)

(let* ((f-smac-ccase '(progn
                        (symbol-macrolet ((sq (* x x)))
                          (let ((x 7) (k 2) (v "hi"))
                            (+ sq x
                               (ccase k (1 10) (2 20) (3 30))
                               (ctypecase v (fixnum 1) (string (length v))))))))
       (f-restarts '(+ (block out
                         (restart-bind ((use (lambda (v) (return-from out (+ v 1)))))
                           (invoke-restart 'use 41)))
                       (handler-bind ((simple-condition (lambda (c) (invoke-restart (find-restart 'ok c) 9))))
                         (restart-case (signal "s")
                           (ok (v) (+ v 1))))))
       (f-wos-mvprog1 '(+ (with-open-stream (st (make-string-input-stream "abc"))
                            (char-code (read-char st)))
                          (let ((x 5))
                            (check-type x fixnum)
                            (assert (> x 0))
                            (multiple-value-bind (a b)
                                (multiple-value-prog1 (values x (+ x 1)) (incf x))
                              (+ a b x)))))
       (f-setf-places '(let ((v (vector 1 2 nil (list :a 1 :b 2))) (n 15))
                         (rotatef (svref v 0) (svref v 1))
                         (pushnew 7 (svref v 2))
                         (remf (svref v 3) :a)
                         (setf (ldb (byte 4 4) n) 9)
                         (+ (svref v 0) (car (svref v 2)) (getf (svref v 3) :b) n)))
       (f-flet-loop '(+ (flet ((f (x &optional (y 1) &rest r &key (k 2)) (+ x y k (length r))))
                          (let ((acc 0))
                            (dotimes (i 16 acc) (incf acc (f i 3 :k 4)))))
                        (loop with base = 3
                              for i from 1 to 16
                              when (evenp i) collect (+ i base) into evens
                              finally (return (+ (length evens) (car evens))))))
       (c-rec (make-r19-raw-pt :x 1.5d0 :y 2.5d0 :k 3))
       (c-vec (make-array 16 :element-type 'double-float :initial-element 1.25d0))
       (shad-pkg (find-package "R19-SHAD"))
       (num-l64 (loop for i below 64 collect (+ i 1)))
       (mod-vec (vector 1 2 3 4)))

  ;; 84. eval symbol-macrolet, ccase, ctypecase
  (row19 "eval19/eval-symbol-macrolet-ccase-ctypecase" 150
    (logand #xffffff (eval f-smac-ccase)))

  ;; 85. eval restart-bind & handler-bind/restart-case/signal
  (row19 "eval19/eval-restart-bind-and-restart-case-signal" 100
    (logand #xffffff (eval f-restarts)))

  ;; 86. eval with-open-stream, check-type, assert, multiple-value-prog1
  (row19 "eval19/eval-with-open-stream-mvprog1-check-type" 150
    (logand #xffffff (eval f-wos-mvprog1)))

  ;; 87. eval rotatef/pushnew/remf on (svref v i) + (setf (ldb ...))
  (row19 "eval19/eval-setf-subseq-ldb-rotatef-pushnew-remf-vec" 150
    (logand #xffffff (eval f-setf-places)))

  ;; 88. eval flet with &optional/&key/&rest + loop with/into/finally
  (row19 "eval19/eval-flet-labels-opt-key-rest-and-loop-with-into" 120
    (logand #xffffff (eval f-flet-loop)))

  ;; 89. compile nil on medium lambda with struct, typed array, loop, destructuring-bind & closure
  (row19 "eval19/compile-closures-structs-typed-arrays-handler" 15
    (let ((fn (compile nil `(lambda (rec vec lst)
                              (declare (type r19-raw-pt rec)
                                       (type (simple-array double-float (*)) vec))
                              (destructuring-bind (a &key (b ,s)) lst
                                (let ((acc 0.0d0))
                                  (declare (type double-float acc))
                                  (loop for i fixnum from 0 below (length vec)
                                        do (incf acc (* (aref vec i) (r19-raw-pt-x rec))))
                                  (lambda (z) (+ acc a b z))))))))
      (fdigest19 (funcall (funcall fn c-rec c-vec '(5 :b 7)) 1.5d0))))

  ;; 90. compiled loop symbols of shadowed pkg, by #'cddr + into, destructuring-bind &whole/&aux, modify-macro
  (row19 "eval19/compiled-loop-symbols-shadowed-by-into-dbind-modmacro" 250
    (let ((c1 (loop for sym being the symbols of shad-pkg count (symbolp sym)))
          (c2 (loop with bias = s
                    for x in num-l64 by #'cddr
                    counting (evenp x) into ev
                    maximizing (+ x bias) into mx
                    minimizing x into mn
                    finally (return (+ ev mx mn))))
          (c3 (destructuring-bind (&whole w (a &optional (b 2)) &key (c 3) &aux (d (+ a b c)))
                  (list (list s) :c 5)
                (+ (length w) d))))
      (setf (svref mod-vec 0) s)
      (r19-add-all (svref mod-vec 0) 1 2 3)
      (logand #xffffff (+ c1 c2 c3 (svref mod-vec 0))))))

(dolist (b (nreverse *adv-benches*))
  (adv-run (car b) (cdr b)))
