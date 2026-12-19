;;;; Adversarial micro-benchmarks, round 18: COL, SBCL and compiled CLISP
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

(defmacro repeat18 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row18 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat18 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun bstr18 (s)
  (if (every (lambda (c) (typep c 'base-char)) s)
      (make-array (length s) :element-type 'base-char :initial-contents s)
      (make-array (length s) :element-type 'character :initial-contents s)))

(defun wstr18 (s)
  (make-array (length s) :element-type 'character :initial-contents s))

(defun fold18 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest18 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest18 (s)
  (let ((h 0))
    (dotimes (i (length s) h)
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP18 — Compiler, IR Lowering, Loop Versioning, GVN & Regalloc (9 rows)
;;; ============================================================================

(defstruct r18-raw-acc
  (a 1.25d0 :type double-float)
  (b 0.75d0 :type double-float)
  (c 0 :type fixnum))

(declaim (notinline r18-tag-touch))
(defun r18-tag-touch (v i)
  (declare (type simple-vector v) (type fixnum i))
  (aref v (logand i 7)))

(let ((u64a (make-array 512 :element-type '(unsigned-byte 64)))
      (u64b (make-array 512 :element-type '(unsigned-byte 64)))
      (u64out (make-array 512 :element-type '(unsigned-byte 64)))
      (f64a (make-array 512 :element-type 'double-float))
      (f64b (make-array 512 :element-type 'double-float))
      (f32a (make-array 512 :element-type 'single-float))
      (f32b (make-array 512 :element-type 'single-float))
      (c128a (make-array 128 :element-type '(complex double-float)))
      (c64a (make-array 128 :element-type '(complex single-float)))
      (fxa (make-array 512 :element-type 'fixnum))
      (bstr-long (make-string 512 :element-type 'base-char :initial-element #\a))
      (svecs (let ((arr (make-array 7)))
               (dotimes (i 7 arr)
                 (let ((v (make-array 8)))
                   (dotimes (j 8) (setf (svref v j) (+ (* i 17) j 1)))
                   (setf (svref arr i) v))))))
  (dotimes (i 512)
    (setf (aref u64a i) (logand #xffffffffffffffff (+ #x9e3779b97f4a7c15 (* i #x100000001b3))))
    (setf (aref u64b i) (logand #xffffffffffffffff (+ #xbf58476d1ce4e5b9 (* i #x94d049bb133111eb))))
    (setf (aref f64a i) (+ 1.5d0 (* (logand i 63) 0.125d0)))
    (setf (aref f64b i) (+ 2.25d0 (* (logand (+ i 7) 31) 0.0625d0)))
    (setf (aref f32a i) (+ 1.5f0 (* (logand i 63) 0.125f0)))
    (setf (aref f32b i) (+ 2.25f0 (* (logand (+ i 7) 31) 0.0625f0)))
    (setf (aref fxa i) (if (evenp i) (+ 100 (* i 37)) (- (+ 97 (* i 29)))))
    (setf (schar bstr-long i) (code-char (+ 65 (mod (* i 7) 26)))))
  (dotimes (i 128)
    (setf (aref c128a i) (complex (+ 0.35d0 (* (logand i 15) 0.05d0))
                                  (+ 0.25d0 (* (logand (+ i 3) 15) 0.04d0))))
    (setf (aref c64a i) (complex (+ 0.35f0 (* (logand i 15) 0.05f0))
                                 (+ 0.25f0 (* (logand (+ i 3) 15) 0.04f0)))))

  ;; 1. u64 modular negation (logand x (- x)) + runtime boole on u64
  (defun r18-comp-u64-neg-boole (a b op seed)
    (declare (type (simple-array (unsigned-byte 64) (*)) a b)
             (type fixnum op seed))
    (let ((acc (logand #xffffffffffffffff (+ seed #x123456789abcdef1)))
          (n (length a)))
      (declare (type (unsigned-byte 64) acc) (type fixnum n))
      (dotimes (i n)
        (let* ((x (aref a i))
               (y (aref b i))
               (lsb (logand x (- x)))
               (neg (logand #xffffffffffffffff (- y)))
               (bo (logand #xffffffffffffffff (boole op x y))))
          (declare (type (unsigned-byte 64) x y lsb neg bo))
          (setf acc (logand #xffffffffffffffff
                            (logxor acc (+ lsb (ash neg -13) bo))))))
      (logand #xffffff (logxor acc (ash acc -32)))))

  (row18 "comp18/u64-lsb-modular-neg-and-boole-dyn" 180
    (let ((op (svref (load-time-value (vector boole-xor boole-and boole-ior boole-eqv))
                     (logand s 3))))
      (r18-comp-u64-neg-boole u64a u64b op s)))

  ;; 2. Float division by runtime positive fixnum and mixed double/single arithmetic
  (defun r18-comp-float-div-mixed (fa fb sa k)
    (declare (type (simple-array double-float (*)) fa fb)
             (type (simple-array single-float (*)) sa)
             (type (integer 1 513) k))
    (let ((acc 0.0d0)
          (n (length fa)))
      (declare (type double-float acc) (type fixnum n))
      (dotimes (i n)
        (let* ((d1 (aref fa i))
               (d2 (aref fb i))
               (sf (aref sa i))
               (q1 (/ d1 k))
               (q2 (/ d2 sf))
               (m (+ (* q1 1.125d0) (/ q2 (+ (logand i 7) 1)))))
          (declare (type double-float d1 d2 q1 q2 m) (type single-float sf))
          (incf acc m)))
      (fdigest18 acc)))

  (row18 "comp18/float-div-by-runtime-pos-fixnum-and-mixed-f32" 220
    (r18-comp-float-div-mixed f64a f64b f32a (+ 3 (logand s 31))))

  ;; 3. Loop versioning for u64 arrays, schar, variable shifts, and loop-invariant fdiv/fsqrt
  (defun r18-comp-loop-ver-licm (ua ub out str fa divisor sh)
    (declare (type (simple-array (unsigned-byte 64) (*)) ua ub out)
             (type simple-base-string str)
             (type (simple-array double-float (*)) fa)
             (type double-float divisor)
             (type (integer 1 15) sh))
    (let ((sum 0.0d0)
          (csum 0)
          (n (length ua)))
      (declare (type double-float sum) (type fixnum csum n))
      (dotimes (i n)
        (let* ((inv (/ 1.0d0 (sqrt divisor)))
               (x (aref ua i))
               (y (aref ub i))
               (z (logand #xffffffffffffffff (logxor (ash x (- sh)) (ash y (- 16 sh))))))
          (declare (type double-float inv) (type (unsigned-byte 64) x y z))
          (setf (aref out i) z)
          (incf sum (* (aref fa i) inv))
          (incf csum (char-code (schar str i)))))
      (logand #xffffff (+ (fdigest18 sum) csum (logand #xffff (aref out (logand sh 255)))))))

  (row18 "comp18/loop-versioning-u64-schar-varshift-and-inv-fdiv" 180
    (r18-comp-loop-ver-licm u64a u64b u64out bstr-long f64a (+ 2.5d0 (* (logand s 7) 0.5d0)) (+ 1 (logand s 7))))

  ;; 4. GVN over f32 arithmetic/sqrt and word bitops (logcount, integer-length, isqrt)
  (defun r18-comp-gvn-f32-bitops (sa sb ua)
    (declare (type (simple-array single-float (*)) sa sb)
             (type (simple-array (unsigned-byte 64) (*)) ua))
    (let ((fsum 0.0f0)
          (bsum 0)
          (n (length sa)))
      (declare (type single-float fsum) (type fixnum bsum n))
      (dotimes (i n)
        (let* ((a (aref sa i))
               (b (aref sb i))
               (u (aref ua i))
               (t1 (+ (sqrt (+ a b)) (/ (- b a) (+ a b))))
               (t2 (+ (sqrt (+ a b)) (/ (- b a) (+ a b))))
               (c1 (+ (logcount u) (integer-length u)))
               (c2 (+ (logcount u) (integer-length u))))
          (declare (type single-float a b t1 t2) (type fixnum c1 c2))
          (incf fsum (+ t1 (* t2 0.5f0)))
          (incf bsum (+ c1 c2))))
      (logand #xffffff (+ (fdigest18 fsum) bsum))))

  (row18 "comp18/gvn-f32-arith-sqrt-and-word-bitops" 200
    (r18-comp-gvn-f32-bitops f32a f32b u64a))

  ;; 5. Raw struct slot promotion in branchy loop with array write
  (defun r18-comp-raw-struct-branchy (fa fb seed)
    (declare (type (simple-array double-float (*)) fa fb)
             (type fixnum seed))
    (let ((st (make-r18-raw-acc :a (+ 1.0d0 (* seed 0.01d0)) :b 0.5d0 :c seed))
          (n (length fa)))
      (declare (type r18-raw-acc st) (type fixnum n))
      (dotimes (i n)
        (let ((v (aref fa i)))
          (declare (type double-float v))
          (cond
            ((> v 4.0d0)
             (incf (r18-raw-acc-a st) (* v 0.25d0))
             (incf (r18-raw-acc-c st) 3))
            ((> v 2.5d0)
             (incf (r18-raw-acc-b st) (* v 0.5d0))
             (incf (r18-raw-acc-c st) 2))
            (t
             (incf (r18-raw-acc-a st) v)
             (incf (r18-raw-acc-b st) (* v 0.125d0))
             (incf (r18-raw-acc-c st) 1)))
          (setf (aref fb i) (+ (r18-raw-acc-a st) (r18-raw-acc-b st)))))
      (logand #xffffff (+ (fdigest18 (r18-raw-acc-a st))
                          (fdigest18 (r18-raw-acc-b st))
                          (r18-raw-acc-c st)))))

  (row18 "comp18/raw-struct-slot-promo-branchy-loop-and-array-write" 220
    (r18-comp-raw-struct-branchy f64a f64b s))

  ;; 6. Constant integer expt (>8 float, <-4 float, >4 fixnum) + signed fixnum gcd/lcm
  (defun r18-comp-expt-gcd (fa xa)
    (declare (type (simple-array double-float (*)) fa)
             (type (simple-array fixnum (*)) xa))
    (let ((fsum 0.0d0)
          (gsum 0)
          (n (length fa)))
      (declare (type double-float fsum) (type fixnum gsum n))
      (dotimes (i n)
        (let* ((x (aref fa i))
               (p1 (expt (* x 0.25d0) 11))
               (p2 (expt x -6))
               (iv (+ 2 (logand (abs (aref xa i)) 7)))
               (p3 (expt iv 7))
               (a (aref xa i))
               (b (aref xa (logand (+ i 13) 511)))
               (g (gcd a b)))
          (declare (type double-float x p1 p2) (type fixnum iv p3 a b g))
          (incf fsum (+ p1 p2))
          (setf gsum (logand #xffffff (+ gsum p3 g)))))
      (logand #xffffff (+ (fdigest18 fsum) gsum))))

  (row18 "comp18/expt-const-int-gt8-float-and-gt4-fixnum-and-signed-gcd" 150
    (r18-comp-expt-gcd f64a fxa))

  ;; 7. Complex sinh/cosh, mixed c128+c64 arithmetic, and (/ 1 z) reciprocal
  (defun r18-comp-complex-hyper-mixed (ca cb)
    (declare (type (simple-array (complex double-float) (*)) ca)
             (type (simple-array (complex single-float) (*)) cb))
    (let ((acc #C(0.0d0 0.0d0))
          (n (length ca)))
      (declare (type (complex double-float) acc) (type fixnum n))
      (dotimes (i n)
        (let* ((z1 (aref ca i))
               (z2 (aref cb i))
               (s1 (sinh z1))
               (c1 (cosh z1))
               (m (+ z1 z2))
               (r (/ 1.0d0 m)))
          (declare (type (complex double-float) z1 s1 c1 m r)
                   (type (complex single-float) z2))
          (setf acc (+ acc s1 c1 r))))
      (logand #xffffff (+ (fdigest18 (realpart acc)) (* 3 (fdigest18 (imagpart acc)))))))

  (row18 "comp18/complex-sinh-cosh-mixed-c128-c64-and-recip" 140
    (r18-comp-complex-hyper-mixed c128a c64a))

  ;; 8. u64 vs signed fixnum comparisons and double-float vs unbounded fixnum comparisons
  (defun r18-comp-mixed-cmp (ua fa xa)
    (declare (type (simple-array (unsigned-byte 64) (*)) ua)
             (type (simple-array double-float (*)) fa)
             (type (simple-array fixnum (*)) xa))
    (let ((cnt 0)
          (n (length ua)))
      (declare (type fixnum cnt n))
      (dotimes (i n)
        (let ((u (aref ua i))
              (d (aref fa i))
              (x (aref xa i)))
          (declare (type (unsigned-byte 64) u) (type double-float d) (type fixnum x))
          (when (> u x) (incf cnt 1))
          (when (= u (logand u #xff)) (incf cnt 2))
          (when (< d x) (incf cnt 4))
          (when (>= (* d 100.0d0) x) (incf cnt 8))))
      cnt))

  (row18 "comp18/u64-vs-signed-cmp-and-unbounded-fx-float-cmp" 300
    (r18-comp-mixed-cmp u64a f64a fxa))

  ;; 9. Local unboxed fns (0-arg / &optional / tail-call) + 7 live tagged values across call
  (defun r18-comp-local-and-7live (v0 v1 v2 v3 v4 v5 v6 seed)
    (declare (type simple-vector v0 v1 v2 v3 v4 v5 v6) (type fixnum seed))
    (let ((acc 0.0d0)
          (isum 0))
      (declare (type double-float acc) (type fixnum isum))
      (labels ((step-f (x &optional (scale 0.5d0))
                 (declare (type double-float x scale))
                 (+ (* x scale) 0.125d0))
               (tail-sum (i a)
                 (declare (type fixnum i) (type double-float a))
                 (if (<= i 0)
                     a
                     (tail-sum (1- i) (step-f (+ a 0.25d0))))))
        (dotimes (i 64)
          (let* ((a0 (r18-tag-touch v0 (+ i seed)))
                 (a1 (r18-tag-touch v1 (+ i 1)))
                 (a2 (r18-tag-touch v2 (+ i 2)))
                 (a3 (r18-tag-touch v3 (+ i 3)))
                 (a4 (r18-tag-touch v4 (+ i 4)))
                 (a5 (r18-tag-touch v5 (+ i 5)))
                 (a6 (r18-tag-touch v6 (+ i 6))))
            (declare (type fixnum a0 a1 a2 a3 a4 a5 a6))
            (incf isum (+ a0 a1 a2 a3 a4 a5 a6))
            (incf acc (tail-sum 8 (float (logand i 7) 1d0))))))
      (logand #xffffff (+ isum (fdigest18 acc)))))

  (row18 "comp18/local-unbox-opt-0arg-tail-and-tagged-regalloc-6live" 120
    (r18-comp-local-and-7live (svref svecs 0) (svref svecs 1) (svref svecs 2)
                              (svref svecs 3) (svref svecs 4) (svref svecs 5)
                              (svref svecs 6) s)))

;;; ============================================================================
;;; 2. GC18 — GC Barriers, Base-String Widening, Unwind, Evacuation & Apply (8 rows)
;;; ============================================================================

(defstruct r18-wide72
  (r0 0.0d0 :type double-float) (r1 1.0d0 :type double-float)
  (r2 2.0d0 :type double-float) (r3 3.0d0 :type double-float)
  (r4 4.0d0 :type double-float) (r5 5.0d0 :type double-float)
  (r6 6.0d0 :type double-float) (r7 7.0d0 :type double-float)
  (r8 8.0d0 :type double-float) (r9 9.0d0 :type double-float)
  (r10 10.0d0 :type double-float) (r11 11.0d0 :type double-float)
  (r12 12.0d0 :type double-float) (r13 13.0d0 :type double-float)
  (r14 14.0d0 :type double-float) (r15 15.0d0 :type double-float)
  (r16 16.0d0 :type double-float) (r17 17.0d0 :type double-float)
  (r18 18.0d0 :type double-float) (r19 19.0d0 :type double-float)
  (r20 20.0d0 :type double-float) (r21 21.0d0 :type double-float)
  (r22 22.0d0 :type double-float) (r23 23.0d0 :type double-float)
  (r24 24.0d0 :type double-float) (r25 25.0d0 :type double-float)
  (r26 26.0d0 :type double-float) (r27 27.0d0 :type double-float)
  (r28 28.0d0 :type double-float) (r29 29.0d0 :type double-float)
  (r30 30.0d0 :type double-float) (r31 31.0d0 :type double-float)
  (r32 32.0d0 :type double-float) (r33 33.0d0 :type double-float)
  (r34 34.0d0 :type double-float) (r35 35.0d0 :type double-float)
  (r36 36.0d0 :type double-float) (r37 37.0d0 :type double-float)
  (r38 38.0d0 :type double-float) (r39 39.0d0 :type double-float)
  (r40 40.0d0 :type double-float) (r41 41.0d0 :type double-float)
  (r42 42.0d0 :type double-float) (r43 43.0d0 :type double-float)
  (r44 44.0d0 :type double-float) (r45 45.0d0 :type double-float)
  (r46 46.0d0 :type double-float) (r47 47.0d0 :type double-float)
  (r48 48.0d0 :type double-float) (r49 49.0d0 :type double-float)
  (r50 50.0d0 :type double-float) (r51 51.0d0 :type double-float)
  (r52 52.0d0 :type double-float) (r53 53.0d0 :type double-float)
  (r54 54.0d0 :type double-float) (r55 55.0d0 :type double-float)
  (r56 56.0d0 :type double-float) (r57 57.0d0 :type double-float)
  (r58 58.0d0 :type double-float) (r59 59.0d0 :type double-float)
  (r60 60.0d0 :type double-float) (r61 61.0d0 :type double-float)
  (r62 62.0d0 :type double-float) (r63 63.0d0 :type double-float)
  (r64 64.0d0 :type double-float) (r65 65.0d0 :type double-float)
  (r66 66.0d0 :type double-float) (r67 67.0d0 :type double-float)
  (r68 68.0d0 :type double-float) (r69 69.0d0 :type double-float)
  (tag nil) (next nil))

(defvar *r18-dyn-a* 0)
(defvar *r18-dyn-b* 0)
(defvar *r18-dyn-c* 0)

(defun r18-uwp-deep-throw (depth acc)
  (declare (type fixnum depth acc))
  (if (<= depth 0)
      (throw 'r18-deep-tag (+ acc *r18-dyn-a* *r18-dyn-b* *r18-dyn-c*))
      (let ((*r18-dyn-a* (+ *r18-dyn-a* 1))
            (*r18-dyn-b* (+ *r18-dyn-b* 2))
            (*r18-dyn-c* (+ *r18-dyn-c* 3)))
        (unwind-protect
             (r18-uwp-deep-throw (1- depth) (+ acc (if (zerop (logand depth 7))
                                                       (length (make-list 8 :initial-element depth))
                                                       0)))
          (incf *r18-dyn-a*)))))

(defun r18-var-sum (&rest xs)
  (let ((s 0))
    (dolist (x xs s)
      (incf s x))))

(let ((big-f64 (make-array 262144 :element-type 'double-float :initial-element 1.0d0))
      (big-u8 (make-array 524288 :element-type '(unsigned-byte 8) :initial-element 1))
      (alpha-ch (code-char #x03b1))
      (vals60 (let ((l nil)) (dotimes (i 60 (nreverse l)) (push (+ i 1) l))))
      (vals48 (let ((l nil)) (dotimes (i 48 (nreverse l)) (push (+ i 1) l)))))

  ;; 10. Widening promoted and nursery base-strings via (setf char) with non-base char
  (row18 "gc18/widen-promoted-and-nursery-base-strings" 20
    (let ((pool (make-array 32))
          (sum 0))
      ;; Create base-strings, promote them with some churn, then widen them
      (dotimes (i 32)
        (setf (svref pool i) (copy-seq "abcdefghijklmnopqrstuvwxyz012345")))
      ;; Nursery churn to encourage promotion
      (dotimes (j 400)
        (let ((tmp (make-array 64 :initial-element j)))
          (incf sum (svref tmp 0))))
      (dotimes (i 32)
        (let ((st (svref pool i)))
          (setf (char st (logand (+ i s) 31)) alpha-ch)
          (incf sum (char-code (char st (logand (+ i s) 31))))))
      ;; Also nursery-fresh widening
      (dotimes (i 32)
        (let ((st (make-string 24 :initial-element #\x)))
          (setf (char st 0) alpha-ch)
          (incf sum (char-code (char st 0)))))
      (logand #xffffff sum)))

  ;; 11. Raw f64/u8 old-gen large array mutation interleaved with minor GC churn
  (row18 "gc18/raw-f64-u8-old-array-mutation-mprotect-traps" 25
    (let ((acc 0.0d0)
          (uacc 0))
      (declare (type double-float acc) (type fixnum uacc))
      ;; Allocate enough ephemeral objects to trigger minor GCs while mutating old raw arrays
      (dotimes (round 6)
        (dotimes (k 1200)
          (let ((c (cons k (cons (+ k 1) nil))))
            (incf uacc (car c))))
        (let ((step 512))
          (do ((i (logand (+ s round) 63) (+ i step)))
              ((>= i 262144))
            (declare (type fixnum i))
            (let ((v (+ (aref big-f64 i) 0.25d0)))
              (setf (aref big-f64 i) v)
              (incf acc v)))
          (do ((i (logand (+ s round) 63) (+ i 1024)))
              ((>= i 524288))
            (declare (type fixnum i))
            (let ((b (logand #xff (+ (aref big-u8 i) 1))))
              (setf (aref big-u8 i) b)
              (incf uacc b)))))
      (logand #xffffff (+ (fdigest18 acc) uacc))))

  ;; 12. Throwing 60 multiple values across unwind-protect (variable-size UWP frame)
  (row18 "gc18/throw-60-values-across-uwp-mv-frame" 3000
    (let ((cleanup 0))
      (let ((res (multiple-value-list
                  (catch 'r18-mv60
                    (unwind-protect
                         (throw 'r18-mv60 (values-list vals60))
                      (incf cleanup 7))))))
        (logand #xffffff (+ cleanup (length res) (first res) (car (last res)))))))

  ;; 13. Small simple-vector and ratio DAG allocation + GC evacuation
  (row18 "gc18/small-vector-and-ratio-dag-gc-evac" 25
    (let ((roots (make-array 256))
          (sum 0))
      (dotimes (i 256)
        (let* ((r (/ (+ (* i 3) s 5) (+ (* i 2) 7)))
               (v (vector i r (if (> i 0) (svref roots (1- i)) nil))))
          (setf (svref roots i) v)))
      ;; Churn to force evacuation of the small-vector + ratio DAG
      (dotimes (j 1500)
        (let ((v (vector j (/ (+ j 1) (+ j 3)) (+ j 5))))
          (incf sum (svref v 0))))
      (dotimes (i 256)
        (let ((r (svref (svref roots i) 1)))
          (incf sum (numerator r))))
      (logand #xffffff sum)))

  ;; 14. Wide 72-slot raw-double struct graph GC scanning
  (row18 "gc18/wide-72slot-raw-struct-and-clos-graph-gc" 20
    (let ((head nil)
          (sum 0))
      (dotimes (i 200)
        (let ((node (make-r18-wide72 :r0 (float i 1d0) :r69 (float (+ i s) 1d0)
                                     :tag (cons i s) :next head)))
          (setf head node)))
      ;; Churn to trigger GC over the 200 wide structs
      (dotimes (j 1200)
        (let ((tmp (make-array 32 :initial-element j)))
          (incf sum (svref tmp 0))))
      (do ((cur head (r18-wide72-next cur)))
          ((null cur))
        (incf sum (car (r18-wide72-tag cur))))
      (logand #xffffff sum)))

  ;; 15. Deeply nested unwind-protect + special bindings + minor GC + throw
  (row18 "gc18/deep-nested-uwp-and-special-bind-throw" 1200
    (let ((*r18-dyn-a* s) (*r18-dyn-b* 1) (*r18-dyn-c* 2))
      (logand #xffffff (catch 'r18-deep-tag (r18-uwp-deep-throw 48 0)))))

  ;; 16. High-survival heap growth + ephemeral churn
  (row18 "gc18/high-survival-heap-growth-double-evac" 10
    (let ((live (make-array 512))
          (sum 0))
      (dotimes (i 512)
        (let ((v (make-array 128 :initial-element (+ i s))))
          (setf (svref live i) v)
          ;; Ephemeral churn per live allocation
          (let ((e (make-array 64 :initial-element i)))
            (incf sum (svref e 0)))))
      (dotimes (i 512)
        (incf sum (svref (svref live i) (logand i 127))))
      (logand #xffffff sum)))

  ;; 17. Varying-arity APPLY (> 6 args) and multiple-value-list (48 values)
  (row18 "gc18/apply-varying-arity-and-mv-list-64" 2500
    (let* ((a1 (apply #'r18-var-sum 1 2 3 4 5 6 7 (nthcdr (logand s 7) '(8 9 10 11 12 13 14 15))))
           (a2 (apply #'r18-var-sum 1 2 3 4 5 6 7 8 9 10 '(11 12 13 14 15 16)))
           (ml (multiple-value-list (values-list vals48))))
      (logand #xffffff (+ a1 a2 (length ml) (first ml) (car (last ml)))))))

;;; ============================================================================
;;; 3. ARR18 — Arrays, Adjust-Array, Displaced, Bit-Ops & Multi-D (8 rows)
;;; ============================================================================

(let ((m2-nonadj (make-array '(8 8) :element-type '(unsigned-byte 16) :initial-element 3))
      (m3-nonadj (make-array '(4 4 4) :element-type 'double-float :initial-element 1.5d0))
      (m5-adj (make-array '(2 2 2 2 2) :element-type '(signed-byte 32) :adjustable t :initial-element 7))
      (u8-base (make-array 256 :element-type '(unsigned-byte 8) :initial-element 5))
      (s32-base (make-array 256 :element-type '(signed-byte 32) :initial-element 11))
      (f64-base (make-array 256 :element-type 'double-float :initial-element 2.5d0))
      (m2-s16 (make-array '(16 16) :element-type '(signed-byte 16) :initial-element 1))
      (m2-u32 (make-array '(16 16) :element-type '(unsigned-byte 32) :initial-element 2))
      (a7d (make-array '(2 2 2 2 2 2 2) :element-type '(unsigned-byte 16) :initial-element 0))
      (b2a (make-array '(9 11) :element-type 'bit :initial-element 0))
      (b2b (make-array '(9 11) :element-type 'bit :initial-element 0))
      (b2r (make-array '(9 11) :element-type 'bit :initial-element 0))
      (b3a (make-array '(3 5 7) :element-type 'bit :initial-element 0))
      (b3b (make-array '(3 5 7) :element-type 'bit :initial-element 0))
      (b0a (make-array nil :element-type 'bit :initial-element 1))
      (b0b (make-array nil :element-type 'bit :initial-element 0))
      (b-ov-base (make-array 200 :element-type 'bit :initial-element 0))
      (init-v (let ((v (make-array 32))) (dotimes (i 32 v) (setf (svref v i) (+ i 1)))))
      (ets (vector '(complex double-float) '(complex single-float)
                   '(unsigned-byte 2) '(unsigned-byte 7) '(unsigned-byte 15)))
      (uaet-specs (vector '(member 0 1 2 3) '(or (unsigned-byte 4) (unsigned-byte 7))
                          '(integer -100 100) '(and fixnum (integer 0 255))
                          'standard-char 'bit)))
  (dotimes (i 99)
    (setf (row-major-aref b2a i) (logand i 1)
          (row-major-aref b2b i) (logand (ash i -1) 1)))
  (dotimes (i 105)
    (setf (row-major-aref b3a i) (logand (+ i 1) 1)
          (row-major-aref b3b i) (logand (ash i -2) 1)))
  (dotimes (i 200)
    (setf (sbit b-ov-base i) (logand (logxor i (ash i -2)) 1)))
  (dotimes (i 128)
    (setf (row-major-aref a7d i) (+ i 17)))

  ;; 18. adjust-array on non-adjustable 2D/3D and adjustable 5D
  (row18 "arr18/adjust-array-nonadj-2d-3d-and-5d-adj" 1200
    (let* ((a2 (adjust-array m2-nonadj '(10 6) :initial-element (+ s 1)))
           (a3 (adjust-array m3-nonadj '(5 3 4) :initial-element 2.25d0))
           (a5 (adjust-array m5-adj '(2 2 2 2 3) :initial-element s)))
      (setf (aref a5 1 1 1 1 2) (+ s 9))
      (let ((a5b (adjust-array a5 '(2 2 2 2 2))))
        (logand #xffffff (+ (aref a2 9 5) (aref a2 0 0)
                            (fdigest18 (aref a3 4 2 3))
                            (aref a5b 1 1 1 1 1))))))

  ;; 19. make-array with runtime element-type: c128, c64, u2 (non-zero), u7, u15, and 2D runtime ET
  (row18 "arr18/make-array-runtime-c128-u2-narrow-and-2d-rt-et" 1500
    (let* ((et (svref ets (mod s 5)))
           (init (case (mod s 5)
                   (0 #C(1.5d0 0.5d0))
                   (1 #C(1.5f0 0.5f0))
                   (2 3)
                   (3 77)
                   (4 12345)))
           (v1 (make-array 48 :element-type et :initial-element init))
           (v2 (make-array '(4 6) :element-type et :initial-element init)))
      (logand #xffffff (+ (length v1) (array-total-size v2)
                          (let ((e (aref v1 17)))
                            (if (complexp e) (fdigest18 (realpart e)) e))))))

  ;; 20. vector-push / vector-pop on 2-level displaced non-u8 vectors + c128 vector-push + 3-arg VPE
  (row18 "arr18/vector-push-pop-2level-disp-non-u8-and-c128" 1500
    (let* ((d1 (make-array 128 :element-type '(signed-byte 32) :displaced-to s32-base :displaced-index-offset 16))
           (d2 (make-array 64 :element-type '(signed-byte 32) :displaced-to d1 :displaced-index-offset 8 :fill-pointer 0))
           (cvec (make-array 16 :element-type '(complex double-float) :adjustable t :fill-pointer 0))
           (fvec (make-array 8 :element-type 'double-float :adjustable t :fill-pointer 0))
           (sum 0))
      (dotimes (i 24)
        (vector-push (+ i s) d2))
      (dotimes (i 12)
        (incf sum (vector-pop d2)))
      (dotimes (i 20)
        (vector-push-extend (complex (float (+ i s) 1d0) 0.5d0) cvec 8)
        (vector-push-extend (float (+ i s) 1d0) fvec 8))
      (logand #xffffff (+ sum (fill-pointer d2)
                          (fdigest18 (realpart (vector-pop cvec)))
                          (fdigest18 (vector-pop fvec))))))

  ;; 21. 2D/3D/0D bit-ops, overlapping displaced bit-xor, and bit-not
  (row18 "arr18/bit-ops-2d-3d-displaced-overlapping-and-bit-not-nd" 1800
    (let* ((d1 (make-array 128 :element-type 'bit :displaced-to b-ov-base :displaced-index-offset 10))
           (d2 (make-array 128 :element-type 'bit :displaced-to b-ov-base :displaced-index-offset 23))
           (r2 (bit-xor b2a b2b b2r))
           (r3 (bit-and b3a b3b))
           (rn (bit-not b2a b2r))
           (r0 (bit-ior b0a b0b)))
      (bit-xor d1 d2 d1)
      (logand #xffffff (+ (row-major-aref r2 (mod s 99))
                          (* 3 (row-major-aref r3 (mod s 105)))
                          (* 5 (row-major-aref rn (mod s 99)))
                          (* 7 (aref r0))
                          (* 11 (aref d1 (mod s 128)))))))

  ;; 22. setf row-major-aref on displaced-to-2D non-float arrays + 7D aref/aset/row-major-index/in-bounds-p
  (row18 "arr18/setf-rma-disp-to-2d-non-float-and-7d-aref-aset" 1800
    (let ((d-s16 (make-array 128 :element-type '(signed-byte 16) :displaced-to m2-s16 :displaced-index-offset 17))
          (d-u32 (make-array 128 :element-type '(unsigned-byte 32) :displaced-to m2-u32 :displaced-index-offset 29))
          (sum 0))
      (dotimes (i 64)
        (setf (row-major-aref d-s16 i) (+ i s))
        (setf (row-major-aref d-u32 i) (+ (* i 3) s))
        (incf sum (+ (row-major-aref d-s16 i) (row-major-aref d-u32 i))))
      (dotimes (i 32)
        (let ((b0 (logand i 1)) (b1 (logand (ash i -1) 1)) (b2 (logand (ash i -2) 1))
              (b3 (logand (ash i -3) 1)) (b4 (logand (ash i -4) 1)) (b5 (logand s 1))
              (b6 (logand (ash s -1) 1)))
          (when (array-in-bounds-p a7d b0 b1 b2 b3 b4 b5 b6)
            (let ((idx (array-row-major-index a7d b0 b1 b2 b3 b4 b5 b6)))
              (setf (aref a7d b0 b1 b2 b3 b4 b5 b6) (logand #xffff (+ idx s)))
              (incf sum (aref a7d b0 b1 b2 b3 b4 b5 b6))))))
      (logand #xffffff sum)))

  ;; 23. make-array with :initial-contents vector and adjustable typed vectors
  (row18 "arr18/make-array-initial-contents-vec-and-adj-typed" 2000
    (let ((a1 (make-array 32 :element-type '(unsigned-byte 16) :initial-contents init-v))
          (a2 (make-array 32 :element-type '(signed-byte 32) :adjustable t :initial-contents init-v))
          (a3 (make-array 32 :element-type 'double-float :adjustable t :initial-element 1.25d0)))
      (logand #xffffff (+ (aref a1 (logand s 31))
                          (aref a2 (logand (+ s 7) 31))
                          (fdigest18 (aref a3 (logand s 31)))))))

  ;; 24. adjust-array non-adjustable with fill-pointer + re-displace with explicit :element-type
  (row18 "arr18/adjust-array-nonadj-fp-and-redisp-with-et" 1800
    (let* ((v-fp (make-array 16 :element-type '(unsigned-byte 8) :fill-pointer 10 :initial-element 7))
           (v-fp2 (adjust-array v-fp 24 :initial-element (logand s #xff) :fill-pointer 14))
           (d (make-array 32 :element-type 'double-float :adjustable t :displaced-to f64-base :displaced-index-offset 4))
           (d2 (adjust-array d 40 :element-type 'double-float :displaced-to f64-base :displaced-index-offset (+ 8 (logand s 15)))))
      (logand #xffffff (+ (fill-pointer v-fp2) (aref v-fp2 12) (fdigest18 (aref d2 0)) (length d2)))))

  ;; 25. upgraded-array-element-type on compound/member specs + 7D array-dimensions/dimension/displacement
  (row18 "arr18/uaet-compound-member-and-meta-dyn-axis-7d" 2000
    (let ((sum 0)
          (d (make-array 32 :element-type '(unsigned-byte 8) :displaced-to u8-base :displaced-index-offset (logand s 31))))
      (dotimes (i 6)
        (let* ((spec (svref uaet-specs i))
               (u (upgraded-array-element-type spec)))
          (incf sum (if u 1 0))))
      (let ((dims (array-dimensions a7d))
            (ax (mod s 7)))
        (multiple-value-bind (target off) (array-displacement d)
          (logand #xffffff (+ sum (length dims) (array-dimension a7d ax) (if target off 0))))))))

;;; ============================================================================
;;; 4. STR18 — Strings, Unicode, Trim, Parse-Integer & Characters (8 rows)
;;; ============================================================================

(let* ((alpha (code-char #x03b1))
       (cyr-a (code-char #x0410))
       (cyr-a-lo (code-char #x0430))
       (hi-c1 (code-char #x1f08)) ; Greek capital alpha with psili
       (hi-c2 (code-char #x1f00)) ; Greek small alpha with psili
       (hi-c3 (code-char #x212b)) ; Angstrom sign
       (hi-c4 (code-char #x1000)) ; Myanmar letter Ka
       (hi-c5 (code-char #x0627)) ; Arabic letter Alef
       (hi-c6 (code-char #x3042)) ; Hiragana A
       (hi-bag (coerce (list #\Space #\Tab alpha cyr-a hi-c1 hi-c2 hi-c6) 'string))
       (b1 (bstr18 "prefix__hello_world__suffix"))
       (b2 (bstr18 "prefix__HELLO_WORLD__suffix"))
       (b3 (bstr18 "prefix__hello_worle__suffix"))
       (adj-w (let ((s (make-array 24 :element-type 'character :adjustable t :fill-pointer 0)))
                (vector-push-extend alpha s)
                (vector-push-extend hi-c1 s)
                (vector-push-extend #\Space s)
                (dotimes (i 12) (vector-push-extend (code-char (+ 97 i)) s))
                (vector-push-extend hi-c6 s)
                (vector-push-extend cyr-a s)
                s))
       (disp-w (make-array 16 :element-type 'character :displaced-to adj-w :displaced-index-offset 1))
       (w-hex (wstr18 "   0deadbeef1234xyz"))
       (w-dec24 (wstr18 "  123456789012345678901234"))
       (b-oct (bstr18 "  765432107654321"))
       (b-r36 (bstr18 "  Z9X8Y7W6"))
       (w-hi (coerce (list hi-c1 hi-c2 cyr-a cyr-a-lo #\A #\z hi-c1 hi-c2 cyr-a #\M hi-c1 hi-c2) 'string))
       (disp1-w (make-array 1 :element-type 'character
                            :displaced-to (make-array 4 :element-type 'character
                                                      :displaced-to w-hi
                                                      :displaced-index-offset 2)
                            :displaced-index-offset 1))
       (hi-chars (vector hi-c1 hi-c2 hi-c3 hi-c4 hi-c5 hi-c6 (code-char #x0700) (code-char #x1e00)))
       (char-names (vector "Space" "Newline" "Tab" "Return" "Backspace" "Page"))
       (str-ets (vector 'base-char 'character)))

  ;; 26. string= / string-equal / string< on short literal with :start1/:end1
  (row18 "str18/string-eq-order-short-literal-with-start-end" 12000
    (let ((off (+ 8 (logand s 1))))
      (logand #xffffff
              (+ (if (string= b1 "hello" :start1 off :end1 (+ off 5)) 1 0)
                 (if (string-equal b2 "hello" :start1 off :end1 (+ off 5)) 2 0)
                 (if (string< b1 "hello_worlf" :start1 8 :end1 19) 4 0)
                 (if (string< b3 "hello_world" :start1 8 :end1 19) 8 0)
                 (if (string-lessp b2 "HELLO_WORLF" :start1 8 :end1 19) 16 0)))))

  ;; 27. string-trim on adjustable & displaced strings with >4-char Unicode bag
  (row18 "str18/string-trim-adj-disp-unicode-bag-and-long-uni-bag" 2500
    (let ((t1 (string-trim hi-bag adj-w))
          (t2 (string-left-trim hi-bag disp-w))
          (t3 (string-right-trim hi-bag adj-w)))
      (logand #xffffff (+ (sdigest18 t1) (* 3 (sdigest18 t2)) (* 5 (sdigest18 t3))))))

  ;; 28. parse-integer with :junk-allowed t :radix 16, wide 24-digit bignum, radix 8 & 36
  (row18 "str18/parse-integer-junk-hex-wide-rad8-36-and-bignum" 3000
    (multiple-value-bind (v1 p1) (parse-integer w-hex :radix 16 :junk-allowed t)
      (multiple-value-bind (v2 p2) (parse-integer w-dec24 :radix 10)
        (let ((v3 (parse-integer b-oct :radix 8))
              (v4 (parse-integer b-r36 :radix 36)))
          (logand #xffffff (+ (fold18 v1) p1 (fold18 v2) p2 (fold18 v3) (fold18 v4)))))))

  ;; 29. High-plane Unicode (>= #x600) character predicates and case conversion
  (row18 "str18/unicode-high-plane-predicates-and-case-direct" 6000
    (let ((sum 0))
      (dotimes (i 8)
        (let ((c (svref hi-chars i)))
          (incf sum (+ (if (alpha-char-p c) 1 0)
                       (if (upper-case-p c) 2 0)
                       (if (lower-case-p c) 4 0)
                       (if (both-case-p c) 8 0)
                       (if (alphanumericp c) 16 0)
                       (if (graphic-char-p c) 32 0)
                       (logand #xff (char-code (char-upcase c)))
                       (logand #xff (char-code (char-downcase c)))))))
      (logand #xffffff sum)))

  ;; 30. string-case on char/symbol designators with :start/:end and wide high-plane nstring
  (row18 "str18/string-case-char-sym-desig-and-wide-high-uni-nstring" 2000
    (let ((copy (copy-seq w-hi))
          (s1 (string-upcase 'hello-world :start 2 :end 8))
          (s2 (string-downcase #\Z))
          (s3 (string-capitalize 'foo-bar-baz :start 4)))
      (nstring-upcase copy)
      (nstring-downcase copy :start 2 :end 10)
      (logand #xffffff (+ (sdigest18 copy) (sdigest18 s1) (sdigest18 s2) (sdigest18 s3)))))

  ;; 31. digit-char-p with runtime radix / HOF + char-name / name-char roundtrip
  (row18 "str18/digit-char-p-runtime-radix-and-char-name-roundtrip" 4000
    (let* ((rad (+ 10 (logand s 15)))
           (fn #'digit-char-p)
           (d1 (or (funcall fn #\a rad) 0))
           (d2 (or (digit-char-p #\9 rad) 0))
           (d3 (or (digit-char-p #\f 16) 0))
           (nm (svref char-names (mod s 6)))
           (ch (name-char nm))
           (nm2 (char-name ch)))
      (logand #xffffff (+ d1 (* 3 d2) (* 5 d3) (char-code ch) (length nm2)))))

  ;; 32. character coercion on 2-level displaced 1-char wide string + HOF char-code/char-int/char=
  (row18 "str18/character-coercion-disp-wide-and-char-code-hof" 12000
    (let ((f-code #'char-code)
          (f-int #'char-int)
          (f-eq #'char=)
          (f-ci #'char-equal)
          (c1 (character disp1-w))
          (c2 (character 'a))
          (c3 (character #\A)))
      (logand #xffffff (+ (funcall f-code c1) (funcall f-int c2)
                          (if (funcall f-eq c2 c3) 1 0)
                          (if (funcall f-ci c2 c3) 2 0)))))

  ;; 33. make-string with runtime element-type (512 chars) + short 4-7 char nstring-upcase subrange
  (row18 "str18/make-string-runtime-et-and-nstring-subrange-short" 2500
    (let* ((et (svref str-ets (logand s 1)))
           (ms (make-string 256 :element-type et :initial-element #\b))
           (sub (copy-seq "0123456789abcdef")))
      (nstring-upcase sub :start 10 :end (+ 14 (logand s 1)))
      (nstring-downcase sub :start 10 :end 15)
      (logand #xffffff (+ (length ms) (char-code (char ms 100)) (sdigest18 sub))))))

;;; ============================================================================
;;; 5. NUM18 — Bignums, Ratios, Complex Transcendentals & Float Edge Cases (9 rows)
;;; ============================================================================

(let ((big-256 (+ (ash 1 255) #x123456789abcdef0123456789abcdef))
      (big-320 (+ (ash 1 319) #xfedcba9876543210fedcba9876543210))
      (big-512 (+ (ash 1 511) #x9e3779b97f4a7c159e3779b97f4a7c15))
      (big-10000 (+ (ash 1 9000) (ash #xdeadbeef12345678 6000) (ash #x9e3779b97f4a7c15 3000) #x123456789))
      (big-even (ash (+ (ash 1 200) #x13579bdf) 16))
      (big-neg1 (- (+ (ash 1 300) #xabcdef0123456789abcdef012345)))
      (big-neg2 (- (+ (ash 1 280) #x112233445566778899aabbccdd)))
      (r-big1 (/ (+ (ash 1 180) 1234567) (+ (ash 1 175) 7654321)))
      (r-big2 (/ (+ (ash 1 178) 9876543) (+ (ash 1 173) 3456789)))
      (big-log (+ (ash 1 1200) (ash #x9e3779b9 600) 777))
      (r-small (/ (+ (ash 1 180) 99) (+ (ash 1 500) 77)))
      (big-rand-lim (+ (ash 1 500) #x123456789abcdef))
      (rs (make-random-state t))
      (bspec (byte 180 70)))

  ;; 34. Bignum isqrt: multi-limb (512-bit) and >126 limbs (~9000-bit)
  (row18 "num18/bignum-isqrt-multi-limb-and-gt126-limbs" 400
    (let ((s1 (isqrt (+ big-512 (ash s 200))))
          (s2 (isqrt (+ big-10000 (ash s 4500)))))
      (logand #xffffff (+ (fold18 s1) (* 3 (fold18 s2))))))

  ;; 35. Bignum expt: 4-limb^17, even bignum^12, negative exponent, bignum-ratio^4
  (row18 "num18/bignum-expt-large-even-and-negative-pow" 500
    (let ((e1 (expt (+ big-256 s) 9))
          (e2 (expt big-even 8))
          (e3 (expt (+ big-256 3) -3))
          (e4 (expt r-big1 4)))
      (logand #xffffff (+ (fold18 e1) (fold18 e2) (fold18 (denominator e3)) (fold18 (numerator e4))))))

  ;; 36. Unequal-length multi-limb bignum gcd (8 vs 5 limbs) & lcm
  (row18 "num18/bignum-gcd-lcm-multi-limb-4to8" 400
    (let* ((a (+ big-512 (* s 17)))
           (b (+ big-320 (* s 31)))
           (g (gcd a b))
           (l (lcm (+ big-256 s) (+ big-320 (* s 3)))))
      (logand #xffffff (+ (fold18 g) (* 3 (fold18 l))))))

  ;; 37. 3-limb bignum ratio arithmetic, comparison, and floor/round
  (row18 "num18/bignum-ratio-arith-and-floor-round" 60
    (let* ((a (+ r-big1 (/ s (+ (ash 1 170) 11))))
           (b r-big2)
           (sm (+ a b))
           (df (- a b))
           (pr (* a b))
           (qt (/ a b))
           (lt (if (< a b) 1 0)))
      (multiple-value-bind (q1 r1) (floor sm)
        (multiple-value-bind (q2 r2) (round qt)
          (logand #xffffff (+ (fold18 (numerator sm)) (fold18 (numerator df))
                              (fold18 (numerator pr)) lt q1 q2
                              (fold18 (numerator r1)) (fold18 (numerator r2))))))))

  ;; 38. Complex inverse trig/hyperbolic (tan, tanh, acosh, asinh, atanh, acos)
  (row18 "num18/complex-inv-trig-tan-tanh-acosh-asinh-near-pole" 600
    (let* ((d (* (logand s 15) 0.01d0))
           (z1 (complex (+ 0.4d0 d) (+ 0.3d0 d)))
           (z2 (complex (+ 1.2d0 d) (+ 0.45d0 d)))
           (z3 (complex (+ 0.85d0 (* d 0.5d0)) (+ 0.08d0 (* d 0.25d0))))
           (t1 (tan z1))
           (t2 (tanh z1))
           (t3 (acosh z2))
           (t4 (asinh z2))
           (t5 (atanh z3))
           (t6 (acos z1)))
      (logand #xffffff (+ (fdigest18 (realpart t1)) (fdigest18 (imagpart t2))
                          (fdigest18 (realpart t3)) (fdigest18 (imagpart t4))
                          (fdigest18 (realpart t5)) (fdigest18 (imagpart t6))))))

  ;; 39. Complex/real mixed division, reciprocal, exp, and (expt real complex)
  (row18 "num18/complex-real-mixed-div-recip-and-expt-real-to-cpx" 1000
    (let* ((d (* (logand s 15) 0.02d0))
           (z128 (complex (+ 1.3d0 d) (+ 0.7d0 d)))
           (z64 (complex (float (+ 1.1d0 d) 1f0) (float (+ 0.5d0 d) 1f0)))
           (r1 (/ z128))
           (r2 (/ 1.0f0 z64))
           (r3 (/ z128 z64))
           (r4 (exp z128))
           (r5 (expt 2.5d0 z128)))
      (logand #xffffff (+ (fdigest18 (realpart r1)) (fdigest18 (realpart r2))
                          (fdigest18 (realpart r3)) (fdigest18 (realpart r4))
                          (fdigest18 (realpart r5))))))

  ;; 40. Mixed double/single 2-arg floor/ceiling/round + large-swing scale-float + decode-float
  (row18 "num18/float-mixed-2arg-floor-round-and-scale-decode" 3000
    (let* ((d (+ 17.375d0 (* s 0.25d0)))
           (sf (+ 2.75f0 (* (logand s 7) 0.125f0)))
           (lo (scale-float 1.25d0 (- -200 (logand s 15))))
           (hi (scale-float lo 400)))
      (multiple-value-bind (q1 r1) (floor d sf)
        (multiple-value-bind (q2 r2) (ceiling d sf)
          (multiple-value-bind (q3 r3) (round d sf)
            (multiple-value-bind (m1 e1 s1) (decode-float lo)
              (multiple-value-bind (m2 e2 s2) (integer-decode-float hi)
                (logand #xffffff (+ q1 q2 q3
                                    (round (* r1 1000.0d0))
                                    (round (* r2 1000.0d0))
                                    (round (* r3 1000.0d0))
                                    (fdigest18 m1) (+ e1 1000) (truncate s1)
                                    (ash m2 -40) (+ e2 1000) s2)))))))))

  ;; 41. Negative multi-limb bignum logops, wide byte fields (180,70), ash, and logcount
  (row18 "num18/bignum-neg-logops-nary-wide-fields-and-ash" 1500
    (let* ((a (- big-neg1 s))
           (b (- big-neg2 (* s 3)))
           (v1 (logeqv a b))
           (v2 (lognand a b))
           (v3 (lognor a b))
           (v4 (logandc2 a b))
           (v5 (logorc1 a b))
           (f1 (ldb bspec a))
           (f2 (dpb (+ s 1234567) bspec b))
           (f3 (mask-field bspec a))
           (f4 (deposit-field f1 bspec b))
           (sh (ash a -137))
           (lc (logcount a)))
      (logand #xffffff (+ (fold18 v1) (fold18 v2) (fold18 v3) (fold18 v4) (fold18 v5)
                          (fold18 f1) (fold18 f2) (fold18 f3) (fold18 f4) (fold18 sh) lc
                          (if (ldb-test bspec a) 1 0)))))

  ;; 42. Large-bignum log (>1024-bit), rationalize tiny double, float(bignum-ratio), bignum random
  (row18 "num18/float-conv-bignum-ratio-log-big-and-bignum-random" 800
    (let* ((lg (log (+ big-log s)))
           (rz (rationalize (+ 1.23456789d-120 (* s 1.0d-123))))
           (fl (float r-small 1d0))
           (rn (random big-rand-lim rs)))
      (logand #xffffff (+ (fdigest18 lg)
                          (fold18 (numerator rz))
                          (fold18 (denominator rz))
                          (fdigest18 fl)
                          (if (and (<= 0 rn) (< rn big-rand-lim)) 1 0))))))

;;; ============================================================================
;;; 6. SEQ18 — Sequences: Displaced/FP ELT, Cross-Type Map-Into/Merge/Search (8 rows)
;;; ============================================================================

(let* ((base-f64 (make-array 256 :element-type 'double-float :initial-element 1.0d0))
       (disp-f64 (make-array 128 :element-type 'double-float :displaced-to base-f64 :displaced-index-offset 17))
       (adj-s32 (make-array 128 :element-type '(signed-byte 32) :adjustable t :fill-pointer 96 :initial-element 0))
       (fp-sv (make-array 128 :adjustable t :fill-pointer 96 :initial-element 0))
       (v-f32 (make-array 128 :element-type 'single-float :initial-element 1.5f0))
       (v-u8 (make-array 128 :element-type '(unsigned-byte 8) :initial-element 0))
       (v-u16 (make-array 128 :element-type '(unsigned-byte 16) :initial-element 0))
       (v-s32 (make-array 128 :element-type '(signed-byte 32) :initial-element 0))
       (v-s64 (make-array 128 :element-type '(signed-byte 64) :initial-element 0))
       (v-c128 (make-array 64 :element-type '(complex double-float) :initial-element #C(1.0d0 0.5d0)))
       (v-bit1 (make-array 64 :element-type 'bit :initial-element 0))
       (v-bit2 (make-array 64 :element-type 'bit :initial-element 0))
       (out-f64 (make-array 128 :element-type 'double-float :initial-element 0.0d0))
       (out-sv (make-array 128 :adjustable t :fill-pointer 0))
       (sv-pairs (make-array 64))
       (f64-s1 (make-array 128 :element-type 'double-float :initial-element 0.0d0))
       (f64-s2 (make-array 128 :element-type 'double-float :initial-element 0.0d0))
       (f64-s3 (make-array 128 :element-type 'double-float :initial-element 0.0d0))
       (f64-s4 (make-array 128 :element-type 'double-float :initial-element 0.0d0)))
  (dotimes (i 256) (setf (aref base-f64 i) (+ 1.0d0 (* i 0.25d0))))
  (dotimes (i 96)
    (setf (aref adj-s32 i) (mod (* i 7) 29)
          (aref fp-sv i) (+ i 1)))
  (dotimes (i 128)
    (setf (aref v-f32 i) (+ 0.5f0 (* i 0.125f0))
          (aref v-u8 i) (logand (+ (* i 3) 5) #xff)
          (aref v-u16 i) (+ (* i 2) 1)
          (aref v-s32 i) (- (* i 5) 200)
          (aref v-s64 i) (- (* i 11) 500)
          (aref f64-s1 i) (+ 1.0d0 (* i 0.5d0))
          (aref f64-s2 i) (+ 2.0d0 (* i 0.5d0))
          (aref f64-s3 i) (+ 3.0d0 (* i 0.5d0))
          (aref f64-s4 i) (+ 4.0d0 (* i 0.5d0))))
  (dotimes (i 64)
    (setf (aref v-c128 i) (complex (float (+ i 1) 1d0) 0.25d0)
          (sbit v-bit1 i) (if (< i 32) 0 1)
          (sbit v-bit2 i) (if (< i 20) 0 1)
          (svref sv-pairs i) (cons (mod i 17) i)))

  ;; 43. elt / (setf elt) on displaced, adjustable, and fill-pointer vectors
  (row18 "seq18/elt-setf-elt-disp-adj-fp-vecs" 250
    (let ((sum 0))
      (dotimes (i 96)
        (let ((d (elt disp-f64 i))
              (a (elt adj-s32 i))
              (p (elt fp-sv i)))
          (setf (elt disp-f64 i) (+ d 0.125d0))
          (setf (elt adj-s32 i) (logand #xfff (+ a 1)))
          (setf (elt fp-sv i) (logand #xfff (+ p 1)))
          (incf sum (+ a p))))
      (logand #xffffff (+ sum (fdigest18 (elt disp-f64 (logand s 63)))))))

  ;; 44. map-into cross-type (f64 <- s32 + f32), fill-pointer sv, and 5-source mixed
  (row18 "seq18/map-into-2src-sv-fp-and-4src-mixed" 180
    (map-into out-f64 (lambda (a b) (+ (float a 1d0) (float b 1d0))) v-s32 v-f32)
    (setf (fill-pointer out-sv) 0)
    (map-into out-sv (lambda (a b c d) (+ a b c d)) v-u8 v-u16 v-s32 fp-sv)
    (logand #xffffff (+ (fdigest18 (aref out-f64 (logand s 127)))
                        (fill-pointer out-sv)
                        (aref out-sv (logand s 63)))))

  ;; 45. reduce on s32/u16 with :start/:end/:from-end/:initial-value and c128 + :initial-value
  (row18 "seq18/reduce-int-vec-range-from-end-and-c128-iv" 250
    (let ((r1 (reduce #'+ v-s32 :start 10 :end 110 :from-end t :initial-value s))
          (r2 (reduce #'logxor v-u16 :start 5 :end 120 :from-end t :initial-value 17))
          (r3 (reduce #'+ v-c128 :initial-value #C(1.0d0 2.0d0))))
      (logand #xffffff (+ r1 r2 (fdigest18 (realpart r3)) (fdigest18 (imagpart r3))))))

  ;; 46. remove-duplicates / delete-duplicates on FP s32, keyed simple-vector, custom :test
  (row18 "seq18/remove-duplicates-fp-typed-key-and-custom-test" 120
    (let* ((cp (make-array 96 :element-type '(signed-byte 32) :adjustable t :fill-pointer 96))
           (r2 (remove-duplicates sv-pairs :key #'car))
           (r3 (remove-duplicates v-s32 :start 0 :end 48 :test (lambda (a b) (= (mod a 11) (mod b 11))))))
      (dotimes (i 96) (setf (aref cp i) (aref adj-s32 i)))
      (let ((r1 (delete-duplicates cp)))
        (logand #xffffff (+ (length r1) (length r2) (length r3) (aref r1 0))))))

  ;; 47. merge on displaced f64, cross-type u8+u16, and bit-vectors
  (row18 "seq18/merge-disp-fp-bit-and-cross-type-vec" 120
    (let* ((m1 (merge '(vector double-float) (copy-seq disp-f64) (copy-seq f64-s1) #'<))
           (u8s (sort (copy-seq v-u8) #'<))
           (u16s (copy-seq v-u16))
           (m2 (merge '(vector (unsigned-byte 16)) u8s u16s #'<))
           (m3 (merge 'bit-vector (copy-seq v-bit1) (copy-seq v-bit2) #'<)))
      (logand #xffffff (+ (length m1) (fdigest18 (aref m1 64))
                          (aref m2 (logand s 127)) (sbit m3 50)))))

  ;; 48. search / mismatch cross-type (u8 vs u16, s32 vs f64), keyed :from-end, list in vec
  (row18 "seq18/search-mismatch-cross-type-and-key-from-end" 200
    (let* ((pat (list (aref v-u16 40) (aref v-u16 41) (aref v-u16 42)))
           (p1 (search pat v-u16))
           (p2 (mismatch v-u8 v-u16))
           (p3 (mismatch v-s32 f64-s1 :test #'=))
           (p4 (search '((5 . 0) (6 . 0)) sv-pairs :key #'car :from-end t)))
      (logand #xffffff (+ (or p1 0) (* 3 (or p2 0)) (* 5 (or p3 0)) (* 7 (or p4 0))))))

  ;; 49. substitute-if on c128, s64, and non-destructive keyed f64
  (row18 "seq18/substitute-if-c128-s64-and-non-dest-key-vec" 400
    (let* ((r1 (substitute-if #C(0.0d0 0.0d0) (lambda (z) (> (realpart z) 50.0d0)) v-c128))
           (r2 (substitute-if 0 #'minusp v-s64))
           (r3 (substitute 99.0d0 5 f64-s1 :key #'truncate)))
      (logand #xffffff (+ (fdigest18 (realpart (aref r1 60)))
                          (aref r2 0)
                          (fdigest18 (aref r3 8))))))

  ;; 50. 4-seq f64 EVERY/SOME, 7-seq EVERY, and 5-seq MAP
  (row18 "seq18/every-some-7seq-4seq-f64-and-map-5seq" 200
    (let ((e1 (every (lambda (a b c d) (< (+ a b) (+ c d))) f64-s1 f64-s2 f64-s3 f64-s4))
          (s1 (some (lambda (a b c d) (> (+ a b c d) 200.0d0)) f64-s1 f64-s2 f64-s3 f64-s4))
          (e7 (every (lambda (a b c d e f g) (and (numberp a) (numberp g) (<= b (+ c d e f 1000))))
                     v-u8 v-u16 v-s32 v-s64 f64-s1 f64-s2 fp-sv))
          (m5 (map '(simple-array double-float (*))
                   (lambda (a b c d e) (+ a b c d (float e 1d0)))
                   f64-s1 f64-s2 f64-s3 f64-s4 v-u8)))
      (logand #xffffff (+ (if e1 1 0) (if s1 2 0) (if e7 4 0)
                          (fdigest18 (aref m5 (logand s 127))))))))

;;; ============================================================================
;;; 7. LIST18 — Lists, Set Ops, Sublis/Subst, Trees, Plists & N-ary Map (8 rows)
;;; ============================================================================

(let* ((l10 (loop for i below 10 collect (* i 17)))
       (l200 (loop for i below 200 collect (* i 3)))
       (l2 (list 12 300))
       (lf96-a (loop for i below 96 collect (float i 1d0)))
       (lf96-b (loop for i below 96 collect (float (+ i 48) 1d0)))
       (str-tree (list (list "alpha" "BETA" (list "Gamma" "delta"))
                       (list "EPSILON" (list "zeta" "ALPHA") "theta")))
       (str-alist (loop for i below 24
                        collect (cons (format nil "key~D" i) (format nil "val~D" i))))
       (key-alist (append (list (cons "alpha" "A1") (cons "gamma" "G1") (cons "zeta" "Z1"))
                          str-alist))
       (pair-tree (let ((res nil))
                    (dotimes (i 24 res)
                      (push (cons (cons (mod i 7) i) (cons (mod (+ i 2) 7) (* i 3))) res))))
       (df-tree1 (let ((r nil)) (dotimes (i 20 r) (push (list (float i 1d0) (wstr18 "AbCdEf") i) r))))
       (df-tree2 (let ((r nil)) (dotimes (i 20 r) (push (list (float i 1d0) (wstr18 "aBcDeF") i) r))))
       (plist20 (loop for i below 20 append (list (intern (format nil "R18-K~D" i)) (* i 7))))
       (inds10 (loop for i from 10 below 20 collect (intern (format nil "R18-K~D" i))))
       (l9 (loop for i below 9 collect (loop for j below 24 collect (+ (* i 10) j))))
       (sym-list (loop for i below 64 collect (intern (format nil "R18-S~D" i))))
       (pair-alist (loop for i below 48 collect (cons (list (intern (format nil "R18-A~D" i)) (* i 3)) i)))
       (long-list (loop for i below 256 collect i)))

  ;; 51. set-exclusive-or / nset-exclusive-or asymmetric 10x200 + :test-not
  (row18 "list18/set-exclusive-or-asym-test-not-and-nset-xor" 80
    (let ((r1 (set-exclusive-or l10 l200))
          (r2 (nset-exclusive-or (copy-list l10) (copy-list l200)))
          (r3 (set-exclusive-or '(1 2 3 4 5) '(4 5 6 7) :test-not #'/=)))
      (logand #xffffff (+ (length r1) (* 3 (length r2)) (* 7 (length r3))))))

  ;; 52. intersection/set-difference tiny-vs-long (2x200) and 96-elem double-float :test #'=
  (row18 "list18/set-ops-tiny-vs-long-and-float-gt64" 100
    (let ((r1 (intersection l2 l200))
          (r2 (set-difference l2 l200))
          (r3 (intersection lf96-a lf96-b :test #'=))
          (r4 (union lf96-a lf96-b :test #'=)))
      (logand #xffffff (+ (length r1) (* 3 (length r2)) (* 5 (length r3)) (* 7 (length r4))))))

  ;; 53. sublis / nsublis with 24-entry :test #'string-equal, keyed :test #'equal, :test-not #'eq
  (row18 "list18/sublis-nsublis-string-ci-and-key-car" 250
    (let* ((kfn (lambda (x) (if (stringp x) x "")))
           (r1 (sublis key-alist str-tree :key kfn :test #'string-equal))
           (r2 (nsublis key-alist (copy-tree str-tree) :key kfn :test #'string-equal))
           (r3 (sublis '((1 . 99)) '(1 2 1 3) :test-not #'eq)))
      (logand #xffffff (+ (sdigest18 (caar r1)) (sdigest18 (caar r2)) (if (consp r3) (length r3) r3)))))

  ;; 54. subst / nsubst with :key + :test #'eq / #'=, and runtime subst-if
  (row18 "list18/subst-nsubst-key-car-eq-and-dyn-if" 300
    (let* ((pred (if (evenp s) #'evenp #'oddp))
           (kfn (lambda (x) (if (and (consp x) (integerp (car x))) (car x) -1)))
           (r1 (subst :hit 3 pair-tree :key kfn :test #'eql))
           (r2 (nsubst :hit 5 (copy-tree pair-tree) :key kfn :test #'=))
           (r3 (subst-if 0 (lambda (x) (and (integerp x) (funcall pred x))) '((1 2) (3 4) (5 6)))))
      (logand #xffffff (+ (length r1) (length r2) (caar r3)))))

  ;; 55. tree-equal with equalp on double-float/wide-string trees + runtime :test-not
  (row18 "list18/tree-equal-equalp-dfloat-and-test-not" 500
    (let* ((tn (if (evenp s) #'/= (lambda (a b) (not (equalp a b)))))
           (e1 (tree-equal df-tree1 df-tree2 :test #'equalp))
           (e2 (tree-equal '((1 . 2) . (3 . 4)) '((1 . 2) . (3 . 4)) :test-not tn)))
      (logand #xffffff (+ (if e1 1 0) (if e2 2 0)))))

  ;; 56. get-properties with 10-indicator list + (setf getf) / remf
  (row18 "list18/get-properties-10ind-and-setf-getf-remf" 2000
    (let ((pl (copy-list plist20)))
      (multiple-value-bind (ind val tail) (get-properties pl inds10)
        (setf (getf pl 'r18-extra) s)
        (let ((v (getf pl 'r18-extra)))
          (remf pl 'r18-extra)
          (logand #xffffff (+ (if ind 1 0) (or val 0) (length tail) v (length pl)))))))

  ;; 57. 9-list mapcar / mapcan + 9-arg append
  (row18 "list18/mapcar-mapcan-9lists-and-append-many" 200
    (let* ((a0 (nth 0 l9)) (a1 (nth 1 l9)) (a2 (nth 2 l9))
           (a3 (nth 3 l9)) (a4 (nth 4 l9)) (a5 (nth 5 l9))
           (a6 (nth 6 l9)) (a7 (nth 7 l9)) (a8 (nth 8 l9))
           (mc (mapcar (lambda (x0 x1 x2 x3 x4 x5 x6 x7 x8)
                         (+ x0 x1 x2 x3 x4 x5 x6 x7 x8))
                       a0 a1 a2 a3 a4 a5 a6 a7 a8))
           (mn (mapcan (lambda (x0 x1 x2 x3 x4 x5 x6 x7 x8)
                         (if (evenp x0) (list (+ x0 x8 x1 x2 x3 x4 x5 x6 x7)) nil))
                       a0 a1 a2 a3 a4 a5 a6 a7 a8))
           (ap (append a0 a1 a2 a3 a4 a5 a6 a7 a8)))
      (logand #xffffff (+ (car mc) (car mn) (length ap)))))

  ;; 58. member/assoc with :test-not #'eq/#'eql, assoc-if :key #'second, long nbutlast
  (row18 "list18/member-assoc-test-not-eq-and-nbutlast-long" 500
    (let* ((m1 (member (first sym-list) sym-list :test-not #'eq))
           (m2 (member 0 '(0 0 0 1 2 3) :test-not #'eql))
           (a1 (assoc-if (lambda (x) (> x 100)) pair-alist :key #'second))
           (nb (nbutlast (copy-list long-list) 12)))
      (logand #xffffff (+ (length m1) (length m2) (if a1 (cdr a1) 0) (length nb))))))

;;; ============================================================================
;;; 8. HASH18 — Hash Tables & Packages (8 rows)
;;; ============================================================================

(let* ((ht-keys (let ((v (make-array 48)))
                  (dotimes (i 48 v)
                    (let ((h (make-hash-table :test #'eql)))
                      (setf (gethash i h) (* i 3)
                            (gethash (+ i 100) h) (* i 7))
                      (setf (svref v i) h)))))
       (ht-of-hts (let ((h (make-hash-table :test #'equalp)))
                    (dotimes (i 48 h)
                      (setf (gethash (svref ht-keys i) h) (+ i 1)))))
       (pn-keys (let ((v (make-array 32)))
                  (dotimes (i 32 v)
                    (setf (svref v i) (make-pathname :directory (list :relative "dir" (format nil "sub~D" (mod i 8)))
                                                     :name (format nil "file~D" i)
                                                     :type "lisp")))))
       (ht-pn (let ((h (make-hash-table :test #'equalp)))
                (dotimes (i 32 h) (setf (gethash (svref pn-keys i) h) (+ i 10)))))
       (u8-k (make-array 8 :element-type '(unsigned-byte 8) :initial-contents '(1 2 3 4 5 6 7 8)))
       (sv-k (vector 1 2 3 4 5 6 7 8))
       (u2-k (make-array 16 :element-type '(unsigned-byte 2) :initial-element 2))
       (s64-k (make-array 8 :element-type '(signed-byte 64) :initial-contents '(10 -20 30 -40 50 -60 70 -80)))
       (ht-cross (let ((h (make-hash-table :test #'equalp)))
                   (setf (gethash u8-k h) 101
                         (gethash u2-k h) 202
                         (gethash s64-k h) 303
                         (gethash 42 h) 404
                         (gethash 77.0d0 h) 505)
                   h))
       (eq-objs (let ((v (make-array 64)))
                  (dotimes (i 64 v) (setf (svref v i) (cons i (* i 3))))))
       (ht-eq (let ((h (make-hash-table :test #'eq)))
                (dotimes (i 64 h) (setf (gethash (svref eq-objs i) h) i))))
       (deep-conses (let ((v (make-array 32)))
                      (dotimes (i 32 v)
                        (let ((c (list i)))
                          (dotimes (d 10) (setf c (cons d c)))
                          (setf (svref v i) c)))))
       (long-wstrs (let ((v (make-array 32))
                         (pfx (make-string 140 :initial-element (code-char #x03b1))))
                     (dotimes (i 32 v)
                       (setf (svref v i) (concatenate 'string pfx (format nil "~3,'0D" i))))))
       (ht-eq-deep (let ((h (make-hash-table :test #'equal)))
                     (dotimes (i 32 h)
                       (setf (gethash (svref deep-conses i) h) (+ i 1))
                       (setf (gethash (svref long-wstrs i) h) (+ i 100)))))
       (ht-tomb (let ((h (make-hash-table :test #'eql :size 256)))
                  (dotimes (i 200) (setf (gethash i h) (* i 5)))
                  (dotimes (i 160) (remhash i h))
                  h)))

  ;; 59. equalp hash-table with hash-table keys
  (row18 "hash18/equalp-ht-hash-table-keys-collision" 40
    (let ((sum 0))
      (dotimes (i 48)
        (incf sum (or (gethash (svref ht-keys i) ht-of-hts) 0)))
      (logand #xffffff sum)))

  ;; 60. equalp hash-table with pathname keys + cross-type simple-vector vs u8 probe
  (row18 "hash18/equalp-ht-pathname-keys-and-cross-vec" 200
    (let ((sum 0))
      (dotimes (i 32)
        (incf sum (or (gethash (svref pn-keys i) ht-pn) 0)))
      (incf sum (or (gethash sv-k ht-cross) 0))
      (logand #xffffff sum)))

  ;; 61. equalp hash-table with u2, s64, and cross-numeric float-vs-fixnum probes
  (row18 "hash18/equalp-ht-u2-s64-and-cross-numeric" 4000
    (logand #xffffff (+ (or (gethash u2-k ht-cross) 0)
                        (or (gethash s64-k ht-cross) 0)
                        (or (gethash 42.0d0 ht-cross) 0)
                        (or (gethash 77 ht-cross) 0)
                        (or (gethash 42.0f0 ht-cross) 0))))

  ;; 62. eq hash-table lookups interleaved with minor GC churn (address-hash refresh)
  (row18 "hash18/eq-eql-ht-post-gc-address-refresh" 400
    (let ((sum 0))
      (dotimes (j 400)
        (let ((tmp (cons j (cons (+ j 1) nil))))
          (incf sum (car tmp))))
      (dotimes (i 64)
        (incf sum (or (gethash (svref eq-objs i) ht-eq) 0)))
      (logand #xffffff sum)))

  ;; 63. equal hash-table with deep conses and >128-char shared-prefix wide strings
  (row18 "hash18/equal-ht-deep-cons-and-long-wide-str" 180
    (let ((sum 0))
      (dotimes (i 32)
        (incf sum (or (gethash (svref deep-conses i) ht-eq-deep) 0))
        (incf sum (or (gethash (svref long-wstrs i) ht-eq-deep) 0)))
      (logand #xffffff sum)))

  ;; 64. maphash with runtime function on tombstoned table + with-hash-table-iterator
  (row18 "hash18/maphash-dyn-fn-tombstones-and-whti" 800
    (let* ((sum 0)
           (fn (if (evenp s)
                   (lambda (k v) (incf sum (+ k v)))
                   (lambda (k v) (incf sum (+ k (* v 2)))))))
      (maphash fn ht-tomb)
      (with-hash-table-iterator (next ht-tomb)
        (loop (multiple-value-bind (more k v) (next)
                (unless more (return))
                (incf sum (+ k v)))))
      (logand #xffffff sum))))

;; Package benchmarks (65-66)
(eval-when (:compile-toplevel :load-toplevel :execute)
  (dolist (name '("R18-P1" "R18-P2" "R18-P3" "R18-U"))
    (when (find-package name) (delete-package name)))
  (let ((p1 (make-package "R18-P1" :use nil))
        (p2 (make-package "R18-P2" :use nil))
        (p3 (make-package "R18-P3" :use nil)))
    (dotimes (i 24)
      (export (intern (format nil "A~D" i) p1) p1)
      (export (intern (format nil "B~D" i) p2) p2)
      (export (intern (format nil "C~D" i) p3) p3))
    (let ((pu (make-package "R18-U" :use (list p1 p2 p3))))
      (shadow '("A0") pu)
      (dotimes (i 12) (intern (format nil "L~D" i) pu)))))

(let* ((pu (find-package "R18-U"))
       (p1 (find-package "R18-P1"))
       (p2 (find-package "R18-P2"))
       (p3 (find-package "R18-P3"))
       (base-name (bstr18 "XXA12YY"))
       (disp-name (make-array 3 :element-type 'base-char :displaced-to base-name :displaced-index-offset 2))
       (batch-syms (loop for i below 12 collect (intern (format nil "B~D" i) p2))))

  ;; 65. with-package-iterator and do-symbols on package using 3 packages with shadowing
  (row18 "hash18/w-p-i-multi-use-and-do-symbols-shadowed" 120
    (let ((cnt 0))
      (with-package-iterator (next pu :internal :external :inherited)
        (loop (multiple-value-bind (more sym acc pkg) (next)
                (declare (ignore acc pkg))
                (unless more (return))
                (incf cnt (length (symbol-name sym))))))
      (do-symbols (sym pu)
        (incf cnt (length (symbol-name sym))))
      (logand #xffffff cnt)))

  ;; 66. batch import, export with 3 users, and find-symbol on displaced string
  (row18 "hash18/pkg-batch-import-export-users-disp-intern" 120
    (let* ((tmp (make-package "R18-TMP" :use nil))
           (u1 (make-package "R18-TU1" :use (list tmp)))
           (u2 (make-package "R18-TU2" :use (list tmp)))
           (u3 (make-package "R18-TU3" :use (list tmp)))
           (found (find-symbol disp-name pu)))
      (unwind-protect
           (progn
             (import batch-syms tmp)
             (export batch-syms tmp)
             (logand #xffffff (+ (if found (length (symbol-name found)) 0)
                                 (if (find-symbol "B5" u1) 1 0)
                                 (if (find-symbol "B5" u2) 2 0)
                                 (if (find-symbol "B5" u3) 4 0))))
        (delete-package u3)
        (delete-package u2)
        (delete-package u1)
        (delete-package tmp)))))

;;; ============================================================================
;;; 9. CLOS18 — CLOS, Method Combinations, Types, Coerce & Restarts (8 rows)
;;; ============================================================================

(define-method-combination r18-sum-mc ()
  ((around (:around))
   (primary () :required t))
  (let ((form (if (rest primary)
                  `(+ ,@(mapcar (lambda (m) `(call-method ,m)) primary))
                  `(call-method ,(first primary)))))
    (if around
        `(call-method ,(first around) (,@(rest around) (make-method ,form)))
        form)))

(defclass r18-base () ((x :initarg :x :initform 1 :accessor r18-x)))
(defclass r18-sub (r18-base) ((y :initarg :y :initform 2 :accessor r18-y)))
(defclass r18-c0 (r18-base) ()) (defclass r18-c1 (r18-base) ())
(defclass r18-c2 (r18-base) ()) (defclass r18-c3 (r18-base) ())
(defclass r18-c4 (r18-base) ()) (defclass r18-c5 (r18-base) ())
(defclass r18-c6 (r18-base) ()) (defclass r18-c7 (r18-base) ())
(defclass r18-c8 (r18-base) ()) (defclass r18-c9 (r18-base) ())
(defclass r18-c10 (r18-base) ()) (defclass r18-c11 (r18-base) ())

(defclass r18-cls-alloc ()
  ((inst :initarg :inst :initform 5 :accessor r18-inst)
   (shared :initarg :shared :initform 10 :allocation :class :accessor r18-shared))
  (:default-initargs :inst 11))

(defmethod initialize-instance :around ((obj r18-cls-alloc) &rest args)
  (declare (ignore args))
  (call-next-method))

(defgeneric r18-gf-long-mc (obj k) (:method-combination r18-sum-mc))
(defmethod r18-gf-long-mc ((obj r18-base) k) (+ (r18-x obj) k))
(defmethod r18-gf-long-mc ((obj r18-sub) k) (+ (r18-y obj) (* k 2)))
(defmethod r18-gf-long-mc :around ((obj r18-sub) k) (+ 10 (call-next-method)))

(defgeneric r18-gf-nconc (obj &key bias) (:method-combination nconc))
(defmethod r18-gf-nconc nconc ((obj r18-base) &key (bias 0)) (list (+ (r18-x obj) bias)))
(defmethod r18-gf-nconc nconc ((obj r18-sub) &key (bias 0)) (list (+ (r18-y obj) bias)))

(defgeneric r18-gf-5arg (a b c d e))
(defmethod r18-gf-5arg ((a r18-base) b c d e) (+ (r18-x a) b c d e))
(defmethod r18-gf-5arg ((a r18-sub) b c d e) (+ (r18-x a) (r18-y a) b c d e))

(defgeneric r18-gf-poly12 (obj))
(defmethod r18-gf-poly12 ((o r18-c0)) (+ (r18-x o) 0))
(defmethod r18-gf-poly12 ((o r18-c1)) (+ (r18-x o) 1))
(defmethod r18-gf-poly12 ((o r18-c2)) (+ (r18-x o) 2))
(defmethod r18-gf-poly12 ((o r18-c3)) (+ (r18-x o) 3))
(defmethod r18-gf-poly12 ((o r18-c4)) (+ (r18-x o) 4))
(defmethod r18-gf-poly12 ((o r18-c5)) (+ (r18-x o) 5))
(defmethod r18-gf-poly12 ((o r18-c6)) (+ (r18-x o) 6))
(defmethod r18-gf-poly12 ((o r18-c7)) (+ (r18-x o) 7))
(defmethod r18-gf-poly12 ((o r18-c8)) (+ (r18-x o) 8))
(defmethod r18-gf-poly12 ((o r18-c9)) (+ (r18-x o) 9))
(defmethod r18-gf-poly12 ((o r18-c10)) (+ (r18-x o) 10))
(defmethod r18-gf-poly12 ((o r18-c11)) (+ (r18-x o) 11))

(defgeneric r18-gf-cnm-rest (obj &rest args))
(defmethod r18-gf-cnm-rest :before ((o r18-base) &rest args) (declare (ignore args)) nil)
(defmethod r18-gf-cnm-rest :after ((o r18-base) &rest args) (declare (ignore args)) nil)
(defmethod r18-gf-cnm-rest ((o r18-base) &rest args)
  (let ((s (r18-x o))) (dolist (a args s) (incf s a))))
(defmethod r18-gf-cnm-rest ((o r18-sub) &rest args)
  (+ (r18-y o) (apply #'call-next-method o (mapcar #'1+ args))))
(defmethod r18-gf-cnm-rest :around ((o r18-sub) &rest args)
  (if (and args (evenp (car args)))
      (call-next-method o (1+ (car args)) (or (cadr args) 0))
      (call-next-method)))

(define-condition r18-cond (error)
  ((code :initarg :code :initform 0 :reader r18-cond-code)))

(let* ((sub (make-instance 'r18-sub :x 3 :y 7))
       (poly12 (vector (make-instance 'r18-c0 :x 1) (make-instance 'r18-c1 :x 2)
                       (make-instance 'r18-c2 :x 3) (make-instance 'r18-c3 :x 4)
                       (make-instance 'r18-c4 :x 5) (make-instance 'r18-c5 :x 6)
                       (make-instance 'r18-c6 :x 7) (make-instance 'r18-c7 :x 8)
                       (make-instance 'r18-c8 :x 9) (make-instance 'r18-c9 :x 10)
                       (make-instance 'r18-c10 :x 11) (make-instance 'r18-c11 :x 12)))
       (cls-obj (find-class 'r18-cls-alloc))
       (gf5 #'r18-gf-5arg)
       (sub-pairs (vector '((and (integer 0 100) (not (eql 50))) . (integer 0 200))
                          '((cons fixnum string) . (cons integer (not number)))
                          '((or (simple-array (unsigned-byte 8) (8)) (simple-array (unsigned-byte 8) (16))) . (array (unsigned-byte 8) (*)))
                          '((not string) . (not simple-base-string))))
       (tp-specs (vector '(array double-float (4 4))
                         '(double-float (0.0d0) (10.0d0))
                         '(and (not null) (cons fixnum (cons string null)))))
       (m2-44 (make-array '(4 4) :element-type 'double-float :initial-element 1.0d0))
       (cons-v (list 42 "ok"))
       (bit-src (loop for i below 32 collect (logand i 1)))
       (ch-src (loop for i below 16 collect (code-char (+ 65 i))))
       (u8-src (loop for i below 16 collect (* i 3)))
       (cond-sym 'r18-cond))

  ;; 67. Long-form method combination + nconc built-in MC with &key
  (row18 "clos18/gf-long-form-mc-and-builtin-list-nconc" 4000
    (let ((v1 (r18-gf-long-mc sub s))
          (v2 (r18-gf-nconc sub :bias s)))
      (logand #xffffff (+ v1 (first v2) (second v2)))))

  ;; 68. Dynamic 5-arg funcall GF + 12-class polymorphic dispatch
  (row18 "clos18/gf-dyn-funcall-5arg-and-poly-12class-overflow" 3000
    (let ((sum (funcall gf5 sub s 2 3 4)))
      (dotimes (i 12)
        (incf sum (r18-gf-poly12 (svref poly12 i))))
      (logand #xffffff sum)))

  ;; 69. call-next-method with explicit args + &rest + :around/:before/:after
  (row18 "clos18/gf-cnm-with-args-and-rest-before-after" 3000
    (logand #xffffff (+ (r18-gf-cnm-rest sub s 4)
                        (r18-gf-cnm-rest sub (+ s 1) 5))))

  ;; 70. make-instance with runtime class object, :allocation :class, :default-initargs & :around
  (row18 "clos18/make-instance-dyn-class-alloc-and-around" 4000
    (let ((o (make-instance cls-obj :inst s)))
      (logand #xffffff (+ (r18-inst o) (r18-shared o)))))

  ;; 71. Dynamic subtypep on compound and/not/cons/array types
  (row18 "clos18/subtypep-compound-and-not-cons-array-dyn" 1800
    (let ((sum 0))
      (dotimes (i 4)
        (let ((pair (svref sub-pairs i)))
          (multiple-value-bind (subp cert) (subtypep (car pair) (cdr pair))
            (declare (ignore cert))
            (incf sum (if subp 1 0)))))
      (logand #xffffff sum)))

  ;; 72. Dynamic typep on 2D array, exclusive real bounds, and compound cons
  (row18 "clos18/typep-dyn-2d-array-excl-real-and-cons" 2500
    (let ((t0 (svref tp-specs 0))
          (t1 (svref tp-specs 1))
          (t2 (svref tp-specs 2)))
      (logand #xffffff (+ (if (typep m2-44 t0) 1 0)
                          (if (typep 5.5d0 t1) 2 0)
                          (if (typep 0.0d0 t1) 4 0)
                          (if (typep cons-v t2) 8 0)))))

  ;; 73. coerce to sized bit-vector, simple-base-string, and 1D typed array
  (row18 "clos18/coerce-sized-bitvec-base-str-and-array-1d" 2000
    (let ((c1 (coerce bit-src '(simple-bit-vector 32)))
          (c2 (coerce ch-src '(simple-base-string 16)))
          (c3 (coerce u8-src '(array (unsigned-byte 8) (16)))))
      (logand #xffffff (+ (sbit c1 (logand s 31))
                          (char-code (schar c2 (logand s 15)))
                          (aref c3 (logand s 15))))))

  ;; 74. Nested restart-case with :test, with-condition-restarts & runtime make-condition
  (row18 "clos18/restart-case-test-assoc-and-dyn-make-cond" 2000
    (let ((c (make-condition cond-sym :code s)))
      (restart-case
          (with-condition-restarts c (list (find-restart 'r18-use c))
            (let ((r (find-restart 'r18-use c)))
              (if r (invoke-restart r (+ (r18-cond-code c) 10)) 0)))
        (r18-skip () :test (lambda (x) (declare (ignore x)) nil) -1)
        (r18-use (v) :test (lambda (x) (or (null x) (typep x 'r18-cond))) v)))))

;;; ============================================================================
;;; 10. IO18 — Format, Pprint, Print-Circle, Reader, Compound Streams & Pathnames (8 rows)
;;; ============================================================================

(eval-when (:compile-toplevel :load-toplevel :execute)
  (setf (logical-pathname-translations "R18LOG")
        '(("SRC;**;*.LISP.*" "/tmp/r18-out/**/*.lisp")
          ("**;*.*.*" "/tmp/r18-root/**/*.*"))))

(let* ((dyn-fmt-f "~,4F|~8,2E|~9,3G")
       (dyn-fmt-s "~,3F|~7,2E")
       (fmtr (formatter "~@R:~,2F:~10T~D"))
       (fp-out (make-array 64 :element-type 'character :adjustable t :fill-pointer 0))
       (pp-data '(alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu))
       (pp-tbl (copy-pprint-dispatch nil))
       (cyc-graph (let* ((a (list 1 2 nil))
                         (b (list 'x 'y a)))
                    (setf (third a) b)
                    (list a b (vector a b 'AlphaBeta))))
       (rt-inv (let ((rt (copy-readtable nil))) (setf (readtable-case rt) :invert) rt))
       (rt-pre (let ((rt (copy-readtable nil))) (setf (readtable-case rt) :preserve) rt))
       (rt-disp (let ((rt (copy-readtable nil)))
                  (set-dispatch-macro-character #\# #\Q
                    (lambda (stream subchar arg)
                      (declare (ignore subchar arg))
                      (let ((v (read stream t nil t)))
                        (list 'q v)))
                    rt)
                  rt))
       (inv-input "(FooBar baz-QUX |Escaped\\|Sym| foo\\-bar 12345)")
       (circ-input (with-output-to-string (out)
                     (write-string "(" out)
                     (dotimes (i 24)
                       (format out "#~D=(n~D #~D#) " (1+ i) i (1+ i)))
                     (write-string "#Q(hello 42) #Q(world 99))" out)))
       (p-wild (make-pathname :directory '(:absolute "a" :wild-inferiors "c") :name :wild :type "lisp"))
       (p-tgt (make-pathname :directory '(:absolute "a" "b1" "b2" "c") :name "foo" :type "lisp"))
       (p-log (logical-pathname "R18LOG:SRC;SUB;MOD.LISP")))
  (set-pprint-dispatch '(cons (eql alpha))
                       (lambda (s obj) (write-char #\[ s) (write (car obj) :stream s) (write-char #\] s))
                       0 pp-tbl)

  ;; 75. Runtime format control string with ~F, ~E, ~G on single & double floats
  (row18 "io18/format-dyn-ctrl-sfloat-exp-and-general" 600
    (let ((*read-default-float-format* 'single-float)
          (d (+ 12.3456d0 (* s 0.25d0)))
          (f (+ 3.25f0 (* s 0.125f0))))
      (let ((s1 (format nil dyn-fmt-f d d d))
            (s2 (format nil dyn-fmt-s f f)))
        (logand #xffffff (+ (length s1) (length s2)
                            (char-code (char s1 0)) (char-code (char s2 0)))))))

  ;; 76. format to fill-pointer string + complex formatter (~@R, ~F, ~T)
  (row18 "io18/format-to-fp-string-and-formatter-complex" 1000
    (setf (fill-pointer fp-out) 0)
    (format fp-out "id=~D val=~,2F" (+ s 1) (+ 1.5d0 (* s 0.25d0)))
    (let ((s2 (format nil fmtr (+ 1 (mod s 39)) (+ 2.5d0 (* s 0.25d0)) s)))
      (logand #xffffff (+ (sdigest18 fp-out) (sdigest18 s2)))))

  ;; 77. pprint-tabular / pprint-fill / pprint-linear + custom *print-pprint-dispatch*
  (row18 "io18/pprint-tabular-fill-linear-and-custom-dispatch" 60
    (let* ((*print-right-margin* 36)
           (s1 (with-output-to-string (st) (pprint-tabular st pp-data t nil 10)))
           (s2 (with-output-to-string (st) (pprint-fill st pp-data t)))
           (s3 (with-output-to-string (st) (pprint-linear st pp-data t)))
           (s4 (let ((*print-pprint-dispatch* pp-tbl) (*print-pretty* t))
                 (with-output-to-string (st) (write pp-data :stream st)))))
      (logand #xffffff (+ (count #\a (string-downcase s1))
                          (count #\a (string-downcase s2))
                          (count #\a (string-downcase s3))
                          (sdigest18 s4)))))

  ;; 78. print-circle true cyclic graph + print-case :capitalize + print-level/length/gensym
  (row18 "io18/print-circle-cyclic-graph-level-length" 150
    (let* ((*print-circle* t)
           (*print-case* :capitalize)
           (*print-level* 4)
           (*print-length* 4)
           (*print-gensym* nil)
           (out (write-to-string cyc-graph)))
      (logand #xffffff (+ (length out) (count #\# out) (count #\= out)))))

  ;; 79. Reader with :invert / :preserve readtable-case and escaped tokens
  (row18 "io18/read-invert-preserve-case-and-escaped-tokens" 800
    (let ((r1 (let ((*readtable* rt-inv)) (read-from-string inv-input)))
          (r2 (let ((*readtable* rt-pre)) (read-from-string inv-input))))
      (logand #xffffff (+ (sdigest18 (symbol-name (first r1)))
                          (sdigest18 (symbol-name (second r1)))
                          (sdigest18 (symbol-name (third r1)))
                          (sdigest18 (symbol-name (first r2)))
                          (fifth r2)))))

  ;; 80. Reader on 24-node circular #n=...#n# graph + custom #Q dispatch macro
  (row18 "io18/read-circular-large-graph-and-custom-dispatch" 60
    (let* ((*readtable* rt-disp)
           (obj (read-from-string circ-input)))
      (logand #xffffff (+ (length obj)
                          (if (eq (first obj) (second (first obj))) 1 0)
                          (if (eq (nth 23 obj) (second (nth 23 obj))) 2 0)
                          (second (second (nth 24 obj)))))))

  ;; 81. Stacked compound streams: synonym -> two-way -> echo -> concatenated(3) + broadcast(3) + WOTS FP
  (row18 "io18/compound-streams-stacked-char-and-line-io" 800
    (let* ((c1 (make-string-input-stream "line-one"))
           (c2 (make-string-input-stream (format nil "~%line-two~%")))
           (c3 (make-string-input-stream "line-three"))
           (cat (make-concatenated-stream c1 c2 c3))
           (o1 (make-string-output-stream))
           (o2 (make-string-output-stream))
           (o3 (make-string-output-stream))
           (bc (make-broadcast-stream o1 o2 o3))
           (ec (make-echo-stream cat o1))
           (tw (make-two-way-stream ec bc))
           (*r18-syn* tw)
           (syn (make-synonym-stream '*r18-syn*))
           (l1 (read-line syn nil ""))
           (l2 (read-line syn nil ""))
           (l3 (read-line syn nil "")))
      (declare (special *r18-syn*))
      (write-string l1 syn)
      (write-char #\| syn)
      (write-string l3 syn)
      (let ((wfp (make-array 32 :element-type 'character :adjustable t :fill-pointer 0)))
        (with-output-to-string (s-out wfp)
          (write-string l2 s-out))
        (logand #xffffff (+ (sdigest18 l1) (sdigest18 l2) (sdigest18 l3)
                            (sdigest18 (get-output-stream-string o2))
                            (sdigest18 wfp))))))

  ;; 82. Pathname mid-path :wild-inferiors match, logical->physical translate-pathname, :case :common
  (row18 "io18/pathname-wild-inferiors-logical-translate-and-case" 800
    (let* ((m (pathname-match-p p-tgt p-wild))
           (tr (translate-logical-pathname p-log))
           (cm (make-pathname :directory '(:relative "FOO" "bar") :name "BAZ" :type "LISP" :case :common))
           (nm (pathname-name cm :case :common)))
      (logand #xffffff (+ (if m 1 0)
                          (length (pathname-directory tr))
                          (sdigest18 (string-downcase (pathname-name tr)))
                          (sdigest18 (string-downcase nm)))))))

;;; ============================================================================
;;; 11. EVAL18 — Evaluator, Compile Latency, Macroexpand, Loop & MVC (8 rows)
;;; ============================================================================

(declaim (notinline r18-p1 r18-p2 r18-p3 r18-p4 r18-key-sink))
(defun r18-p1 (x) (values (+ x 1) (+ x 2)))
(defun r18-p2 (x) (values (+ x 3) (+ x 4) (+ x 5)))
(defun r18-p3 (x) (values (+ x 6) (+ x 7)))
(defun r18-p4 (x) (values (+ x 8) (+ x 9)))
(defun r18-key-sink (a b c d e f g &key (k1 1) (k2 2))
  (+ a b c d e f g k1 k2))

(defvar *r18-ev-arr* (make-array '(4 4 4) :initial-element 0))
(defvar *r18-ev-sv* (vector 1 2 3 4 5 6 7 8))
(defvar *r18-ev-pair* (cons 10 20))
(defvar *r18-pv-syms* '(r18-pv0 r18-pv1 r18-pv2 r18-pv3 r18-pv4 r18-pv5))
(declaim (special r18-pv0 r18-pv1 r18-pv2 r18-pv3 r18-pv4 r18-pv5))

(let* ((f-ecase-do '(let ((acc 0))
                      (do ((i 0 (1+ i))) ((>= i 8))
                        (incf acc (ecase (logand i 3) (0 11) (1 22) (2 33) (3 44))))
                      (do* ((j 1 (1+ j)) (k (* j 2) (* j 2))) ((> j 5))
                        (incf acc k))
                      (destructuring-bind (a b &key (c 5) (d 7)) '(1 2 :d 9)
                        (+ acc a b c d))))
       (f-setf-places '(progn
                         (setf (aref *r18-ev-arr* 1 2 3) 42)
                         (setf (values (car *r18-ev-pair*) (cdr *r18-ev-pair*)) (values 13 27))
                         (incf (svref *r18-ev-sv* 3) 1)
                         (+ (aref *r18-ev-arr* 1 2 3) (car *r18-ev-pair*)
                            (cdr *r18-ev-pair*) (svref *r18-ev-sv* 3))))
       (f-labels-mvc '(labels ((ev (n) (if (zerop n) t (od (1- n))))
                               (od (n) (if (zerop n) nil (ev (1- n)))))
                        (let ((adder (let ((base 10)) (lambda (x y) (+ base x y)))))
                          (multiple-value-call (lambda (a b c d) (+ a b c d (if (ev 6) 1 0)))
                            (values 1 2)
                            (values (funcall adder 3 4) 5)))))
       (f-tag-macro-progv '(macrolet ((m2 (x) `(+ ,x ,x)))
                             (progv '(r18-pv0 r18-pv1) '(10 20)
                               (let ((i 0) (acc 0))
                                 (tagbody
                                  top
                                    (cond ((>= i 5) (go done))
                                          (t (incf acc (m2 (+ i (symbol-value 'r18-pv0))))
                                             (incf i)
                                             (go top)))
                                  done)
                                 (+ acc (symbol-value 'r18-pv1))))))
       (mx-forms (vector '(loop for (a . b) across vec for x = 1 then (+ x 2) and y = 0 then (+ y x)
                                appending (list a b x y))
                         '(setf (values (aref arr i j) (car p)) (floor a b))
                         '(handler-case (foo x) (type-error (e) e) (error (e) nil))
                         '(with-hash-table-iterator (next ht) (next))))
       (loop-pairs (let ((v (make-array 64)))
                     (dotimes (i 64 v) (setf (svref v i) (cons i (+ i 10)))))))

  ;; 83. eval on ecase, do, do*, and destructuring-bind with &key
  (row18 "eval18/eval-ecase-do-do-star-and-dbind-key" 150
    (logand #xffffff (eval f-ecase-do)))

  ;; 84. eval on 3D (setf aref), (setf (values (car ...) (cdr ...))), and (incf (svref ...))
  (row18 "eval18/eval-setf-3d-aref-values-car-incf-place" 200
    (setf (svref *r18-ev-sv* 3) 4)
    (logand #xffffff (eval f-setf-places)))

  ;; 85. eval on mutual labels, lexical closure, and multiple-value-call
  (row18 "eval18/eval-labels-closures-and-mvc" 150
    (logand #xffffff (eval f-labels-mvc)))

  ;; 86. eval on tagbody with nested go in cond, progv, and macrolet
  (row18 "eval18/eval-tagbody-nested-go-progv-and-macrolet" 150
    (logand #xffffff (eval f-tag-macro-progv)))

  ;; 87. (compile nil ...) latency on small arithmetic/loop/closure lambdas
  (row18 "eval18/compile-small-lambdas-arith-loop-closures" 20
    (let* ((f1 (compile nil `(lambda (x) (+ (* x 3) ,s))))
           (f2 (compile nil '(lambda (n)
                               (let ((acc 0))
                                 (dotimes (i n acc) (incf acc (+ i 1)))))))
           (f3 (compile nil '(lambda (a) (let ((k (+ a 1))) (lambda (b) (+ k b)))))))
      (logand #xffffff (+ (funcall f1 7) (funcall f2 10) (funcall (funcall f3 5) 9)))))

  ;; 88. macroexpand-1 on heavy ANSI macros (loop, setf-values, handler-case, whti)
  (row18 "eval18/macroexpand-heavy-loop-setf-handler-whti" 600
    (let ((sum 0))
      (dotimes (i 4)
        (let ((exp (macroexpand-1 (svref mx-forms i))))
          (incf sum (if (consp exp) 1 0))))
      (logand #xffffff sum)))

  ;; 89. loop destructuring across vector, parallel = ... then ... and ..., appending/nconcing
  (row18 "eval18/loop-destr-across-appending-and-parallel-then" 1000
    (let ((lst (loop for (a . b) across loop-pairs
                     for x = 1 then (+ x 2)
                     and y = 0 then (+ y x)
                     appending (list (+ a x) (+ b y))))
          (lst2 (loop for (a . b) across loop-pairs
                      nconcing (list (+ a b s)))))
      (logand #xffffff (+ (length lst) (car lst) (car (last lst)) (length lst2) (car lst2)))))

  ;; 90. Compiled 4-producer multiple-value-call (9 vals), 7-arg apply to &key, and 6-var progv
  (row18 "eval18/compiled-mvc-multi-prod-progv-and-apply-key" 3000
    (let ((v1 (multiple-value-call (lambda (a b c d e f g h i) (+ a b c d e f g h i))
                (r18-p1 s) (r18-p2 s) (r18-p3 s) (r18-p4 s)))
          (v2 (apply #'r18-key-sink 1 2 3 4 5 6 7 '(:k1 11 :k2 22)))
          (v3 (progv *r18-pv-syms* (list s 2 3 4 5 6)
                (+ (symbol-value 'r18-pv0) (symbol-value 'r18-pv1)
                   (symbol-value 'r18-pv2) (symbol-value 'r18-pv3)
                   (symbol-value 'r18-pv4) (symbol-value 'r18-pv5)))))
      (logand #xffffff (+ v1 v2 v3)))))

(dolist (b (nreverse *adv-benches*))
  (adv-run (car b) (cdr b)))
