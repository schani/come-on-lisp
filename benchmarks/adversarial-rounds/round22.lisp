;;;; Adversarial micro-benchmarks, round 22: COL, SBCL and compiled CLISP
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

(defmacro repeat22 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row22 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat22 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun fold22 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest22 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest22 (s)
  (let ((h 0))
    (dotimes (i (length s) h)
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP22 — Compiler Frontend, Optimizer, Regalloc & ARM64 Codegen (14 rows)
;;; ============================================================================

(defun r22-i16-rma-store (m2 i v)
  (declare (type (array (signed-byte 16) (* *)) m2) (type fixnum i))
  (setf (row-major-aref m2 i) v))

(defun r22-signed-arr-writes (a32 a8 m16 seed)
  (declare (type (array (signed-byte 32) (*)) a32)
           (type (array (signed-byte 8) (*)) a8)
           (type (array (signed-byte 16) (* *)) m16)
           (type fixnum seed))
  (let ((err-hit (if (eq (array-element-type m16) 't)
                     1
                     (handler-case (progn (r22-i16-rma-store m16 0 50000) 0)
                       (type-error () 1))))
        (acc 0))
    (declare (type fixnum err-hit acc))
    (dotimes (i 16)
      (dotimes (j 16)
        (let ((k (+ (* i 16) j))
              (v32 (- (+ (* i 1000) (* j 17) seed) 5000))
              (v8  (- (logand (+ i j seed) 127) 64))
              (v16 (- (+ (* i 100) j seed) 800)))
          (declare (type fixnum k v32 v8 v16))
          (setf (aref a32 k) v32
                (aref a8 k) v8
                (aref m16 i j) v16)
          (setf acc (logand #xffffff (+ acc (aref a32 k) (aref a8 k) (aref m16 i j)))))))
    (logand #xffffff (+ (* err-hit #x10000) acc))))

(defun r22-elt-typed (da ua ba s)
  (declare (type (simple-array double-float (*)) da)
           (type (simple-array (unsigned-byte 8) (*)) ua)
           (type simple-base-string ba)
           (type fixnum s))
  (let ((facc 0.0d0) (iacc 0) (n (length da)))
    (declare (type double-float facc) (type fixnum iacc n))
    (dotimes (i n)
      (let ((d (elt da i))
            (u (elt ua i))
            (c (elt ba i)))
        (setf (elt da i) (+ d 0.125d0))
        (setf (elt ua i) (logand #xff (+ u 1 s)))
        (incf facc d)
        (setf iacc (logand #xffffff (+ iacc u (char-code c))))))
    (logand #xffffff (+ iacc (round facc)))))

(defun r22-guarded-math-the (da)
  (declare (type (simple-array double-float (*)) da))
  (let ((acc 0.0d0) (n (length da)))
    (declare (type double-float acc) (type fixnum n))
    (dotimes (i n)
      (let* ((x (aref da i))
             (a (the double-float (log x)))
             (b (the double-float (asin x)))
             (c (the double-float (acos x)))
             (d (the double-float (atanh x))))
        (declare (type (double-float 0.1d0 0.9d0) x)
                 (type double-float a b c d))
        (incf acc (+ (* a 0.5d0) b c (* d 0.25d0)))))
    (logand #xffffff (round (* acc 1000.0d0)))))

(defun r22-case-const-ret (ops str)
  (declare (type (simple-array (unsigned-byte 8) (*)) ops)
           (type simple-base-string str))
  (let ((acc 0) (n (length ops)))
    (declare (type fixnum acc n))
    (dotimes (r 8)
      (dotimes (i n)
        (let ((w1 (case (aref ops i)
                    (0 11) (1 23) (2 37) (3 53) (4 71) (5 89) (6 107) (7 131) (t 3)))
              (w2 (case (schar str i)
                    (#\a 5) (#\b 13) (#\c 19) (#\d 29) (#\e 41) (#\f 59) (#\g 67) (#\h 79) (t 1))))
          (setf acc (logand #xffffff (+ acc (* w1 3) w2))))))
    acc))

(defun r22-local-catch-mutated-acc (da ua)
  (declare (type (simple-array double-float (*)) da)
           (type (simple-array (unsigned-byte 64) (*)) ua))
  (let ((facc 0.0d0) (uacc 0) (n (length da)))
    (declare (type double-float facc) (type (unsigned-byte 64) uacc) (type fixnum n))
    (flet ((bump (x u)
             (declare (type double-float x) (type (unsigned-byte 64) u))
             (setf facc (+ facc (* x 0.75d0))
                   uacc (logand #xffffffffffffffff (+ uacc u)))))
      (dotimes (i n)
        (bump (aref da i) (aref ua i))))
    (catch 'r22-done
      (dotimes (i n)
        (setf facc (+ facc (* (aref da i) 0.25d0))
              uacc (logand #xffffffffffffffff (logxor uacc (aref ua i))))))
    (logand #xffffff (+ (round (* facc 100.0d0)) (logand #xffffff uacc)))))

(defun r22-uwp-hot-loop (da)
  (declare (type (simple-array double-float (*)) da))
  (let ((acc 0.0d0) (cleanups 0) (n (length da)))
    (declare (type double-float acc) (type fixnum cleanups n))
    (dotimes (i n)
      (let ((v (unwind-protect
                    (+ (aref da i) 0.5d0)
                 (incf cleanups))))
        (declare (type double-float v))
        (incf acc v)))
    (logand #xffffff (+ cleanups (round (* acc 100.0d0))))))

(defun r22-hof-lambdas (l1 l2 iv k)
  (declare (type list l1 l2)
           (type (simple-array fixnum (*)) iv)
           (type fixnum k))
  (let* ((m1 (mapcar (lambda (x) (declare (type fixnum x)) (+ x k)) l1))
         (m2 (mapcar (lambda (x y) (declare (type fixnum x y)) (+ x y)) m1 l2))
         (r1 (reduce (lambda (a b) (declare (type fixnum a b)) (logand #xffffff (+ a b))) iv))
         (f1 (find-if (lambda (x) (declare (type fixnum x)) (> x (+ 50 k))) m2))
         (e1 (if (every (lambda (x) (declare (type fixnum x)) (>= x 0)) m1) 1 0)))
    (logand #xffffff (+ (the fixnum r1) (the fixnum (or f1 0)) e1
                        (the fixnum (car m2))))))

(defun r22-mv-call-lambda (xa ya d1 d2)
  (declare (type (simple-array fixnum (*)) xa ya)
           (type (integer 1 97) d1 d2))
  (let ((acc 0) (n (length xa)))
    (declare (type fixnum acc n))
    (flet ((split2 (v)
             (declare (type fixnum v))
             (values (ash v -4) (logand v 15))))
      (dotimes (i n acc)
        (let ((x (aref xa i)) (y (aref ya i)))
          (declare (type fixnum x y))
          (let ((v1 (multiple-value-call
                        (lambda (q1 r1 q2 r2)
                          (declare (type fixnum q1 r1 q2 r2))
                          (+ q1 (* r1 3) q2 (* r2 5)))
                      (truncate x d1)
                      (truncate y d2)))
                (v2 (multiple-value-call
                        (lambda (a b c d)
                          (declare (type fixnum a b c d))
                          (+ a b c d))
                      (split2 x)
                      (split2 y))))
            (declare (type fixnum v1 v2))
            (setf acc (logand #xffffff (+ acc v1 v2)))))))))

(defun r22-complex-gaps (da c64a c128a)
  (declare (type (simple-array double-float (*)) da)
           (type (simple-array (complex single-float) (*)) c64a)
           (type (simple-array (complex double-float) (*)) c128a))
  (let ((acc #C(0.0d0 0.0d0)) (n (length c64a)))
    (declare (type (complex double-float) acc) (type fixnum n))
    (dotimes (i n)
      (let* ((d (aref da i))
             (z64 (aref c64a i))
             (z128 (aref c128a i))
             (c0 (complex d 0))
             (e64 (exp z64))
             (s64 (sin z64))
             (m64 (+ z64 (the (integer 1 16) (+ 1 (logand i 7)))))
             (lz (log z128))
             (cj (conjugate d)))
        (declare (type double-float d cj)
                 (type (complex single-float) z64 e64 s64 m64)
                 (type (complex double-float) z128 c0 lz))
        (setf acc (+ acc c0 lz cj
                     (complex (float (+ (realpart e64) (realpart s64) (realpart m64)) 1d0)
                              (float (+ (imagpart e64) (imagpart s64) (imagpart m64)) 1d0))))))
    (logand #xffffff (+ (round (* (realpart acc) 100.0d0))
                        (* 3 (round (* (imagpart acc) 100.0d0)))))))

(defun r22-array-meta-nd-make (mat fpv bcm u2m seed)
  (declare (type (simple-array double-float (* *)) mat)
           (type (vector double-float) fpv)
           (type (array base-char (* *)) bcm)
           (type (array (unsigned-byte 2) (* *)) u2m)
           (type fixnum seed))
  (let ((acc 0) (facc 0.0d0)
        (r (array-dimension mat 0))
        (c (array-dimension mat 1)))
    (declare (type fixnum acc r c) (type double-float facc))
    (dotimes (i r)
      (dotimes (j c)
        (let ((ch (aref bcm i j))
              (b2 (aref u2m i j)))
          (setf (aref u2m i j) (logand 3 (+ b2 1)))
          (setf acc (logand #xffffff (+ acc (char-code ch) b2
                                        (array-rank mat) (array-total-size mat)
                                        (fill-pointer fpv))))
          (incf facc (aref mat i j)))))
    (dotimes (k 32)
      (let ((a1 (make-array 4 :element-type 'double-float
                            :initial-contents (list 1.0d0 2.0d0 (+ 3.0d0 k) (+ 4.0d0 seed))))
            (a3 (make-array '(2 2 2) :element-type 'double-float :initial-element 0.5d0)))
        (declare (type (simple-array double-float (4)) a1)
                 (type (simple-array double-float (2 2 2)) a3))
        (incf facc (+ (aref a1 2) (aref a3 1 1 1)))))
    (logand #xffffff (+ acc (round (* facc 10.0d0))))))

(defstruct r22-raw-acc
  (fsum 0.0d0 :type double-float)
  (fmax -1.0d9 :type double-float)
  (usum 0 :type (unsigned-byte 64)))

(defun r22-struct-promo-blocked (st da ua n)
  (declare (type r22-raw-acc st)
           (type (simple-array double-float (*)) da)
           (type (simple-array (unsigned-byte 64) (*)) ua)
           (type (integer 0 1000000) n))
  (setf (r22-raw-acc-fsum st) 0.0d0
        (r22-raw-acc-fmax st) -1.0d9
        (r22-raw-acc-usum st) 0)
  (dotimes (i n)
    (let ((x (aref da i))
          (u (aref ua i)))
      (declare (type double-float x) (type (unsigned-byte 64) u))
      (setf (r22-raw-acc-fsum st) (+ (r22-raw-acc-fsum st) x)
            (r22-raw-acc-fmax st) (max (r22-raw-acc-fmax st) x)
            (r22-raw-acc-usum st)
            (logand #xffffffffffffffff (+ (r22-raw-acc-usum st) (* u 3) i)))))
  (logand #xffffff (+ (round (* (+ (r22-raw-acc-fsum st) (r22-raw-acc-fmax st)) 100.0d0))
                      (logand #xffffff (r22-raw-acc-usum st)))))

(defun r22-chacha16-kernel (state rounds)
  (declare (type (simple-array (unsigned-byte 32) (16)) state)
           (type (integer 1 1000) rounds))
  (macrolet ((rotl32 (x n)
               `(logand #xffffffff (logior (ash ,x ,n) (ash ,x ,(- n 32)))))
             (qr (a b c d)
               `(progn
                  (setf ,a (logand #xffffffff (+ ,a ,b)) ,d (rotl32 (logxor ,d ,a) 16))
                  (setf ,c (logand #xffffffff (+ ,c ,d)) ,b (rotl32 (logxor ,b ,c) 12))
                  (setf ,a (logand #xffffffff (+ ,a ,b)) ,d (rotl32 (logxor ,d ,a) 8))
                  (setf ,c (logand #xffffffff (+ ,c ,d)) ,b (rotl32 (logxor ,b ,c) 7)))))
    (let ((x0  (aref state 0))  (x1  (aref state 1))  (x2  (aref state 2))  (x3  (aref state 3))
          (x4  (aref state 4))  (x5  (aref state 5))  (x6  (aref state 6))  (x7  (aref state 7))
          (x8  (aref state 8))  (x9  (aref state 9))  (x10 (aref state 10)) (x11 (aref state 11))
          (x12 (aref state 12)) (x13 (aref state 13)) (x14 (aref state 14)) (x15 (aref state 15)))
      (declare (type (unsigned-byte 32) x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15))
      (dotimes (r rounds)
        (qr x0 x4 x8 x12) (qr x1 x5 x9 x13) (qr x2 x6 x10 x14) (qr x3 x7 x11 x15)
        (qr x0 x5 x10 x15) (qr x1 x6 x11 x12) (qr x2 x7 x8 x13) (qr x3 x4 x9 x14))
      (setf (aref state 0) (logand #xffffffff (+ (aref state 0) x0)))
      (logand #xffffff (logxor x0 x3 x5 x9 x12 x15)))))

(defun r22-nested-flet-outer-labels (da db)
  (declare (type (simple-array double-float (*)) da db))
  (let ((acc 0.0d0) (n (length da)))
    (declare (type double-float acc) (type fixnum n))
    (labels ((step-a (x y k)
               (declare (type double-float x y) (type fixnum k))
               (if (<= k 0)
                   (+ (* x 1.25d0) (* y 0.75d0))
                   (step-b (+ (* x 0.75d0) (* y 0.25d0))
                           (- (* y 0.75d0) (* x 0.25d0))
                           (1- k))))
             (step-b (x y k)
               (declare (type double-float x y) (type fixnum k))
               (flet ((mix (u v)
                        (declare (type double-float u v))
                        (step-a (+ u 0.125d0) (- v 0.125d0) (1- k))))
                 (if (<= k 0)
                     (- x y)
                     (mix x y)))))
      (dotimes (i n)
        (incf acc (the double-float (step-a (aref da i) (aref db i) 6)))))
    (logand #xffffff (round (* acc 100.0d0)))))

(let* ((a32 (make-array 256 :element-type '(signed-byte 32) :initial-element 0))
       (a8  (make-array 256 :element-type '(signed-byte 8) :initial-element 0))
       (m16 (make-array '(16 16) :element-type '(signed-byte 16) :initial-element 0))
       (da-elt (let ((v (make-array 256 :element-type 'double-float :initial-element 0.0d0)))
                 (dotimes (i 256 v) (setf (aref v i) (+ 0.5d0 (* i 0.01d0))))))
       (ua-elt (let ((v (make-array 256 :element-type '(unsigned-byte 8) :initial-element 0)))
                 (dotimes (i 256 v) (setf (aref v i) (logand i #xff)))))
       (ba-elt (let ((v (make-array 256 :element-type 'base-char :initial-element #\a)))
                 (dotimes (i 256 v) (setf (schar v i) (code-char (+ 97 (logand i 7)))))))
       (da-unit (let ((v (make-array 256 :element-type 'double-float :initial-element 0.5d0)))
                  (dotimes (i 256 v) (setf (aref v i) (+ 0.125d0 (* (logand i 63) 0.012d0))))))
       (ops-u8 (let ((v (make-array 256 :element-type '(unsigned-byte 8) :initial-element 0)))
                 (dotimes (i 256 v) (setf (aref v i) (logand i 7)))))
       (ua-64 (let ((v (make-array 256 :element-type '(unsigned-byte 64) :initial-element 0)))
                (dotimes (i 256 v) (setf (aref v i) (+ #x100000000 (* i 17))))))
       (l1-hof (loop for i below 96 collect (+ i 1)))
       (l2-hof (loop for i below 96 collect (* i 2)))
       (iv-hof (let ((v (make-array 96 :element-type 'fixnum :initial-element 0)))
                 (dotimes (i 96 v) (setf (aref v i) (+ i 3)))))
       (xa-mv (let ((v (make-array 256 :element-type 'fixnum :initial-element 0)))
                (dotimes (i 256 v) (setf (aref v i) (+ 100 (* i 13))))))
       (ya-mv (let ((v (make-array 256 :element-type 'fixnum :initial-element 0)))
                (dotimes (i 256 v) (setf (aref v i) (+ 200 (* i 19))))))
       (c64-arr (let ((v (make-array 128 :element-type '(complex single-float) :initial-element #C(0.0f0 0.0f0))))
                  (dotimes (i 128 v) (setf (aref v i) (complex (+ 0.25f0 (* (logand i 7) 0.05f0))
                                                               (+ 0.125f0 (* (logand i 3) 0.05f0)))))))
       (c128-arr (let ((v (make-array 128 :element-type '(complex double-float) :initial-element #C(1.0d0 0.0d0))))
                   (dotimes (i 128 v) (setf (aref v i) (complex (+ 1.25d0 (* (logand i 15) 0.1d0))
                                                                (+ 0.5d0 (* (logand i 7) 0.05d0)))))))
       (mat-f64 (make-array '(8 8) :element-type 'double-float :initial-element 1.25d0))
       (fpv-f64 (make-array 16 :element-type 'double-float :fill-pointer 8 :initial-element 0.5d0))
       (bcm-2d  (make-array '(8 8) :element-type 'base-char :initial-element #\a))
       (u2m-2d  (make-array '(8 8) :element-type '(unsigned-byte 2) :initial-element 1))
       (raw-st  (make-r22-raw-acc))
       (chacha  (let ((v (make-array 16 :element-type '(unsigned-byte 32) :initial-element 0)))
                  (dotimes (i 16 v) (setf (aref v i) (+ #x61707865 (* i #x01020304))))))
       (gvn-fns (map 'vector
                     (lambda (len)
                       (compile nil
                         `(lambda (v d idx)
                            (declare (type (simple-array fixnum (,len)) v)
                                     (type fixnum d idx))
                            (let ((x (aref v idx)))
                              (declare (type fixnum x))
                              (+ x (the fixnum (truncate idx d)))))))
                     (loop for len from 8 to 32 collect len)))
       (gvn-vecs (map 'vector
                      (lambda (len)
                        (let ((a (make-array len :element-type 'fixnum)))
                          (dotimes (i len a) (setf (aref a i) (+ (* i 7) 3)))))
                      (loop for len from 8 to 32 collect len)))
       (da-b    (let ((v (make-array 256 :element-type 'double-float :initial-element 0.25d0)))
                  (dotimes (i 256 v) (setf (aref v i) (+ 0.25d0 (* (logand i 31) 0.02d0)))))))

  ;; 1. GVN key collision (:check-array-axis vs :fx-sdiv-checked) [BUG]
  (row22 "comp22/gvn-key-collision-check-axis-vs-sdiv" 100
    (let ((acc 0))
      (declare (type fixnum acc))
      (dotimes (r 8 acc)
        (dotimes (j (length gvn-fns))
          (setf acc (logand #xffffff
                            (+ acc (the fixnum (funcall (svref gvn-fns j)
                                                        (svref gvn-vecs j)
                                                        (+ 2 (logand (+ r j s) 7))
                                                        (logand (+ r j s) 7))))))))))

  ;; 2. arr2-i16 row-major-aref unchecked store bug + signed arr1/arr2 aset [BUG]
  (row22 "comp22/arr2-i16-rma-unchecked-store-bug-and-signed-arr1-aset" 400
    (r22-signed-arr-writes a32 a8 m16 s))

  ;; 3. elt / (setf elt) on typed simple vectors
  (row22 "comp22/elt-and-setf-elt-on-typed-vectors" 400
    (dotimes (i 256) (setf (aref da-elt i) (+ 0.5d0 (* i 0.01d0)) (aref ua-elt i) (logand i #xff)))
    (r22-elt-typed da-elt ua-elt ba-elt s))

  ;; 4. guarded-math clobbers (the double-float (log/asin/acos/atanh x))
  (row22 "comp22/guarded-math-clobbers-the-float-log-asin-acos-atanh" 150
    (r22-guarded-math-the da-unit))

  ;; 5. case on fixnum/char returning constant fixnum typed as :top
  (row22 "comp22/case-const-fixnum-and-char-return-type-top" 200
    (r22-case-const-ret ops-u8 ba-elt))

  ;; 6. flet + catch mutated double-float/u64 cell heap-boxing
  (row22 "comp22/flet-labels-and-catch-mutated-var-heap-cell-boxing" 600
    (r22-local-catch-mutated-acc da-unit ua-64))

  ;; 7. unwind-protect hot loop closure allocation
  (row22 "comp22/unwind-protect-hot-loop-closure-alloc" 400
    (r22-uwp-hot-loop da-unit))

  ;; 8. mapcar lambda, 2-arg reduce lambda, find-if/every lambda closure alloc
  (row22 "comp22/mapcar-lambda-reduce-no-init-and-seq-if-closure-alloc" 300
    (r22-hof-lambdas l1-hof l2-hof iv-hof s))

  ;; 9. multiple-value-call with lambda and local flet allocating heap vectors
  (row22 "comp22/mv-call-lambda-and-local-fn-heap-vector-alloc" 400
    (r22-mv-call-lambda xa-mv ya-mv (+ 3 (logand s 7)) (+ 5 (logand s 7))))

  ;; 10. mixed complex ctor/arith, c64 exp/sin, c128 log, real conjugate
  (row22 "comp22/mixed-complex-ctor-arith-c64-transcend-and-c128-log" 150
    (r22-complex-gaps da-unit c64-arr c128-arr))

  ;; 11. array-dimension/total-size/rank/fill-pointer, arr2 char/u2, make-array ic/3d
  (row22 "comp22/array-dims-fill-pointer-arr2-char-u2-and-make-array-ic" 300
    (r22-array-meta-nd-make mat-f64 fpv-f64 bcm-2d u2m-2d s))

  ;; 12. raw struct slot promotion blocked by imadd/minmax/bounds-check
  (row22 "comp22/raw-struct-slot-promo-blocked-by-imadd-minmax-bounds" 600
    (r22-struct-promo-blocked raw-st da-unit ua-64 256))

  ;; 13. 16-live unboxed i64 ChaCha20 kernel regalloc spills
  (row22 "comp22/i64-regalloc-16live-array-kernel-wasted-ct-regs" 400
    (setf (aref chacha 0) (logand #xffffffff (+ #x61707865 s)))
    (r22-chacha16-kernel chacha 10))

  ;; 14. nested flet calling outer labels deoptimizes entire labels group
  (row22 "comp22/nested-flet-deopts-outer-labels-to-closures" 300
    (r22-nested-flet-outer-labels da-unit da-b)))

;;; ============================================================================
;;; 2. GC22 — Runtime, GC, Trampolines, OS & Apply (8 rows)
;;; ============================================================================

(defun r22-churn (mb)
  (let ((acc 0) (n (* mb 64)))
    (dotimes (i n acc)
      (let ((v (make-array 2048 :element-type '(unsigned-byte 64) :initial-element i)))
        (incf acc (aref v 0))))))

(defun r22-widen-cooling-bug (s)
  (let ((xs (make-array 8192 :initial-element 0))
        (ss (make-array 4096 :initial-element nil)))
    (r22-churn 20)
    (dotimes (i 8192) (setf (svref xs i) 1))
    (r22-churn 20)
    (dotimes (i 8192) (setf (svref xs i) 2))
    (dotimes (i 4096) (setf (svref ss i) (copy-seq "aaaaaaaaaaaaaaaa")))
    (r22-churn 20)
    (dotimes (i 4096)
      (setf (svref xs i) (svref ss i))
      (setf (svref xs (+ i 4096)) (svref ss i)))
    (dotimes (k 8) (r22-churn 20))
    (let ((acc s) (alpha (code-char #x03B1)))
      (dotimes (i 256)
        (let ((st (svref ss i)))
          (setf (char st 0) alpha)
          (incf acc (+ (if (eq (svref xs i) st) 1 0)
                       (char-code (char (svref xs i) 0))))))
      (logand #xffffff acc))))

(declaim (notinline r22-add10))
(defun r22-add10 (a b c d e f g h i j) (+ a b c d e f g h i j))

(let* ((uts6 (vector (encode-universal-time 15 30 12 15 1 2025 0)
                     (encode-universal-time 15 30 12 15 3 2025 0)
                     (encode-universal-time 15 30 12 15 5 2025 0)
                     (encode-universal-time 15 30 12 15 7 2025 0)
                     (encode-universal-time 15 30 12 15 9 2025 0)
                     (encode-universal-time 15 30 12 15 11 2025 0)))
       (big-f64 (let ((a (make-array (* 3 1024 1024) :element-type 'double-float :initial-element 1.0d0)))
                  (dotimes (k 80 a)
                    (let ((tmp (make-array 4096 :element-type '(unsigned-byte 64) :initial-element k)))
                      (setf (aref a 0) (float (aref tmp 0) 1.0d0))))))
       (old-strs (let ((v (make-array 1024)))
                   (dotimes (i 1024) (setf (svref v i) (copy-seq "hello-world-old-base-string-2026")))
                   (let ((g 0))
                     (dotimes (k 1200)
                       (let ((tmp (make-array 2048 :element-type '(unsigned-byte 64) :initial-element k)))
                         (incf g (aref tmp 0)))))
                   (setq *adv-sink* v)
                   v))
       (old-str-epoch 0)
       (big-sv (let ((sv (make-array (* 3 1024 1024) :initial-element 0)))
                 (dotimes (i (length sv)) (setf (svref sv i) (logand i 255)))
                 (let ((g 0))
                   (dotimes (k 400)
                     (let ((tmp (make-array 2048 :element-type '(unsigned-byte 64) :initial-element k)))
                       (incf g (aref tmp 0)))))
                 (setq *adv-sink* sv)
                 sv))
       (tail3 (list 8 9 10)))

  ;; 15. widen old base-string after cooling dirty page corruption [CRITICAL BUG]
  (row22 "gc22/widen-old-bstring-after-cooling-dirty-page-corruption" 1
    (r22-widen-cooling-bug s))

  ;; 16. get-internal-run-time getrusage syscall overhead
  (row22 "gc22/get-internal-run-time-getrusage-syscall" 400
    (let ((acc s))
      (dotimes (j 50)
        (when (>= (get-internal-run-time) 0)
          (incf acc 1)))
      (logand #xffffff acc)))

  ;; 17. decode/encode-universal-time 6 months thrashing 4-slot TZ cache
  (row22 "gc22/decode-encode-universal-time-6months-tz-cache-thrash" 300
    (let ((acc 0))
      (dotimes (j 6)
        (let ((u (+ (svref uts6 j) (* s 17))))
          (multiple-value-bind (sec min hr day mo yr dow) (decode-universal-time u)
            (let ((e (encode-universal-time sec min hr day mo yr)))
              (incf acc (+ dow (logand #xffff e)))))))
      (logand #xffffff acc)))

  ;; 18. get-internal-real-time trampoline overhead
  (row22 "gc22/get-internal-real-time-trampoline-overhead" 600
    (let ((acc s))
      (dotimes (j 50)
        (when (>= (get-internal-real-time) 0)
          (incf acc 1)))
      (logand #xffffff acc)))

  ;; 19. 24MB old-gen raw double-float mutation past 1024-page grace cap
  (row22 "gc22/old-24mb-raw-f64-mutation-past-1024-grace-cap" 6
    (let ((len (length big-f64)) (sum 0.0d0) (g 0))
      (declare (type (simple-array double-float (*)) big-f64) (fixnum len g))
      (do ((i 0 (+ i 2048))) ((>= i len))
        (let ((v (+ (aref big-f64 i) 0.25d0)))
          (setf (aref big-f64 i) v)
          (incf sum v)))
      (dotimes (j 260)
        (let ((v (make-array 2048 :element-type '(unsigned-byte 64) :initial-element j)))
          (incf g (logand #xff (aref v 0)))))
      (logand #xffffff (+ g (truncate sum) s))))

  ;; 20. widen old-gen base-string with 128KB live nursery forcing premature minor GC
  (defbench "gc22/widen-old-bstring-with-128kb-live-nursery-premature-promo"
    (let ((base (* (mod old-str-epoch 4) 256))
          (digest 0))
      (incf old-str-epoch)
      (repeat22 256
        (let* ((s (logand k 63))
               (tmp (make-array 16384 :element-type '(unsigned-byte 64) :initial-element s))
               (st (svref old-strs (+ base k))))
          (setf (char st 0) (code-char #x03B1))
          (setf digest (logand #xffffff (+ (* 33 digest)
                                           (logand #xffffff (+ (aref tmp 0) (aref tmp 16383) (char-code (char st 0)))))))))
      digest))

  ;; 21. 24MB old-gen simple-vector with sparse nursery ptrs (1 per 16KB page)
  (row22 "gc22/old-24mb-sv-sparse-nursery-ptrs-16kb-card-scan" 4
    (let ((len (length big-sv)) (acc 0))
      (do ((i 0 (+ i 2048))) ((>= i len))
        (let ((c (cons (+ s i) i)))
          (setf (svref big-sv i) c)
          (incf acc (logand #xff (car c)))))
      (dotimes (j 320)
        (let ((v (make-array 2048 :element-type '(unsigned-byte 64) :initial-element j)))
          (incf acc (logand #xff (aref v 0)))))
      (logand #xffffff acc)))

  ;; 22. apply with 7 leading args + tail list (rest list + vec alloc trampoline)
  (row22 "gc22/apply-7leading-args-rest-list-and-vec-trampoline" 1500
    (let ((acc 0) (f #'r22-add10))
      (dotimes (j 50)
        (incf acc (apply f s (+ j 1) (+ j 2) (+ j 3) (+ j 4) (+ j 5) (+ j 6) tail3)))
      (logand #xffffff acc))))

;;; ============================================================================
;;; 3. NUM22 — Numbers, Ratios, Complex, Math, Bitwise & Bignums (18 rows)
;;; ============================================================================

(let* ((sf-vec (coerce (loop for i below 64 collect (float (+ 1.25d0 (* i 0.03125d0)) 1f0)) 'vector))
       (df-vec (coerce (loop for i below 64 collect (+ 1.25d0 (* i 0.03125d0))) 'vector))
       (neg-sf-vec (coerce (loop for i below 64 collect (float (- (+ 1.25d0 (* i 0.03d0))) 1f0)) 'vector))
       (neg-df-vec (coerce (loop for i below 64 collect (- (+ 1.25d0 (* i 0.03d0)))) 'vector))
       (fx-vec (coerce (loop for i below 64 collect (+ i 1000)) 'vector))
       (rat-vec (coerce (loop for i below 64 collect (/ (+ i 3) (+ (logand i 7) 5))) 'vector))
       (big-rat-a (/ (+ (ash 1 50) 17) (+ (ash 1 50) 29)))
       (big-rat-b (/ (+ (ash 1 50) 31) (+ (ash 1 50) 43)))
       (df-list (loop for i from 1 to 32 collect (+ 1.5d0 (* i 0.25d0))))
       (sf-list (loop for i from 1 to 32 collect (float (+ 1.5d0 (* i 0.25d0)) 1f0)))
       (rat-list (loop for i from 1 to 16 collect (/ (+ i 1) (+ i 3))))
       (bn-2a (+ (ash #x123456789abcdef 64) #x1122334455667788))
       (bn-2b (+ (ash #x998877665544332 64) #x8877665544332211))
       (bn-4a (+ (ash bn-2a 128) bn-2b))
       (bn-4b (+ (ash bn-2b 128) bn-2a))
       (bn-16a (+ (ash bn-4a 768) (ash bn-4b 512) (ash bn-4a 256) bn-4b))
       (bn-16b (+ (ash bn-4b 768) (ash bn-4a 512) (ash bn-4b 256) bn-4a))
       (bn-64a (+ (ash bn-16a 3072) (ash bn-16b 2048) (ash bn-16a 1024) bn-16b))
       (bn-16-vec (coerce (loop for i below 64 collect (+ bn-16a (* i 13))) 'vector))
       (bn64a-vec (coerce (loop for i below 64 collect (+ bn-64a (* i 17))) 'vector))
       (bn64hi-vec (coerce (loop for i below 64 collect (ash (+ 1 (logand i 3)) 4092)) 'vector))
       (bn64lo-vec (coerce (loop for i below 64 collect (+ (ash (+ 1 (logand i 3)) 4092) (* i 8))) 'vector))
       (neg-bn64-vec (coerce (loop for i below 64 collect (- (+ bn-64a (* i 17)))) 'vector))
       (neg-p2-vec (coerce (loop for i below 64 collect (- (ash 1 (+ 4032 i)))) 'vector)))

  ;; 23. 1-arg (float x) on unknown double-float Tier-2 silent corruption [BUG]
  (row22 "num22/float-1arg-dfloat-tier2-corruption-bug" 12000
    (let* ((c (float (svref df-vec s)))
           (sm (+ 1000.0d0 c)))
      (truncate (* sm 100.0d0))))

  ;; 24. 2-arg (float-sign dfloat sfloat) Tier-2 silent corruption [BUG]
  (row22 "num22/float-sign-2arg-df-sf-tier2-corruption-bug" 12000
    (let* ((x (locally (declare (notinline float-sign))
                (float-sign (svref neg-df-vec s) 2.5f0)))
           (y (+ 1000.0d0 x)))
      (truncate (* y 10.0d0))))

  ;; 25. float-precision single-float runtime typep compiler macro cliff
  (row22 "num22/float-precision-sfloat-runtime-typep-cm" 8000
    (let ((f (if (evenp k) (svref sf-vec s) (svref df-vec s))))
      (+ (float-precision (svref sf-vec s))
         (* 3 (float-precision f))
         (* 5 (float-digits f))
         (* 7 (float-radix f)))))

  ;; 26. mixed add/sub on double-float, single-float, fixnum
  (row22 "num22/mixed-add-sub-dfloat-sfloat-fixnum" 4000
    (let* ((df (svref df-vec s)) (sf (svref sf-vec s)) (fx (svref fx-vec s))
           (a (+ df fx)) (b (- fx df)) (c (+ df sf))
           (e (- sf fx)) (f (+ fx sf)) (g (- df sf)))
      (truncate (+ a b c e f g))))

  ;; 27. multi-arg min/max 4..6 args &rest consing
  (row22 "num22/multi-arg-min-max-4to6-rest-consing" 6000
    (let ((m1 (min s (+ s 3) (+ s 1) (+ s 5) (+ s 2) (+ s 4)))
          (m2 (max (svref df-vec s) 1.5d0 2.0d0 1.8d0 2.2d0 1.9d0))
          (m3 (min (svref rat-vec s) 1/2 3/4 2/3 5/6)))
      (+ m1 (fdigest22 m2) (numerator m3))))

  ;; 28. 64-limb bignum integer-length (pos, neg, neg-power-of-2)
  (row22 "num22/bignum-64limb-integer-length-pos-neg-pow2" 10000
    (+ (integer-length (svref bn64a-vec s))
       (* 3 (integer-length (svref neg-bn64-vec s)))
       (* 5 (integer-length (svref neg-p2-vec s)))))

  ;; 29. mixed mul/div on double-float, single-float, fixnum
  (row22 "num22/mixed-mul-div-dfloat-sfloat-fixnum" 4000
    (let* ((df (svref df-vec s)) (sf (svref sf-vec s)) (fx (svref fx-vec s))
           (a (* df sf)) (b (/ df fx)) (c (/ df sf))
           (e (/ sf fx)) (f (/ fx sf)))
      (fdigest22 (+ a b c e f))))

  ;; 30. single-float unary abs, negate, 1+, 1-
  (row22 "num22/sfloat-unary-abs-negate-1plus-1minus" 8000
    (let* ((sf (svref neg-sf-vec s))
           (a (abs sf)) (b (- sf)) (c (1+ sf)) (e (1- sf)))
      (truncate (+ a (* 3.0f0 b) (* 5.0f0 c) (* 7.0f0 e)))))

  ;; 31. multi-arg / (3..4 args) &rest consing
  (row22 "num22/multi-arg-div-3to4-rest-consing" 3000
    (let ((q1 (/ (svref df-vec s) 1.5d0 2.0d0 0.5d0))
          (q2 (/ (svref sf-vec s) 1.5f0 2.0f0 0.5f0))
          (q3 (/ (svref fx-vec s) 3 5 7))
          (q4 (/ (svref rat-vec s) 2/3 5/7)))
      (+ (fdigest22 q1) (fdigest22 q2) (numerator q3) (fold22 (numerator q4)))))

  ;; 32. apply */, -, / on single-float & ratio lists
  (row22 "num22/apply-mul-sub-div-sfloat-ratio-lists" 1000
    (let ((a (apply #'* (nthcdr 20 sf-list)))
          (b (apply #'- sf-list))
          (c (apply #'* (nthcdr 10 rat-list)))
          (e (apply #'- rat-list))
          (f (apply #'/ (nthcdr 12 rat-list))))
      (+ (fdigest22 a) (fdigest22 b)
         (fold22 (numerator c)) (fold22 (numerator e)) (fold22 (numerator f)))))

  ;; 33. unary reciprocal (/ x) on mixed df/sf/fx/ratio
  (row22 "num22/unary-reciprocal-mixed-df-sf-fx-ratio" 6000
    (let* ((r1 (/ (svref df-vec s)))
           (r2 (/ (svref sf-vec s)))
           (r3 (/ (svref fx-vec s)))
           (r4 (/ (svref rat-vec s))))
      (+ (fdigest22 r1) (fdigest22 r2) (denominator r3) (numerator r4))))

  ;; 34. 64-limb bignum logbitp pos & neg dynamic index
  (row22 "num22/bignum-64limb-logbitp-pos-neg-dyn-index" 12000
    (let ((idx (+ 2000 (logand k 1023)))
          (a (svref bn64a-vec s))
          (na (svref neg-bn64-vec s)))
      (+ (if (logbitp idx a) 1 0)
         (if (logbitp idx na) 2 0))))

  ;; 35. multi-arg 3..4 comparisons on ratios & mixed floats
  (row22 "num22/multi-arg-3to4-cmp-ratios-and-mixed-floats" 5000
    (let* ((j (logand k 31))
           (r1 (/ (+ j 1) 100)) (r2 (/ (+ j 2) 100))
           (r3 (/ (+ j 3) 100)) (r4 (/ (+ j 4) 100))
           (df (svref df-vec j)) (sf (svref sf-vec (+ j 1))) (fx (+ j 10)))
      (+ (if (< r1 r2 r3 r4) 1 0)
         (if (<= r1 r2 r3 r4) 2 0)
         (if (= r1 r1 r1 r1) 4 0)
         (if (< 0.0d0 df sf fx) 8 0))))

  ;; 36. mixed bignum + float add/sub/mul/div
  (row22 "num22/mixed-bignum-float-arith-add-sub-mul-div" 3000
    (let* ((bn (svref bn-16-vec s)) (df (svref df-vec s)) (sf (svref sf-vec s))
           (a (+ bn df)) (b (- df bn)) (c (* bn df)) (e (/ bn df))
           (f (+ (+ bn-2a s) sf)) (g (* (+ bn-2a s) sf)))
      (+ (fdigest22 a) (fdigest22 b) (fdigest22 c) (fdigest22 e) (fdigest22 f) (fdigest22 g))))

  ;; 37. apply *, -, /, < on double-float list
  (row22 "num22/apply-mul-sub-div-lt-dfloat-list" 1200
    (let ((a (apply #'* df-list))
          (b (apply #'- df-list))
          (c (apply #'/ (nthcdr 24 df-list)))
          (lt (if (apply #'< df-list) 1 0)))
      (+ (fdigest22 a) (fdigest22 b) (fdigest22 c) lt)))

  ;; 38. 64-limb positive bignum logtest u32 Lisp loop
  (row22 "num22/bignum-64limb-pos-logtest-u32-lisp-loop" 10000
    (let ((hi (svref bn64hi-vec s))
          (lo (svref bn64lo-vec s)))
      (+ (if (logtest hi lo) 1 0)
         (if (logtest hi bn-4b) 2 0))))

  ;; 39. large fixnum ratio (> 2^30) add/sub/mul/div
  (row22 "num22/large-fixnum-ratio-gt2p30-add-sub-mul-div" 1500
    (let* ((a (+ big-rat-a s))
           (b (- big-rat-b s))
           (p1 (+ a b)) (p2 (- a b)) (p3 (* a b)) (p4 (/ a b)))
      (+ (fold22 (numerator p1)) (fold22 (numerator p2))
         (fold22 (numerator p3)) (fold22 (numerator p4)))))

  ;; 40. small fixnum ratio arith col-alloc-raw
  (row22 "num22/small-fixnum-ratio-arith-col-alloc-raw" 6000
    (let* ((a (svref rat-vec s))
           (b (svref rat-vec (logand (+ s 17) 63)))
           (p1 (+ a b)) (p2 (- a b)) (p3 (* a b)) (p4 (/ a b)))
      (+ (numerator p1) (numerator p2) (numerator p3) (numerator p4)))))

;;; ============================================================================
;;; 4. ARR22 & STR22 — Arrays, Strings & Characters (13 rows)
;;; ============================================================================

(let* ((narrow5-arrs (vector (make-array '(2 2 2 2 2) :element-type '(unsigned-byte 7) :initial-element 0)
                             (make-array '(2 2 2 2 2) :element-type '(unsigned-byte 15) :initial-element 0)))
       (d3-base (make-array 256 :element-type '(unsigned-byte 32) :initial-element 0))
       (d3-l1   (make-array 192 :element-type '(unsigned-byte 32) :displaced-to d3-base :displaced-index-offset 8))
       (d3-l2   (make-array 128 :element-type '(unsigned-byte 32) :displaced-to d3-l1 :displaced-index-offset 8))
       (d3-l3   (make-array 64  :element-type '(unsigned-byte 32) :displaced-to d3-l2 :displaced-index-offset 8 :fill-pointer 0))
       (uaet-specs (vector 'extended-char '(and (complex single-float) number)
                           '(and (integer 0 255) (not (eql 0)))
                           '(and character (not base-char))))
       (ch-grow (make-array 64 :element-type 'character :adjustable t :initial-element #\a))
       (p-f64 (make-array 512 :element-type 'double-float :initial-element 1.5d0))
       (p-u16 (make-array 512 :element-type '(unsigned-byte 16) :initial-element 7))
       (dl1-f (make-array 256 :element-type 'double-float :displaced-to p-f64 :displaced-index-offset 16))
       (dl2-f (make-array 128 :element-type 'double-float :displaced-to dl1-f :displaced-index-offset 16))
       (dl3-f (make-array '(4 4 4) :element-type 'double-float :displaced-to dl2-f :displaced-index-offset 8))
       (dl1-u (make-array 256 :element-type '(unsigned-byte 16) :displaced-to p-u16 :displaced-index-offset 16))
       (dl2-u (make-array 128 :element-type '(unsigned-byte 16) :displaced-to dl1-u :displaced-index-offset 16))
       (dl3-u (make-array '(2 4 4 2) :element-type '(unsigned-byte 16) :displaced-to dl2-u :displaced-index-offset 8))
       (v-f32 (make-array 64 :element-type 'single-float :adjustable t :fill-pointer 0))
       (v-s8  (make-array 64 :element-type '(signed-byte 8) :adjustable t :fill-pointer 0))
       (v-s16 (make-array 64 :element-type '(signed-byte 16) :adjustable t :fill-pointer 0))
       (v-c64 (make-array 64 :element-type '(complex single-float) :adjustable t :fill-pointer 0))
       (v-ch  (make-array 64 :element-type 'character :adjustable t :fill-pointer 0))
       (v-bt  (make-array 64 :element-type 'bit :adjustable t :fill-pointer 0))
       (hof-ch22 (vector #'char= #'char< #'char<= #'char> #'char>= #'char-equal #'char-lessp #'char-greaterp))
       (gchars2 (vector (code-char #x03b1) (code-char #x03b2)))
       (glist10 (loop for i below 10 collect (code-char (+ #x03b1 i))))
       (glist16 (loop for i below 16 collect (code-char (+ #x03b1 i))))
       (adj-w   (make-array 12 :element-type 'character :adjustable t :fill-pointer 5 :initial-contents "token1234567"))
       (bg-w    (make-array 24 :element-type 'character :initial-contents "xxxxtokenyyyyTOKENzzzz!!"))
       (disp-w  (make-array 5  :element-type 'character :displaced-to bg-w :displaced-index-offset 4))
       (disp-w2 (make-array 5  :element-type 'character :displaced-to bg-w :displaced-index-offset 13))
       (hex17    "123456789abcdef01")
       (hex17-ws "   123456789abcdef01   ")
       (b-lat1 (concatenate 'string (string (code-char #x00e9))
                            (make-string 256 :element-type 'base-char :initial-element #\a) "z"))
       (bw-w   (let ((st (make-string 258 :element-type 'character :initial-element #\A)))
                 (setf (char st 0) (code-char #x00c9) (char st 257) #\Z) st)))

  ;; 41. adjust-array 2D stale constant dims crash/corrupt [CRITICAL BUG]
  (row22 "arr22/adjust-array-2d-3d-stale-const-dims-corrupt-bug" 400
    (let ((m (make-array '(4 4) :element-type 'double-float :adjustable t :initial-element 1.0d0))
          (b (make-array '(4 4) :element-type 'bit :adjustable t :initial-element 1)))
      (adjust-array m '(4 8) :initial-element 2.0d0)
      (adjust-array b '(4 8) :initial-element 0)
      (let ((r (+ (truncate (aref m 1 0))
                  (* 10 (truncate (aref m 1 5)))
                  (* 100 (bit b 1 0))
                  (* 1000 (bit b 1 5)))))
        (adjust-array m '(4 4))
        (adjust-array b '(4 4))
        (logand #xffffff (+ r (logand s 7))))))

  ;; 42. 5D narrow u7/u15 (setf aref) infinite loop [CRITICAL BUG]
  (row22 "arr22/setf-aref-5d-6d-narrow-u7-u15-infinite-loop-bug" 400
    (let ((a5-u7  (svref narrow5-arrs 0))
          (a5-u15 (svref narrow5-arrs 1))
          (sum 0))
      (dotimes (i 2)
        (dotimes (j 2)
          (setf (aref a5-u7  i j 0 1 0) (logand (+ (* i 10) j s 1) #x7f)
                (aref a5-u15 i j 1 0 1) (logand (+ (* i 100) (* j 10) s 7) #x7fff))
          (incf sum (+ (aref a5-u7 i j 0 1 0) (aref a5-u15 i j 1 0 1)))))
      (logand #xffffff sum)))

  ;; 43. vector-push / vector-pop 3-level displaced
  (row22 "arr22/vector-push-pop-3level-displaced" 800
    (setf (fill-pointer d3-l3) 0)
    (dotimes (i 32) (vector-push (+ i s) d3-l3))
    (let ((sum 0))
      (dotimes (i 32) (incf sum (vector-pop d3-l3)))
      (logand #xffffff sum)))

  ;; 44. upgraded-array-element-type compound extended-char & (and ... (not ...))
  (row22 "arr22/uaet-compound-extended-char-and-not-subtypep" 600
    (let* ((spec (svref uaet-specs (logand s 3)))
           (u (upgraded-array-element-type spec)))
      (if (subtypep spec u) 1 0)))

  ;; 45. adjust-array grow 4K character array with :initial-element scalar loop
  (row22 "arr22/adjust-array-grow-char-4k-ie-scalar-loop" 400
    (let ((c (code-char (+ 65 (mod s 26)))))
      (adjust-array ch-grow 4096 :initial-element c)
      (let ((r (char-code (aref ch-grow 4000))))
        (adjust-array ch-grow 64)
        (logand #xffffff r))))

  ;; 46. 3D/4D aref & (setf aref) 3-level displaced
  (row22 "arr22/aref-setf-aref-3d-4d-3level-displaced" 600
    (let ((sum 0))
      (dotimes (i 16)
        (let ((a (logand i 3)) (b (logand (ash i -2) 3)) (c (logand (+ i s) 3)))
          (setf (aref dl3-f a b c) (float (+ i s) 1d0)
                (aref dl3-u (logand a 1) b c (logand i 1)) (+ i s))
          (incf sum (+ (truncate (aref dl3-f a b c))
                       (aref dl3-u (logand a 1) b c (logand i 1))))))
      (logand #xffffff sum)))

  ;; 47. 3-arg vector-push-extend on f32/s8/s16/c64/char/bit
  (row22 "arr22/vpe-3arg-extension-f32-s8-s16-c64-char-bit" 500
    (setf (fill-pointer v-f32) 0 (fill-pointer v-s8) 0 (fill-pointer v-s16) 0
          (fill-pointer v-c64) 0 (fill-pointer v-ch) 0 (fill-pointer v-bt) 0)
    (let ((ch (code-char (+ 65 (mod s 26)))))
      (dotimes (i 32)
        (vector-push-extend (float i 1f0) v-f32 16)
        (vector-push-extend (- i 16) v-s8 16)
        (vector-push-extend (- (* i 10) 100) v-s16 16)
        (vector-push-extend (complex (float i 1f0) 1.0f0) v-c64 16)
        (vector-push-extend ch v-ch 16)
        (vector-push-extend (logand i 1) v-bt 16))
      (logand #xffffff (+ (truncate (aref v-f32 31)) (aref v-s8 31) (aref v-s16 31)
                          (truncate (realpart (aref v-c64 31))) (char-code (aref v-ch 31)) (aref v-bt 31)))))

  ;; 48. HOF 3..5-arg char comparisons
  (row22 "str22/char-cmp-hof-3to5-args" 4000
    (let ((c (code-char (+ 97 (logand s 3))))
          (f-ceq (svref hof-ch22 0)) (f-clt (svref hof-ch22 1))
          (f-cle (svref hof-ch22 2)) (f-cgt (svref hof-ch22 3))
          (f-cge (svref hof-ch22 4)) (f-cieq (svref hof-ch22 5))
          (f-cilt (svref hof-ch22 6)) (f-cigt (svref hof-ch22 7)))
      (+ (if (funcall f-ceq c c c c) 1 0)
         (if (funcall f-clt #\a #\b #\c #\d #\e) 2 0)
         (if (funcall f-cle #\a #\b #\b #\c #\d) 4 0)
         (if (funcall f-cgt #\z #\y #\x #\w) 8 0)
         (if (funcall f-cge #\z #\y #\y #\x #\w) 16 0)
         (if (funcall f-cieq #\a #\A #\a #\A) 32 0)
         (if (funcall f-cilt #\a #\B #\c #\D #\e) 64 0)
         (if (funcall f-cigt #\z #\Y #\x #\W) 128 0))))

  ;; 49. 1-arg direct char comparisons slow path
  (row22 "str22/char-cmp-1arg-direct-slow-path" 8000
    (let ((c0 (svref gchars2 (logand s 1))))
      (+ (if (char= c0) 1 0)
         (if (char< c0) 2 0)
         (if (char/= c0) 4 0)
         (if (char-equal c0) 8 0)
         (if (char-not-equal c0) 16 0))))

  ;; 50. apply #'char/= / #'char-not-equal on non-ASCII Greek lists
  (row22 "str22/apply-char-neq-nonascii-greek-list-o-n2" 2000
    (+ (if (apply #'char/= glist10) 1 0)
       (if (apply #'char-not-equal glist10) 2 0)
       (if (apply #'char/= glist16) 4 0)
       (if (apply #'char-not-equal glist16) 8 0)
       (logand s 0)))

  ;; 51. string-cmp adjustable/displaced wide string vs short literal
  (row22 "str22/string-cmp-wide-adj-disp-short-literal" 4000
    (+ (if (string= adj-w "token") 1 0)
       (if (string= disp-w "token") 2 0)
       (if (string-equal disp-w2 "token") 4 0)
       (if (string< disp-w "toz") 8 0)
       (if (string-lessp disp-w2 "TOZ") 16 0)
       (logand s 0)))

  ;; 52. parse-integer 17-hex-digit fallback to checked loop
  (row22 "str22/parse-integer-17hex-fallback-to-checked" 3000
    (multiple-value-bind (v1 p1) (parse-integer hex17 :radix 16)
      (multiple-value-bind (v2 p2) (parse-integer hex17-ws :radix 16)
        (logand #xffffff (+ (logand #xffff v1) p1 (logand #xffff v2) p2 (logand s 0))))))

  ;; 53. base-vs-wide CI string-cmp with leading Latin-1 char
  (row22 "str22/string-cmp-base-wide-ci-leading-nonascii" 1500
    (+ (if (string-equal b-lat1 bw-w) 1 0)
       (if (string-lessp b-lat1 bw-w) 2 0)
       (if (string-not-equal b-lat1 bw-w) 4 0)
       (logand s 0))))

;;; ============================================================================
;;; 5. SEQ22 & LIST22 — Sequences & Lists (15 rows)
;;; ============================================================================

(let* ((lst256 (loop for i below 256 collect (mod i 16)))
       (bstr256 (make-array 256 :element-type 'base-char
                  :initial-contents (loop for i below 256 collect (code-char (+ (if (evenp i) 65 97) (mod i 16))))))
       (f64-256 (make-array 256 :element-type 'double-float
                  :initial-contents (loop for i below 256 collect (float (mod i 16) 1d0))))
       (s32-256 (make-array 256 :element-type '(signed-byte 32)
                  :initial-contents (loop for i below 256 collect (mod i 8))))
       (sv-strs (coerce (loop for i below 128 collect (format nil "k~D" (mod i 16))) 'simple-vector))
       (sv-pairs (coerce (loop for i below 128 collect (cons (mod i 16) i)) 'simple-vector))
       (f64-dup (make-array 256 :element-type 'double-float
                  :initial-contents (loop for i below 256 collect (float (mod i 32) 1d0))))
       (bstr-ci (make-array 256 :element-type 'base-char
                  :initial-contents (loop for i below 256 collect (code-char (+ (if (evenp i) 65 97) (mod i 26))))))
       (bv-base (let ((v (make-array 300 :element-type 'bit :initial-element 0)))
                  (dotimes (i 300 v) (setf (sbit v i) (logand i 1)))))
       (disp-bv (make-array 256 :element-type 'bit :displaced-to bv-base :displaced-index-offset 13))
       (wstr-128 (let ((v (make-array 128 :element-type 'character :initial-element #\a))
                       (lo (code-char #x03b1)) (hi (code-char #x0391)))
                   (dotimes (i 128 v)
                     (setf (char v i)
                           (cond ((= (mod i 16) 0) lo)
                                 ((= (mod i 16) 8) hi)
                                 (t (code-char (+ (if (evenp i) 65 97) (mod i 15)))))))))
       (bstr192 (make-array 192 :element-type 'base-char
                  :initial-contents (loop for i below 192 collect (code-char (+ 97 (mod i 8))))))
       (bv192 (let ((v (make-array 192 :element-type 'bit :initial-element 0)))
                (dotimes (i 192 v) (setf (sbit v i) (if (zerop (mod i 4)) 1 0)))))
       (wstr-sub (make-array 128 :element-type 'character
                   :initial-contents (loop for i below 128
                                           collect (if (zerop (mod i 8)) (code-char #x03b1) (code-char (+ 97 (mod i 26)))))))
       (lst192 (loop for i below 192 collect (float (mod i 16) 1d0)))
       (bstr-f (let ((v (make-array 256 :element-type 'base-char :initial-element #\a))) (setf (char v 240) #\z) v))
       (f64-f (let ((v (make-array 256 :element-type 'double-float :initial-element 0.0d0))) (setf (aref v 230) 3.5d0) v))
       (bv-f (let ((v (make-array 256 :element-type 'bit :initial-element 0))) (setf (sbit v 220) 1) v))
       (s32-f (make-array 256 :element-type '(signed-byte 32) :initial-contents (loop for i below 256 collect (- i 100))))
       (lst-f (loop for i below 256 collect i))
       (u8-txt (make-array 256 :element-type '(unsigned-byte 8) :initial-contents (loop for i below 256 collect (mod (* i 7) 251))))
       (u8-pat (subseq u8-txt 210 218))
       (f64-txt (make-array 256 :element-type 'double-float :initial-contents (loop for i below 256 collect (float (mod (* i 11) 97) 1d0))))
       (f64-pat (subseq f64-txt 200 208))
       (s32-ma (make-array 256 :element-type '(signed-byte 32) :initial-contents (loop for i below 256 collect (- i 128))))
       (s32-mb (let ((v (make-array 256 :element-type '(signed-byte 32) :initial-contents (loop for i below 256 collect (- 128 i)))))
                 (setf (aref v 230) 999) v))
       (bstr-m (make-array 200 :element-type 'base-char :initial-contents (loop for i below 200 collect (code-char (+ 97 (mod i 26))))))
       (wstr-m (let ((v (make-array 200 :element-type 'character :initial-contents bstr-m))) (setf (char v 12) (code-char #x03b1)) v))
       (char-lst-m (let ((l (coerce bstr-m 'list))) (setf (nth 180 l) #\Z) l))
       (sv-sorted-strs (coerce (loop for i below 128 collect (format nil "s~3,'0D" i)) 'simple-vector))
       (rev-str-list (loop for i from 127 downto 0 collect (format nil "s~3,'0D" i)))
       (s32-stab (make-array 128 :element-type '(signed-byte 32)
                   :initial-contents (loop for i below 128 collect (+ (* i 16) (mod (- 127 i) 16)))))
       (bstr-uns (make-array 128 :element-type 'base-char
                   :initial-contents (loop for i below 128 collect (code-char (+ (if (evenp i) 65 97) (mod (* i 7) 26))))))
       (s32-m1 (make-array 64 :element-type '(signed-byte 32) :initial-contents (loop for i below 64 collect (+ (* i 64) i))))
       (s32-m2 (make-array 64 :element-type '(signed-byte 32) :initial-contents (loop for i below 64 collect (+ (* (+ i 10) 64) i))))
       (bstr-m1 (sort (copy-seq (subseq bstr-uns 0 64)) #'char< :key #'char-downcase))
       (bstr-m2 (sort (copy-seq (subseq bstr-uns 64 128)) #'char< :key #'char-downcase))
       (c128-v (make-array 128 :element-type '(complex double-float) :initial-contents (loop for i below 128 collect (complex (float i 1d0) 0.5d0))))
       (u2-v (make-array 256 :element-type '(unsigned-byte 2) :initial-contents (loop for i below 256 collect (logand i 3))))
       (bv1 (let ((v (make-array 256 :element-type 'bit :initial-element 0))) (dotimes (i 256 v) (setf (sbit v i) (logand i 1)))))
       (bv2 (let ((v (make-array 256 :element-type 'bit :initial-element 0))) (dotimes (i 256 v) (setf (sbit v i) (if (zerop (mod i 3)) 1 0)))))
       (u8-v (make-array 128 :element-type '(unsigned-byte 8) :initial-contents (loop for i below 128 collect i)))
       (s32-v (make-array 128 :element-type '(signed-byte 32) :initial-contents (loop for i below 128 collect (* i 3))))
       (sv-v (coerce (loop for i below 128 collect (* i 5)) 'simple-vector))
       (lst-v (loop for i below 128 collect (* i 7)))
       (char-lst (loop for i below 128 collect (code-char (+ 97 (mod i 26)))))
       (s32-r (make-array 256 :element-type '(signed-byte 32) :initial-contents (loop for i below 256 collect (- (mod i 31) 15))))
       (f32-r (make-array 256 :element-type 'single-float :initial-contents (loop for i below 256 collect (float (- (mod i 17) 8) 1f0))))
       (bstr-r (make-array 256 :element-type 'base-char :initial-contents (loop for i below 256 collect (code-char (+ 65 (mod i 26))))))
       (c128-r (make-array 64 :element-type '(complex double-float)
                 :initial-contents (loop for i below 64 collect (if (evenp i) #C(1.0d0 0.0d0) #C(0.0d0 1.0d0)))))
       (u2-dst (make-array 128 :element-type '(unsigned-byte 2) :initial-element 0))
       (s64-dst (make-array 128 :element-type '(signed-byte 64) :initial-element 0))
       (s32-dst (make-array 128 :element-type '(signed-byte 32) :initial-element 0))
       (lst-dst (make-list 128 :initial-element 0))
       (u16-a (make-array 128 :element-type '(unsigned-byte 16) :initial-contents (loop for i below 128 collect (* i 2))))
       (bstr-p (make-array 32 :element-type 'base-char :initial-element #\a))
       (char-l64 (loop for i below 64 collect (code-char (+ 97 (mod i 26)))))
       (bstr-s (make-array 32 :element-type 'base-char :initial-element #\z))
       (u2-a (make-array 64 :element-type '(unsigned-byte 2) :initial-element 1))
       (u2-b (make-array 64 :element-type '(unsigned-byte 2) :initial-element 2))
       (u2-c (make-array 64 :element-type '(unsigned-byte 2) :initial-element 3))
       (l256 (loop for i below 256 collect i))
       (tail40 (nthcdr 216 l256))
       (chunks (loop for i below 16 collect (loop for j below 16 collect (+ (* i 16) j))))
       (al64 (loop for i below 64 collect (cons (format nil "k~D" i) (* i 3))))
       (ral64 (loop for i below 64 collect (cons (* i 3) (format nil "k~D" i))))
       (wl64 (let ((a (code-char #x03b1)))
               (loop for i below 64 collect (concatenate 'string (list a) (format nil "w~D" i)))))
       (wal64 (loop for w in wl64 for i from 0 collect (cons w i)))
       (wtarget (concatenate 'string (list (code-char #x03b1)) "w55"))
       (al9-df (loop for i below 9 collect (cons (float i 1d0) (float (+ i 100) 1d0))))
       (df-tree (labels ((mk (d i) (if (= d 0) (float (mod i 12) 1d0) (cons (mk (1- d) (* i 2)) (mk (1- d) (1+ (* i 2))))))) (mk 7 1)))
       (al9-cons (loop for i below 9 collect (cons (cons 'p i) (cons 'q (+ i 10)))))
       (cons-tree (labels ((mk (d i) (if (= d 0) (cons 'p (mod i 12)) (cons (mk (1- d) (* i 2)) (mk (1- d) (1+ (* i 2))))))) (mk 6 1)))
       (str-tree (labels ((mk (d i) (if (= d 0) (format nil "s~D" (mod i 12)) (cons (mk (1- d) (* i 2)) (mk (1- d) (1+ (* i 2))))))) (mk 6 1)))
       (fx128-a (loop for i below 128 collect (* i 2)))
       (fx128-b (loop for i below 128 collect (+ (* i 2) 64)))
       (pr96-a (loop for i below 96 collect (cons (format nil "k~D" i) i)))
       (pr96-b (loop for i below 96 collect (cons (format nil "k~D" (+ i 48)) i)))
       (s8-sub (loop for i from 390 below 398 collect (format nil "e~D" i)))
       (s400-sub (loop for i below 400 collect (format nil "e~D" i)))
       (ml1 (loop for i below 96 collect i))
       (ml2 (loop for i below 96 collect (* i 2)))
       (ml3 (loop for i below 96 collect (* i 3)))
       (ml4 (loop for i below 96 collect (* i 4)))
       (v-c128 (make-array 96 :element-type '(complex double-float) :initial-contents (loop for i below 96 collect (complex (float i 1d0) 0.5d0))))
       (sv-c128 (coerce v-c128 'simple-vector))
       (v-c64-e (make-array 96 :element-type '(complex single-float) :initial-contents (loop for i below 96 collect (complex (float i 1f0) 0.25f0))))
       (sv-c64-e (coerce v-c64-e 'simple-vector))
       (l-f32 (loop for i below 96 collect (float i 1f0)))
       (l-f64 (loop for i below 96 collect (float i 1d0))))

  ;; 54. remove/delete list :from-end t :count & bounded remove-if
  (row22 "seq22/remove-delete-list-from-end-count-and-bounded-if" 200
    (let* ((j (logand s 15))
           (r1 (remove j lst256 :from-end t :count 4))
           (r2 (delete j (copy-list lst256) :from-end t :count 4))
           (r3 (delete-if #'evenp (copy-list lst256) :from-end t :count 8))
           (r4 (remove-if #'oddp lst256 :start 8 :end 40)))
      (logand #xffffff (+ (length r1) (car (last r1))
                          (length r2) (car (last r2))
                          (length r3) (nth 240 r3)
                          (length r4) (nth 12 r4)))))

  ;; 55. remove/delete typed vec equalp, test-not, sv equal & keyed
  (row22 "seq22/remove-delete-typed-equalp-test-not-and-sv-key" 200
    (let* ((j (logand s 15))
           (r1 (remove (code-char (+ 65 j)) bstr256 :test #'equalp))
           (r2 (remove (float j 1d0) f64-256 :test #'equalp))
           (r3 (delete (logand s 7) (copy-seq s32-256) :test-not #'=))
           (r4 (remove "k5" sv-strs :test #'equal))
           (r5 (remove j sv-pairs :key #'car)))
      (logand #xffffff (+ (length r1) (char-code (char r1 0))
                          (length r2) (truncate (aref r2 0))
                          (length r3) (aref r3 0)
                          (length r4) (length r5) (cdr (svref r5 0))))))

  ;; 56. remove-duplicates f64, bstr equalp, displaced bit-vec, wide CI
  (row22 "seq22/remove-duplicates-f64-bstr-equalp-disp-bv-and-wide-ci" 150
    (let ((d1 (remove-duplicates f64-dup))
          (d2 (remove-duplicates bstr-ci :test #'equalp))
          (d3 (remove-duplicates disp-bv))
          (d4 (remove-duplicates wstr-128 :test #'char-equal)))
      (logand #xffffff (+ (length d1) (truncate (aref d1 (logand s 31)))
                          (length d2) (char-code (char d2 0))
                          (length d3) (bit d3 0)
                          (length d4) (char-code (char d4 0))))))

  ;; 57. substitute test-not str/bit, char-downcase key, wide lambda, list from-end
  (row22 "seq22/substitute-test-not-str-bit-wide-lambda-and-list-from-end" 200
    (let ((r1 (substitute #\_ #\a bstr192 :test-not #'char=))
          (r2 (nsubstitute 0 1 (copy-seq bv192) :test-not #'eql))
          (r3 (substitute #\X #\a bstr192 :key #'char-downcase))
          (r4 (substitute-if #\? (lambda (c) (> (char-code c) 115)) wstr-sub))
          (r5 (substitute 99.0d0 (logand s 15) lst192 :test #'equalp :from-end t :count 4)))
      (logand #xffffff (+ (char-code (char r1 1)) (sbit r2 1)
                          (char-code (char r3 0)) (char-code (char r4 0))
                          (truncate (nth 180 r5))))))

  ;; 58. find/position/count test-not typed/str, keyed s32, list from-end
  (row22 "seq22/find-pos-count-test-not-typed-str-and-list-from-end" 300
    (let ((p1 (position #\a bstr-f :test-not #'char=))
          (f1 (find 0.0d0 f64-f :test-not #'=))
          (p2 (position 0 bv-f :test-not #'eql))
          (c1 (count #\a bstr-f :test-not #'char=))
          (p3 (position (+ 130 (logand s 7)) s32-f :key #'abs))
          (p4 (position (+ 240 (logand s 7)) lst-f :from-end t)))
      (logand #xffffff (+ (or p1 0) (truncate (or f1 0.0d0)) (or p2 0) c1 (or p3 0) (or p4 0)))))

  ;; 59. search typed equalp & mismatch keyed/mixed/from-end
  (row22 "seq22/search-typed-equalp-and-mismatch-key-mixed-from-end" 250
    (let ((p1 (search u8-pat u8-txt :test #'equalp))
          (p2 (search f64-pat f64-txt :test #'equalp))
          (m1 (mismatch s32-ma s32-mb :key #'abs))
          (m2 (mismatch bstr-m wstr-m :from-end t))
          (m3 (mismatch char-lst-m bstr-m)))
      (logand #xffffff (+ (or p1 0) (or p2 0) (or m1 0) (or m2 0) (or m3 0) (logand s 7)))))

  ;; 60. sort/stable-sort custom pred strings & keyed typed merge
  (row22 "seq22/sort-stable-custom-pred-strings-and-merge-keyed-typed" 100
    (let* ((j (logand s 63))
           (r1 (sort (copy-seq sv-sorted-strs) #'string<))
           (r2 (sort (copy-list rev-str-list) #'string<))
           (r3 (stable-sort (copy-seq s32-stab) (lambda (a b) (< (logand a 15) (logand b 15)))))
           (r4 (stable-sort (copy-seq bstr-uns) #'char< :key #'char-downcase))
           (m1 (merge '(vector (signed-byte 32)) (copy-seq s32-m1) (copy-seq s32-m2) #'< :key (lambda (x) (logand x 63))))
           (m2 (merge 'string (copy-seq bstr-m1) (copy-seq bstr-m2) #'char< :key #'char-downcase)))
      (logand #xffffff (+ (char-code (char (svref r1 j) 3))
                          (char-code (char (nth j r2) 3))
                          (aref r3 0) (aref r3 1) (if (< (aref r3 0) (aref r3 1)) 1000 0)
                          (char-code (char r4 0))
                          (aref m1 j) (char-code (char m2 j))))))

  ;; 61. map c128, u2, 2-arg bit-vector, string from char-list, map nil 4-seq mixed
  (row22 "seq22/map-c128-u2-bit-2arg-and-map-nil-4seq-mixed" 200
    (let* ((j (logand s 127))
           (m1 (map '(vector (complex double-float)) (lambda (z) (+ z #C(1.0d0 0.5d0))) c128-v))
           (m2 (map '(vector (unsigned-byte 2)) (lambda (x) (logxor x 3)) u2-v))
           (m3 (map 'bit-vector (lambda (a b) (logand a (logxor b 1))) bv1 bv2))
           (m4 (map 'string #'char-upcase char-lst))
           (acc 0))
      (map nil (lambda (a b c d) (incf acc (+ a b c d))) u8-v s32-v sv-v lst-v)
      (logand #xffffff (+ (truncate (realpart (aref m1 j))) (aref m2 j) (sbit m3 j)
                          (char-code (char m4 j)) acc))))

  ;; 62. reduce keyed s32/f32/str from-end & * on c128
  (row22 "seq22/reduce-key-s32-f32-str-from-end-and-mul-c128" 300
    (let ((r1 (reduce #'+ s32-r :key (lambda (x) (* x x))))
          (r2 (reduce #'max f32-r :key #'abs))
          (r3 (reduce #'+ bstr-r :key #'char-code :from-end t))
          (r4 (reduce #'* c128-r)))
      (logand #xffffff (+ r1 (truncate r2) r3
                          (truncate (realpart r4)) (truncate (imagpart r4)) (logand s 7)))))

  ;; 63. map-into 0-src & 5-src mixed & concatenate str+list / u2
  (row22 "seq22/map-into-0src-and-5src-mixed-and-concat-str-list-u2" 200
    (let ((c (logand s 3))
          (j (logand s 15))
          (idx (logand s 63)))
      (map-into u2-dst (lambda () (setf c (logand (1+ c) 3))))
      (map-into s64-dst (lambda () (incf j)))
      (map-into s32-dst (lambda (a b c d e) (+ a b c d e)) u8-v u16-a s32-v sv-v lst-v)
      (map-into lst-dst (lambda (a b c) (+ a b c)) u8-v s32-v lst-v)
      (let ((cs (concatenate 'string bstr-p char-l64 bstr-s))
            (cu (concatenate '(vector (unsigned-byte 2)) u2-a u2-b u2-c)))
        (logand #xffffff (+ (aref u2-dst idx) (aref s64-dst idx) (aref s32-dst idx)
                            (nth idx lst-dst) (char-code (char cs idx)) (aref cu idx))))))

  ;; 64. revappend, apply append, last/butlast n>1, ldiff, tailp
  (row22 "list22/revappend-apply-append-last-n-and-butlast-ldiff-tailp" 300
    (let* ((n (+ 12 (logand s 7)))
           (r1 (revappend l256 '(999)))
           (r2 (apply #'append chunks))
           (r3 (last l256 n))
           (r4 (butlast l256 n))
           (r5 (ldiff l256 tail40))
           (tp (tailp tail40 l256)))
      (logand #xffffff (+ (car r1) (length r2) (car r3) (length r4) (length r5) (if tp 1 0)))))

  ;; 65. member/assoc/rassoc runtime test/key & wide-string equal
  (row22 "list22/member-assoc-rassoc-runtime-test-key-and-wide-str-equal" 300
    (let* ((tfn (if (evenp s) (lambda (a b) (string= a b)) (lambda (a b) (string-equal a b))))
           (kfn (if (evenp s) #'car (lambda (x) (car x))))
           (m1 (member "k55" al64 :key kfn :test tfn))
           (a1 (assoc "k55" al64 :test tfn))
           (ra1 (rassoc "k55" ral64 :test tfn))
           (mi (member-if (lambda (x) (string= x "k55")) al64 :key kfn))
           (m2 (member wtarget wl64 :test #'equal))
           (a2 (assoc wtarget wal64 :test #'equal)))
      (logand #xffffff (+ (length m1) (cdr a1) (car ra1) (length mi) (length m2) (cdr a2)))))

  ;; 66. sublis small 9-entry alist cons/dfloat & subst/nsubst test-not
  (row22 "list22/sublis-small-alist-cons-dfloat-and-subst-nsubst-test-not" 150
    (let* ((ks (lambda (x) (if (stringp x) x "")))
           (kn (lambda (x) (if (numberp x) x -1.0d0)))
           (r1 (sublis al9-df df-tree))
           (r2 (sublis al9-cons cons-tree :test #'equal))
           (r3 (subst "HIT" "s3" str-tree :key ks :test-not #'string/=))
           (r4 (nsubst 999.0d0 3.0d0 (copy-tree df-tree) :key kn :test-not #'/=)))
      (logand #xffffff (+ (truncate (caaaar (caaar r1)))
                          (cdr (caaaar (caar r2)))
                          (length (caaaar (caar r3)))
                          (truncate (caaaar (caaar r4)))
                          (logand s 7)))))

  ;; 67. nintersection/nset-difference =, keyed set-xor, subsetp n1=8
  (row22 "list22/set-ops-nset-num-eq-keyed-xor-and-subsetp-n1-8" 150
    (let ((r1 (nintersection (copy-list fx128-a) (copy-list fx128-b) :test #'=))
          (r2 (nset-difference (copy-list fx128-a) (copy-list fx128-b) :test #'=))
          (r3 (set-exclusive-or pr96-a pr96-b :key #'car :test #'equal))
          (sp1 (subsetp s8-sub s400-sub :test #'equal))
          (sp2 (subsetp s8-sub s400-sub :test #'string-equal)))
      (logand #xffffff (+ (length r1) (* 3 (length r2)) (* 5 (length r3))
                          (if sp1 17 0) (if sp2 31 0) (logand s 7)))))

  ;; 68. mapcar/mapc dynamic fn 4-lists & equalp sv vs c128/c64, list f32 vs f64
  (row22 "list22/mapcar-mapc-dynamic-fn-4lists-and-equalp-sv-vs-c128-c64" 250
    (let* ((acc 0)
           (fn4 (if (evenp s) (lambda (a b c d) (+ a b c d)) (lambda (a b c d) (+ a b (- c d)))))
           (fc4 (if (evenp s)
                    (lambda (a b c d) (incf acc (+ a b c d)))
                    (lambda (a b c d) (incf acc (+ a c b d)))))
           (mc (mapcar fn4 ml1 ml2 ml3 ml4))
           (e1 (equalp sv-c128 v-c128))
           (e2 (equalp sv-c64-e v-c64-e))
           (e3 (equalp l-f32 l-f64)))
      (mapc fc4 ml1 ml2 ml3 ml4)
      (logand #xffffff (+ (car mc) (nth (logand s 63) mc) acc
                          (if e1 100 0) (if e2 200 0) (if e3 400 0))))))

;;; ============================================================================
;;; 6. HASH22 — Hash Tables & Packages (11 rows)
;;; ============================================================================

(defclass r22-clos-key () ((id :initarg :id :reader r22-clos-id)))

(let* ((ht-16k (let ((h (make-hash-table :test #'eql :size 12000)))
                 (dotimes (i 12000 h) (setf (gethash i h) i))))
       (ht-wb (make-hash-table :test #'equal :size 128))
       (qs-wb (let ((qs (make-array 64)))
                (dotimes (i 64 qs)
                  (let ((base (make-array 32 :element-type 'base-char :initial-element #\a))
                        (wide (make-array 32 :element-type 'character :initial-element #\a)))
                    (setf (char base 0) (code-char (+ 65 (mod i 26)))
                          (char wide 0) (code-char (+ 65 (mod i 26)))
                          (char base 31) (code-char (+ 48 (mod i 10)))
                          (char wide 31) (code-char (+ 48 (mod i 10))))
                    (if (evenp i)
                        (setf (gethash base ht-wb) (+ i 1) (svref qs i) wide)
                        (setf (gethash wide ht-wb) (+ i 1) (svref qs i) base))))))
       (ht-sv32 (make-hash-table :test #'equalp :size 128))
       (qs-sv32 (let ((qs (make-array 64)))
                  (dotimes (i 64 qs)
                    (let ((v1 (make-array 32 :initial-element 7))
                          (v2 (make-array 32 :initial-element 7)))
                      (setf (svref v1 9) i (svref v2 9) i
                            (gethash v1 ht-sv32) (+ i 1) (svref qs i) v2)))))
       (h-id-eq (make-hash-table :test #'equal :size 256))
       (h-id-eql (make-hash-table :test #'eql :size 256))
       (id-objs (let ((objs (make-array 128)))
                  (dotimes (i 128 objs)
                    (let ((o (if (evenp i) (vector i (+ i 1)) (make-instance 'r22-clos-key :id i))))
                      (setf (svref objs i) o (gethash o h-id-eq) i (gethash o h-id-eql) i)))))
       (pkgs200 (let ((pkgs (make-array 200)))
                  (dotimes (i 200 pkgs)
                    (let* ((nm (format nil "R22-SXP-~D" i))
                           (p (or (find-package nm) (make-package nm :use nil))))
                      (setf (svref pkgs i) p)))))
       (pkg-hs200 (let ((hs (make-array 200)))
                    (dotimes (i 200 hs) (setf (svref hs i) (sxhash (svref pkgs200 i))))))
       (ht-pn (make-hash-table :test #'equal :size 128))
       (qs-pn (let ((qs (make-array 64)))
                (dotimes (i 64 qs)
                  (let ((p1 (make-pathname :directory (list :relative (format nil "dir~D" (mod i 8)) (format nil "sub~D" i))
                                           :name (format nil "longfilename_~D" i) :type "lisp"))
                        (p2 (make-pathname :directory (list :relative (format nil "dir~D" (mod i 8)) (format nil "sub~D" i))
                                           :name (format nil "longfilename_~D" i) :type "lisp")))
                    (setf (gethash p1 ht-pn) (+ i 1) (svref qs i) p2)))))
       (ht-f64-64 (make-hash-table :test #'equalp :size 128))
       (qs-f64-64 (let ((qs (make-array 64)))
                    (dotimes (i 64 qs)
                      (let ((v1 (make-array 64 :element-type 'double-float :initial-element 1.5d0))
                            (v2 (make-array 64 :element-type 'double-float :initial-element 1.5d0)))
                        (setf (aref v1 9) (float (+ i 2) 1d0) (aref v2 9) (float (+ i 2) 1d0)
                              (gethash v1 ht-f64-64) (+ i 1) (svref qs i) v2)))))
       (ht-fpv (make-hash-table :test #'equalp :size 128))
       (qs-fpv (let ((qs (make-array 64)))
                 (dotimes (i 64 qs)
                   (let ((v1 (make-array 12 :fill-pointer 8 :initial-element 0))
                         (v2 (make-array 12 :fill-pointer 8 :initial-element 0)))
                     (dotimes (j 8) (setf (aref v1 j) (+ (* i 10) j) (aref v2 j) (+ (* i 10) j)))
                     (setf (gethash v1 ht-fpv) (+ i 1) (svref qs i) v2)))))
       (bvs2048 (let ((bvs (make-array 64)))
                  (dotimes (i 64 bvs)
                    (let ((b (make-array 2048 :element-type 'bit :initial-element 0)))
                      (setf (sbit b (* i 30)) 1 (sbit b (+ 15 (* i 30))) 1 (svref bvs i) b)))))
       (bv-hs64 (let ((hs (make-array 64)))
                  (dotimes (i 64 hs) (setf (svref hs i) (sxhash (svref bvs2048 i)))))))

  ;; 69. clrhash 16K table light refill + maphash
  (row22 "hash22/clrhash-16k-light-refill-maphash" 150
    (clrhash ht-16k)
    (dotimes (i 16) (setf (gethash i ht-16k) (+ i 1)))
    (let ((acc 0))
      (maphash (lambda (key val) (incf acc (+ key val))) ht-16k)
      (logand #xffffff (+ acc s))))

  ;; 70. equal HT probing wide vs base ASCII strings
  (row22 "hash22/equal-ht-wide-vs-base-ascii-probe" 400
    (let ((acc 0))
      (dotimes (i 64 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-wb i) ht-wb) 0)))))

  ;; 71. equalp HT 32-elem simple-vector unsampled idx 9 collision
  (row22 "hash22/equalp-ht-sv32-unsampled-idx9-collision" 150
    (let ((acc 0))
      (dotimes (i 64 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-sv32 i) ht-sv32) 0)))))

  ;; 72. (setf gethash) on existing identity keys in equal & eql HTs
  (row22 "hash22/setf-gethash-identity-keys-equal-eql" 400
    (dotimes (i 128)
      (let ((o (svref id-objs i)))
        (setf (gethash o h-id-eq) (+ i 1 s)
              (gethash o h-id-eql) (+ i 2 s))))
    (logand #xffffff (+ (gethash (svref id-objs 0) h-id-eq)
                        (gethash (svref id-objs 1) h-id-eql))))

  ;; 73. sxhash across 200 packages thrashing 128-slot identity cache
  (row22 "hash22/sxhash-200-packages-id-cache-thrash" 300
    (let ((acc 0))
      (dotimes (i 200 (logand #xffffff (+ acc s)))
        (when (= (sxhash (svref pkgs200 i)) (svref pkg-hs200 i)) (incf acc 1)))))

  ;; 74. literal inherited find-symbol/intern site cache miss
  (row22 "hash22/pkg-lit-inherited-find-intern-miss" 6000
    (+ (if (find-symbol "CAR" :cl-user) 1 0)
       (if (find-symbol "CDR" :cl-user) 2 0)
       (if (intern "LIST" :cl-user) 4 0)
       (if (intern "CONS" :cl-user) 8 0)
       (logand s 0)))

  ;; 75. equal HT fresh pathname >=8 char name double probe
  (row22 "hash22/equal-ht-fresh-pathname-double-probe" 350
    (let ((acc 0))
      (dotimes (i 64 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-pn i) ht-pn) 0)))))

  ;; 76. equalp HT 64-elem double-float vec unsampled idx 9 collision
  (row22 "hash22/equalp-ht-f64-64-unsampled-idx9-collision" 100
    (let ((acc 0))
      (dotimes (i 64 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-f64-64 i) ht-f64-64) 0)))))

  ;; 77. equalp HT general 1D fill-pointer vector fallback
  (row22 "hash22/equalp-ht-fp-general-vec-fallback" 300
    (let ((acc 0))
      (dotimes (i 64 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-fpv i) ht-fpv) 0)))))

  ;; 78. with-package-iterator single :external on :cl
  (row22 "hash22/pkg-wpi-external-cl-single-kind" 150
    (let ((c 0))
      (with-package-iterator (next :cl :external)
        (loop (multiple-value-bind (m sym a pk) (next)
                (declare (ignore a pk))
                (unless m (return (logand #xffffff (+ c s))))
                (incf c (length (symbol-name sym))))))))

  ;; 79. sxhash 2048-bit simple-bit-vector
  (row22 "hash22/sxhash-2048bit-simple-bit-vector" 800
    (let ((acc 0))
      (dotimes (i 64 (logand #xffffff (+ acc s)))
        (when (= (sxhash (svref bvs2048 i)) (svref bv-hs64 i)) (incf acc 1))))))

;;; ============================================================================
;;; 7. CLOS22, COND22 & LOOP22 — CLOS, Structs, Types, Cond, Loop (16 rows)
;;; ============================================================================

(defclass r22-eq-box () ((v :initarg :v :reader r22-eq-v)))
(defclass r22-eq-sub (r22-eq-box) ())
(defgeneric r22-eql1 (x))
(defmethod r22-eql1 ((x (eql 42))) 1000)
(defmethod r22-eql1 ((x (eql #\Z))) 2000)
(defmethod r22-eql1 ((x integer)) (logand x 255))
(defmethod r22-eql1 ((x character)) (char-code x))
(defgeneric r22-eql2 (op obj))
(defmethod r22-eql2 ((op (eql :add)) (obj r22-eq-box)) (+ (r22-eq-v obj) 3))
(defmethod r22-eql2 ((op (eql :mul)) (obj r22-eq-box)) (* (r22-eq-v obj) 3))
(defmethod r22-eql2 ((op (eql :add)) (obj r22-eq-sub)) (+ (r22-eq-v obj) 7))
(defmethod r22-eql2 ((op t) (obj r22-eq-box)) (r22-eq-v obj))

(defclass r22-holder () ((acc :initform 0 :accessor r22-h-acc)))
(defstruct r22-mstruct (n 0 :type fixnum))
(defgeneric (setf r22-store) (val obj))
(defmethod (setf r22-store) ((val integer) (obj r22-holder))
  (setf (r22-h-acc obj) (+ (r22-h-acc obj) val)))
(defmethod (setf r22-store) ((val float) (obj r22-holder))
  (setf (r22-h-acc obj) (+ (r22-h-acc obj) (truncate val))))
(defgeneric r22-mix1 (x))
(defmethod r22-mix1 ((x integer)) (+ x 1))
(defmethod r22-mix1 ((x string)) (length x))
(defmethod r22-mix1 ((x cons)) (car x))
(defmethod r22-mix1 ((x r22-mstruct)) (r22-mstruct-n x))
(defmethod r22-mix1 ((x r22-holder)) (r22-h-acc x))

(defclass r22-rk-a () ((v :initarg :v :reader r22-rk-v)))
(defclass r22-rk-b (r22-rk-a) ())
(defvar *r22-rk-log* 0)
(defgeneric r22-rk-op (a b &rest args &key scale &allow-other-keys))
(defmethod r22-rk-op :before ((a r22-rk-a) (b r22-rk-a) &rest args &key &allow-other-keys)
  (incf *r22-rk-log* (length args)))
(defmethod r22-rk-op :after ((a r22-rk-b) (b r22-rk-a) &rest args &key (scale 1) &allow-other-keys)
  (incf *r22-rk-log* (+ scale (length args))))
(defmethod r22-rk-op :around ((a r22-rk-b) (b r22-rk-a) &rest args &key (scale 1) &allow-other-keys)
  (let ((f #'call-next-method))
    (if (next-method-p)
        (+ (funcall f) scale (length args))
        0)))
(defmethod r22-rk-op ((a r22-rk-a) (b r22-rk-a) &rest args &key (scale 1) &allow-other-keys)
  (+ (* scale (+ (r22-rk-v a) (r22-rk-v b))) (or (getf args :extra) 0)))
(defmethod r22-rk-op ((a r22-rk-b) (b r22-rk-a) &rest args &key (scale 1) &allow-other-keys)
  (+ (apply #'call-next-method a b args) scale))

(defclass r22-mbase () ((id :initarg :id :reader r22-mb-id)))
(defgeneric r22-mega24 (x))
(macrolet ((def24 ()
             `(progn
                ,@(loop for i below 24
                        for cname = (intern (format nil "R22-M~D" i))
                        collect `(defclass ,cname (r22-mbase) ())
                        collect `(defmethod r22-mega24 ((x ,cname)) (+ (r22-mb-id x) ,(+ i 1)))))))
  (def24))
(defgeneric r22-gf5 (a b c d e))
(defmethod r22-gf5 ((a r22-mbase) (b r22-mbase) (c r22-mbase) (d r22-mbase) (e integer))
  (+ (r22-mb-id a) (r22-mb-id b) (r22-mb-id c) (r22-mb-id d) e))
(defmethod r22-gf5 ((a r22-m0) (b r22-m1) (c r22-m2) (d r22-m3) (e integer))
  (+ 100 (call-next-method)))
(defmethod r22-gf5 ((a r22-mbase) (b r22-mbase) (c r22-mbase) (d r22-mbase) (e float))
  (+ (r22-mb-id a) (truncate e)))

(defclass r22-ca-base ()
  ((i0 :initarg :i0 :initform 1 :accessor r22-ca-i0)
   (i1 :initarg :i1 :initform 2 :accessor r22-ca-i1)
   (c0 :initform 10 :allocation :class :accessor r22-ca-c0)
   (opt :initform 5 :accessor r22-ca-opt)))
(defclass r22-ca-sub1 (r22-ca-base) ((i2 :initform 3 :accessor r22-ca-i2)))
(defclass r22-ca-sub2 (r22-ca-base) ((i3 :initform 4 :accessor r22-ca-i3)))

(defvar *r22-di-seq* 0)
(defclass r22-dm-a () ((a :initarg :a :initform (incf *r22-di-seq*) :accessor r22-dm-a)))
(defclass r22-dm-b (r22-dm-a) ((b :initarg :b :initform (list 1 2) :accessor r22-dm-b)))
(defclass r22-dm-c (r22-dm-a) ((c :initarg :c :initform (+ *r22-di-seq* 3) :accessor r22-dm-c)))
(defclass r22-dm-d (r22-dm-b r22-dm-c)
  ((d :initarg :d :accessor r22-dm-d))
  (:default-initargs :a (+ *r22-di-seq* 10) :d (incf *r22-di-seq*)))
(defmethod initialize-instance :before ((o r22-dm-a) &key) (incf *r22-di-seq*))
(defmethod initialize-instance :after ((o r22-dm-d) &key) (incf (r22-dm-a o)))
(defmethod shared-initialize :after ((o r22-dm-b) slots &key) (declare (ignore slots)) (incf *r22-di-seq*))
(defclass r22-obs-cls () ((x :initarg :x :initform 1 :accessor r22-obs-x) (y :initarg :y :initform 2 :accessor r22-obs-y)))
(defmethod update-instance-for-redefined-class :after ((o r22-obs-cls) added discarded plist &key)
  (declare (ignore added discarded plist))
  (incf (r22-obs-x o)))

(defstruct r22-ds0 (a 1))
(defstruct (r22-ds1 (:include r22-ds0))) (defstruct (r22-ds2 (:include r22-ds1)))
(defstruct (r22-ds3 (:include r22-ds2))) (defstruct (r22-ds4 (:include r22-ds3)))
(defstruct (r22-ds5 (:include r22-ds4))) (defstruct (r22-ds6 (:include r22-ds5)))
(defstruct (r22-ds7 (:include r22-ds6))) (defstruct (r22-ds8 (:include r22-ds7)))

(defstruct (r22-vf64 (:type (vector double-float)) (:conc-name r22-vf-))
  (x 0.0d0 :type double-float) (y 0.0d0 :type double-float) (z 0.0d0 :type double-float))
(defstruct (r22-vu8 (:type (vector (unsigned-byte 8))) (:conc-name r22-vu-))
  (r 0 :type (unsigned-byte 8)) (g 0 :type (unsigned-byte 8))
  (b 0 :type (unsigned-byte 8)) (a 255 :type (unsigned-byte 8)))
(defstruct (r22-vfx (:type (vector fixnum))) (k0 0 :type fixnum) (k1 0 :type fixnum) (k2 0 :type fixnum))
(defstruct (r22-lb (:type list) :named) (a 1) (b 2) (c 3) (d 4))
(defstruct (r22-ls (:type list) :named (:include r22-lb) (:initial-offset 1))
  (e 5) (f 6) (g 7) (h 8) (i 9))

(defstruct r22-mixbase
  (df 1.5d0 :type double-float) (sf 2.5f0 :type single-float)
  (s64 -100 :type (signed-byte 64)) (u64 200 :type (unsigned-byte 64))
  (fx 7 :type fixnum) (bt 1 :type bit) (u8 42 :type (unsigned-byte 8)) (tag :ok))
(defstruct (r22-mixsub (:include r22-mixbase (fx 9 :type (integer 0 1000)) (u8 55)))
  (extra 11 :type fixnum))

(defun r22-even3-p (x) (and (integerp x) (evenp x) (zerop (mod x 3))))
(deftype r22-rng (&optional (lo 0) &key (hi 100)) `(integer ,lo ,hi))
(deftype r22-arr (&optional (et '*) &rest dims) `(simple-array ,et ,dims))

(defun r22-fn-a (x) (+ x 1))
(defun r22-fn-b (x) (+ x 2))

(define-condition r22-c-miss (error) ())
(define-condition r22-c-hit (error) ((v :initarg :v :reader r22-c-v)))

(defun r22-mv20 (x)
  (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7) (+ x 8) (+ x 9)
          (+ x 10) (+ x 11) (+ x 12) (+ x 13) (+ x 14) (+ x 15) (+ x 16) (+ x 17) (+ x 18) (+ x 19)))

(let* ((eq-b0 (make-instance 'r22-eq-box :v 11))
       (eq-b1 (make-instance 'r22-eq-sub :v 13))
       (eq-ops #(:add :mul :other))
       (eq-chars (coerce (loop for i below 300 collect (code-char (+ 32 (mod i 95)))) 'simple-vector))
       (holder (make-instance 'r22-holder))
       (mstruct (make-r22-mstruct :n 9))
       (mix-items (vector 17 "hello" '(23 . 1) mstruct holder))
       (rk-a (make-instance 'r22-rk-a :v 5))
       (rk-b (make-instance 'r22-rk-b :v 7))
       (objs24 (coerce (loop for i below 24
                             collect (make-instance (intern (format nil "R22-M~D" i)) :id (+ i 1)))
                       'simple-vector))
       (f5 #'r22-gf5)
       (ca-objs (vector (make-instance 'r22-ca-base) (make-instance 'r22-ca-sub1) (make-instance 'r22-ca-sub2)))
       (ca-snames #(i0 i1 c0 opt bogus))
       (gf-rk #'r22-rk-op)
       (c-rka (find-class 'r22-rk-a))
       (c-rkb (find-class 'r22-rk-b))
       (c-top (find-class 't))
       (ds8 (make-r22-ds8))
       (cnames4 #(r22-rk-a r22-rk-b r22-dm-d r22-ds8))
       (bi-objs (vector ds8 (make-array '(2 2)) (make-string-input-stream "ab") (pathname "foo.lisp")))
       (mixsub (make-r22-mixsub))
       (chain-syms #(r22-ds0 r22-ds2 r22-ds4 r22-ds6 r22-ds8))
       (df16 (make-array 16 :element-type 'double-float :initial-element 1.0d0))
       (u8-16 (make-array 16 :element-type '(unsigned-byte 8) :initial-element 3))
       (tp-vals (vector :a 12 18 #\x 99 df16 u8-16 0))
       (lst16 (loop for i below 16 collect i))
       (wstr16 (make-array 16 :element-type 'character :initial-element #\A))
       (fnsyms #(r22-fn-a r22-fn-b))
       (ct-vec (vector 4 "abcd" (make-array 4 :element-type '(unsigned-byte 8) :initial-element 2) 7 :sym))
       (ct-box (vector 0))
       (pf-a3 (make-array '(2 2 2) :initial-element 0))
       (pf-ht (let ((h (make-hash-table :test 'eq))) (setf (gethash :a h) 1 (gethash :b h) 2) h))
       (pf-obj (make-instance 'r22-holder))
       (pf-str (copy-seq "abcdefgh"))
       (bs0 (byte 8 0)) (bs1 (byte 8 8))
       (dlist128 (loop for i below 128 collect (float (+ 1 i) 1.0d0)))
       (alist64 (loop for i below 64 collect (list* i (+ i 1) (+ i 2))))
       (step2 (lambda (l) (cddr l)))
       (dense-ht (let ((h (make-hash-table :test 'eq :size 256)))
                   (dotimes (i 128 h) (setf (gethash i h) (+ i 10)))))
       (sparse-ht (let ((h (make-hash-table :test 'equal :size 2048)))
                    (dotimes (i 16 h) (setf (gethash (format nil "k~D" i) h) i))))
       (parent-pkg (or (find-package "R22-LP-PARENT")
                       (let ((p (make-package "R22-LP-PARENT" :use nil)))
                         (dotimes (i 256 p) (export (intern (format nil "P~D" i) p) p)))))
       (child-pkg (or (find-package "R22-LP-CHILD")
                      (let ((p (make-package "R22-LP-CHILD" :use (list parent-pkg))))
                        (dotimes (i 16) (intern (format nil "I~D" i) p))
                        (dotimes (i 8) (export (intern (format nil "E~D" i) p) p))
                        (shadow '("P0") p)
                        p))))

  ;; 80. 1-arg EQL >256 values & 2-arg EQL+class GF dispatch
  (row22 "clos22/gf-1arg-eql-gt256-values-and-2arg-eql-sym-class" 60
    (let ((sum 0))
      (dotimes (i 320)
        (let ((n (+ i (logand s 7))))
          (incf sum (r22-eql1 n))
          (incf sum (r22-eql1 (svref eq-chars (mod i 300))))
          (incf sum (r22-eql2 (svref eq-ops (mod i 3)) (if (evenp i) eq-b0 eq-b1)))))
      (logand #xffffff sum)))

  ;; 81. custom (setf gf) with built-in value + mixed built-in/struct/std dispatch
  (row22 "clos22/gf-custom-setf-and-mixed-builtin-std-dispatch" 150
    (setf (r22-h-acc holder) 0)
    (let ((sum 0))
      (dotimes (i 128)
        (let ((j (logand (+ s i) 31)))
          (setf (r22-store holder) (if (evenp i) j (float j 1.0d0)))
          (incf sum (r22-mix1 (svref mix-items (mod i 5))))))
      (logand #xffffff (+ sum (r22-h-acc holder)))))

  ;; 82. 2-arg &rest &key (reading rest) + :before/:after/:around + non-direct cnm
  (row22 "clos22/gf-2arg-rest-key-read-rest-around-before-after-cnm" 80
    (setf *r22-rk-log* 0)
    (let ((sum 0))
      (dotimes (i 64)
        (let ((j (+ 1 (logand (+ s i) 3))))
          (incf sum (r22-rk-op rk-b rk-a :scale j :extra i))))
      (logand #xffffff (+ sum *r22-rk-log*))))

  ;; 83. 5-arg all-specialized GF + 24-class megamorphic dispatch
  (row22 "clos22/gf-5arg-all-specialized-and-megamorphic-24class" 150
    (let ((sum 0))
      (dotimes (i 24)
        (let ((o (svref objs24 (mod (+ s i) 24))))
          (incf sum (r22-mega24 o))
          (incf sum (funcall 'r22-mega24 o))))
      (dotimes (i 32)
        (let ((j (mod (+ s i) 4)))
          (incf sum (funcall f5 (svref objs24 j) (svref objs24 (+ j 1))
                             (svref objs24 (+ j 2)) (svref objs24 (+ j 3))
                             (if (evenp i) i (float i 1.0d0))))))
      (logand #xffffff sum)))

  ;; 84. dynamic slot-value/boundp/makunbound/exists-p, :class alloc, with-accessors
  (row22 "clos22/slot-dynamic-var-class-alloc-boundp-makunbound-with-accessors" 100
    (let ((sum 0))
      (dotimes (i 64)
        (let* ((o (svref ca-objs (mod (+ s i) 3)))
               (sn (svref ca-snames (mod i 4))))
          (when (slot-exists-p o (svref ca-snames (mod (+ i 1) 5))) (incf sum 1))
          (setf (slot-value o sn) (+ 1 (logand (+ s i) 31)))
          (when (slot-boundp o sn) (incf sum (slot-value o sn)))
          (slot-makunbound o 'opt)
          (unless (slot-boundp o 'opt) (setf (slot-value o 'opt) 7))
          (with-accessors ((x r22-ca-i0) (y r22-ca-i1) (sh r22-ca-c0)) o
            (setf x (logand #xff (+ x 1))
                  sh (logand #xff (+ sh 1)))
            (incf sum (+ x y sh)))))
      (logand #xffffff sum)))

  ;; 85. diamond MI make-instance computed default-initargs + make-instances-obsolete
  (row22 "clos22/make-instance-diamond-computed-definitargs-and-redefine" 40
    (setf *r22-di-seq* (logand s 31))
    (let ((sum 0)
          (obs-inst (make-instance 'r22-obs-cls :x 5 :y 9)))
      (dotimes (i 16)
        (let ((o1 (make-instance 'r22-dm-d :c i))
              (o2 (apply #'make-instance 'r22-dm-d (list :c (+ i 1)))))
          (incf sum (+ (r22-dm-a o1) (car (r22-dm-b o1)) (r22-dm-c o1) (r22-dm-d o1)
                       (r22-dm-a o2) (r22-dm-d o2)))))
      (make-instances-obsolete 'r22-obs-cls)
      (incf sum (+ (r22-obs-x obs-inst) (r22-obs-y obs-inst)))
      (logand #xffffff sum)))

  ;; 86. compute-applicable-methods, find-method, deep-struct class-of & find-class
  (row22 "clos22/mop-compute-applicable-methods-find-method-and-class-of" 120
    (let ((sum 0))
      (dotimes (i 32)
        (incf sum (length (compute-applicable-methods gf-rk (list rk-b rk-a))))
        (when (find-method gf-rk '(:around) (list c-rkb c-rka) nil) (incf sum 2))
        (unless (find-method gf-rk nil (list c-top c-top) nil) (incf sum 4))
        (let* ((obj (svref bi-objs (mod (+ s i) 4)))
               (cls (class-of obj))
               (fc (find-class (svref cnames4 (mod (+ s i) 4)))))
          (when (eq cls fc) (incf sum 8))
          (when (typep obj cls) (incf sum 1))))
      (logand #xffffff sum)))

  ;; 87. typed-vector defstruct (f64/u8/fixnum) & named list :include :initial-offset
  (row22 "clos22/defstruct-typed-vec-f64-u8-fixnum-and-named-list-include" 150
    (let ((fsum 0.0d0) (isum 0)
          (vf (make-r22-vf64 :x 1.5d0 :y 2.5d0 :z 3.5d0))
          (vu (make-r22-vu8 :r 10 :g 20 :b 30 :a 40))
          (ls (make-r22-ls :a 1 :h 11 :i 13)))
      (dotimes (j 64)
        (let* ((d (float (+ 1 (logand (+ s j) 15)) 1.0d0))
               (vf2 (copy-r22-vf64 vf))
               (vfx (make-r22-vfx :k0 j :k1 (+ j 1) :k2 (+ j 2))))
          (setf (r22-vf-x vf2) (+ (r22-vf-x vf2) d)
                (r22-vf-z vf2) (+ (r22-vf-z vf2) 0.5d0))
          (incf fsum (+ (r22-vf-x vf2) (r22-vf-y vf2) (r22-vf-z vf2)))
          (setf (r22-vu-r vu) (logand #xff (+ (r22-vu-r vu) j)))
          (incf isum (+ (r22-vu-r vu) (r22-vu-a vu) (r22-vfx-k0 vfx) (r22-vfx-k2 vfx)))
          (when (r22-ls-p ls)
            (setf (r22-ls-i ls) (logand #xff (+ (r22-ls-h ls) j)))
            (incf isum (+ (r22-ls-h ls) (r22-ls-i ls))))))
      (logand #xffffff (+ isum (truncate fsum)))))

  ;; 88. copy-structure mixed raw+boxed & 8-level struct chain typep/subtypep
  (row22 "clos22/defstruct-copy-structure-mixed-raw-and-deep-chain-typep" 100
    (let ((sum 0))
      (dotimes (i 64)
        (let ((c (copy-structure mixsub))
              (anc (svref chain-syms (mod (+ s i) 5))))
          (setf (r22-mixsub-fx c) (logand #xff (+ i s))
                (r22-mixsub-u8 c) (logand #xff i)
                (r22-mixsub-bt c) (logand i 1))
          (incf sum (+ (r22-mixsub-fx c) (r22-mixsub-u8 c) (r22-mixsub-bt c)
                       (truncate (r22-mixbase-df c)) (truncate (r22-mixbase-sf c))))
          (when (typep ds8 anc) (incf sum 3))
          (when (subtypep 'r22-ds8 anc) (incf sum 5))
          (when (subtypep (list 'or 'r22-ds8 'r22-ds7) anc) (incf sum 7))))
      (logand #xffffff sum)))

  ;; 89. typep const sized simple-array, satisfies, member, dynamic deftype
  (row22 "clos22/typep-const-sized-simple-array-satisfies-member-and-deftype" 80
    (let ((acc 0))
      (dotimes (i 64)
        (let ((v (svref tp-vals (mod (+ s i) 8)))
              (j (logand (+ s i) 15)))
          (when (typep v '(simple-array double-float (16))) (incf acc 1))
          (when (typep v '(simple-array (unsigned-byte 8) (16))) (incf acc 2))
          (when (typep v '(and (integer (0) (100)) (satisfies r22-even3-p))) (incf acc 4))
          (when (typep v '(member :a 12 #\x 99)) (incf acc 8))
          (when (typep (+ 10 j) (list 'r22-rng j :hi (+ 50 j))) (incf acc 16))
          (when (subtypep (list 'r22-rng j :hi (+ 40 j)) '(integer 0 100)) (incf acc 32))
          (when (subtypep (list 'r22-arr 'double-float 16) '(simple-array double-float (*))) (incf acc 64))))
      (logand #xffffff acc)))

  ;; 90. subtypep exclusive float/rational/real bounds & coerce complex/sv/base-str/fn
  (row22 "clos22/subtypep-excl-bounds-real-rational-and-coerce-complex-fn-sv" 80
    (let ((acc 0) (j (1+ (logand s 7))))
      (dotimes (i 32)
        (let* ((d (float (+ j i) 1.0d0))
               (s1 (subtypep (list 'double-float '(0.0d0) d) (list 'double-float '(0.0d0) (list d))))
               (s2 (subtypep (list 'rational '(0) (+ 10 j)) (list 'rational 1 (+ 10 j))))
               (s3 (subtypep (list 'real (list j) 100) '(real 50 100)))
               (s4 (subtypep '(simple-vector 16) '(vector t 16)))
               (c1 (coerce (+ j i) 'complex))
               (c2 (coerce (+ j i) '(complex float)))
               (c3 (coerce (/ (+ j i) 3) '(complex rational)))
               (sv (coerce lst16 '(simple-vector 16)))
               (bs (coerce wstr16 'simple-base-string))
               (fn (coerce (svref fnsyms (logand i 1)) 'function)))
          (incf acc (+ (if s1 1 0) (if s2 2 0) (if s3 4 0) (if s4 8 0)
                       (truncate (realpart c1)) (truncate (realpart c2))
                       (numerator (realpart c3)) (svref sv (logand i 15))
                       (char-code (schar bs 0)) (funcall fn i)))))
      (logand #xffffff acc)))

  ;; 91. handler-case/ignore-errors/with-simple-restart hot non-sig vs signaling
  (row22 "cond22/handler-case-hot-nosig-vs-signal-and-with-simple-restart" 60
    (let ((sum 0))
      (handler-bind ((r22-c-miss (lambda (c) (declare (ignore c)) nil))
                     (arithmetic-error (lambda (c) (declare (ignore c)) nil)))
        (dotimes (i 256)
          (incf sum (ignore-errors (+ i (logand s 15))))
          (incf sum (handler-case (+ i 1)
                      (r22-c-miss () -1)
                      (r22-c-hit (c) (r22-c-v c))))
          (incf sum (with-simple-restart (r22-skip "Skip step ~D" i)
                      (+ i 2))))
        (dotimes (i 32)
          (incf sum (handler-case (error 'r22-c-hit :v (+ i (logand s 7)))
                      (r22-c-miss () -1)
                      (type-error () -2)
                      (r22-c-hit (c) (r22-c-v c))))))
      (logand #xffffff sum)))

  ;; 92. make-condition compound, etypecase/ctypecase/check-type/assert
  (row22 "cond22/make-condition-compound-and-check-type-etypecase-ctypecase-assert" 50
    (let ((sum 0))
      (dotimes (i 32)
        (let ((x (svref ct-vec (mod (+ s i) 5))))
          (incf sum (etypecase x
                      ((and integer (satisfies evenp)) (+ x 10))
                      ((string 4) (char-code (char x 0)))
                      ((vector (unsigned-byte 8) 4) (aref x 0))
                      (integer (+ x 1))
                      (symbol 3)))
          (setf (aref ct-box 0) (+ i (logand s 15)))
          (check-type (aref ct-box 0) (integer 0 1000))
          (incf sum (aref ct-box 0)))
        (let ((p (if (zerop (logand i 7)) :bad i)))
          (handler-bind ((type-error (lambda (c) (declare (ignore c)) (store-value 11))))
            (incf sum (ctypecase p
                        ((and integer (satisfies evenp)) (+ p 2))
                        (integer (+ p 1))))))
        (let ((v (if (zerop (logand i 7)) -1 5)))
          (handler-bind ((error (lambda (c) (declare (ignore c)) (setf v 5) (continue))))
            (assert (> v 0) nil "need pos ~D" v))
          (incf sum v))
        (let ((mc (make-condition 'simple-warning :format-control "w~D" :format-arguments (list i))))
          (when (typep mc 'simple-warning) (incf sum 1))))
      (logand #xffffff sum)))

  ;; 93. psetf/shiftf/rotatef complex places & dynamic nth-value >= 16
  (row22 "cond22/psetf-shiftf-rotatef-complex-places-and-dyn-nth-value" 150
    (let ((sum 0) (w (logand #xffff (+ s #x1234))) (p 1) (q 2) (r 3) (u 4))
      (dotimes (i 64)
        (let ((b0 (if (evenp i) bs0 bs1))
              (b1 (if (evenp i) bs1 bs0)))
          (psetf (aref pf-a3 0 1 1) (+ i 1)
                 (gethash :a pf-ht) (+ i 2)
                 (slot-value pf-obj 'acc) (+ i 3)
                 (ldb b0 w) (logand #xff (+ i s))
                 (subseq pf-str 0 4) (if (evenp i) "WXYZ" "abcd"))
          (let ((old (shiftf (gethash :a pf-ht) (gethash :b pf-ht) (+ i 5))))
            (rotatef (ldb b0 w) (ldb b1 w))
            (rotatef (values p q) (values r u))
            (incf sum (+ old (aref pf-a3 0 1 1) (slot-value pf-obj 'acc) (logand w #xff)
                         (char-code (char pf-str 0)) p q
                         (nth-value (+ 14 (logand (+ s i) 5)) (r22-mv20 i)))))))
      (logand #xffffff sum)))

  ;; 94. loop into multi-acc, maximize into NIL bug [BUG], destructuring, typed with/in
  (row22 "loop22/into-multi-acc-destructuring-on-by-and-typed-with-in" 250
    (let* ((bug-check (loop for x in '(1 2 3) when (> x 10) maximize x into mx finally (return mx)))
           (f1 (loop with acc of-type double-float = 0.0d0
                     for x of-type double-float in dlist128
                     do (incf acc (* x 0.5d0))
                     finally (return acc)))
           (u1 (loop for i of-type (unsigned-byte 64) from 0 below 128
                     sum i of-type (unsigned-byte 64)))
           (r1 (loop named outer
                     for (a b . c) in alist64
                     for tail on alist64 by #'cddr
                     if (evenp (+ a s))
                       collect a into evens and sum (+ a b c) into esum and maximize c into emax
                     else
                       count t into odds and append (list a b) into odd-app and nconc (list c) into odd-nc and minimize a into omin
                     finally (return-from outer
                               (+ (length evens) esum (or emax 0) odds (length odd-app) (length odd-nc) (or omin 0)))))
           (r2 (loop for tail on alist64 by step2
                     when (cddar tail) sum it))
           (b1 (if (loop for i below 32 always (< i 40)) 1 0))
           (b2 (if (loop for i below 32 never (> i 40)) 2 0))
           (b3 (or (loop for i below 32 thereis (when (= i (logand s 31)) (+ i 10))) 0)))
      (logand #xffffff (+ (if (null bug-check) 10000 0) (truncate f1) (logand u1 #xffff) r1 r2 b1 b2 b3))))

  ;; 95. loop being hash-keys/hash-values sparse & package symbols with shadow
  (row22 "loop22/being-hash-keys-values-sparse-and-package-symbols-shadow" 200
    (let ((s1 (loop for key fixnum being the hash-keys of dense-ht using (hash-value v)
                    sum (+ key v)))
          (s2 (loop for v being the hash-values of sparse-ht using (hash-key key)
                    sum (+ v (length key))))
          (c1 (loop for sym being the present-symbols of child-pkg
                    sum (length (symbol-name sym))))
          (c2 (loop for sym being the external-symbols of parent-pkg
                    sum (length (symbol-name sym))))
          (c3 (loop for sym being the symbols of child-pkg
                    sum (length (symbol-name sym)))))
      (logand #xffffff (+ s1 s2 c1 c2 c3 (logand s 15))))))

;;; ============================================================================
;;; 8. EVAL22 & IO22 — Eval/Compile, Format, Reader, Printer, Streams, Pathnames (16 rows)
;;; ============================================================================

(defstruct r22-box (val 0))
(defun r22-box-get (b) (r22-box-val b))
(defun r22-box-put (b v) (setf (r22-box-val b) v))
(defsetf r22-box-get r22-box-put)
(defvar *r22-sm-cell* (cons 0 0))
(define-symbol-macro *r22-gsm* (car *r22-sm-cell*))
(defvar *r22-box* (make-r22-box :val 1))
(defvar *r22-v* (vector 10 20 30 40))
(defvar *r22-c* (cons #x55 9))
(defvar *r22-pl* (list :a 1 :b 2))

(defstruct r22-rec (a 1) (b 2) (c 3))
(defclass r22-unrd () ((tag :initarg :tag :reader r22-unrd-tag)))
(defmethod print-object ((obj r22-unrd) stream)
  (print-unreadable-object (obj stream :type t :identity nil)
    (format stream "tag=~D" (r22-unrd-tag obj))))

(setf (logical-pathname-translations "R22LOG")
      (list (list "**;*.*" "/tmp/r22/**/*.*")))

(let* ((ev-xs '(1 2 3 4 5 6 7 8))
       (long-ctrl (concatenate 'string
                    "header-prefix-0123456789-abcdefghijklmnopqrstuvwxyz-"
                    "middle-section-0123456789-abcdefghijklmnopqrstuvwxyz-"
                    "field-a=~A field-b=~D field-c=~X field-d=~,2F tail-end-xyz"))
       (dyn-just-ca "~26:@<~A~;~D~;~A~> | ~20:<~A~;~A~> | ~16@<~A~>")
       (dyn-just-ov "~<~%;; ~:;~A=~D~> ~<~%;; ~:;~A=~D~>")
       (fmtr-iter (formatter "~A=~D "))
       (fmtr-slow (formatter "~:D ~5R ~D item~:P~&~8,2G"))
       (dyn-up "~{~D~V,V^,~}")
       (sym-buf "alpha-one -42 :key-two beta-three -99999 :key-four (1 -2 3) gamma-five -7 :key-six delta-seven")
       (delim-buf "foo -12 :bar 34 baz -56 :qux ]")
       (cat-part1 "#| outer #| nested |# comment |# (alpha \"hello ")
       (cat-part2 "world\" #\\Newline #\\Tab #\\Backspace #\\Rubout -123)")
       (rt-down (let ((rt (copy-readtable nil))) (setf (readtable-case rt) :downcase) rt))
       (rt-inv  (let ((rt (copy-readtable nil))) (setf (readtable-case rt) :invert) rt))
       (rt-syn  (copy-readtable nil))
       (wide-chars-in (concatenate 'string "(" (string (code-char #x03b1))
                                   " #\\Newline #\\Space #\\Tab #\\Return #\\Page #\\Backspace #\\Rubout)"))
       (bang-in (concatenate 'string "! ignored comment" (string #\Newline) "(1 2 3)"))
       (syms-pr '(foo-bar baz-qux |MixedCase| :my-kw cl:car alpha-123))
       (cpx-arr (vector #C(1.5d0 -2.25d0) #C(-3.75f0 0.5f0) #C(1000000000000000000000 -2000000000000000000000)))
       (ext-arr (vector least-positive-normalized-double-float least-positive-normalized-single-float
                        most-positive-double-float most-positive-single-float))
       (pp-tbl (let ((tb (copy-pprint-dispatch nil)))
                 (set-pprint-dispatch 'integer (lambda (st x) (write x :stream st :pretty nil :base 16 :radix t)) 0 tb)
                 (set-pprint-dispatch 'string (lambda (st x) (write-char #\< st) (write-string x st) (write-char #\> st)) 0 tb)
                 tb))
       (pp-sup (let ((tb (copy-pprint-dispatch nil)))
                 (set-pprint-dispatch 'cons nil 0 tb)
                 tb))
       (pp-tree '(alpha 10 "hi" (20 30 "ok" beta) 40))
       (spec-m2 (make-array '(4 4) :element-type 'double-float :initial-element 1.25d0))
       (spec-u8 (make-array 16 :element-type '(unsigned-byte 8) :initial-element 7))
       (unrd-obj (make-instance 'r22-unrd :tag 99))
       (bin-path1 "/tmp/col-adv-r22-io-u8.bin")
       (bin-path2 "/tmp/col-adv-r22-io-u16.bin")
       (u8-buf (make-array 64 :element-type '(unsigned-byte 8) :initial-element 0))
       (u16-sv (let ((v (make-array 32))) (dotimes (i 32 v) (setf (svref v i) (+ 300 i)))))
       (u16-dst (make-array 32 :initial-element 0))
       (sv-dst (make-array 32 :initial-element #\Space))
       (ls-dst (make-list 16 :initial-element #\Space))
       (bs-dst (make-array 24 :element-type 'base-char :initial-element #\Space))
       (wide-ascii (let ((w (make-array 32 :element-type 'character :initial-element #\a)))
                     (dotimes (i 32 w) (setf (char w i) (code-char (+ 65 (mod i 26)))))))
       (ch-list (coerce "abcdefghijklmnopqrstuvwxyz012345" 'list))
       (pn-log-src (logical-pathname "R22LOG:SRC;CORE;MODULE.LISP"))
       (pn-log-def (logical-pathname "R22LOG:SRC;"))
       (pn-phys-up (make-pathname :directory '(:absolute "usr" "local" :up "bin" :wild) :name "foo" :type "lisp"))
       (pn-phys-def (make-pathname :directory '(:absolute "usr" "local"))))

  ;; 96. eval nested macrolet, defsetf, global symbol-macro, stored lambda with doc
  (row22 "eval22/eval-nested-macrolet-defsetf-global-smac-and-stored-lambda" 30
    (let ((r1 (eval `(let ((x ,s))
                       (macrolet ((add3 (a) `(+ ,a 3)))
                         (add3 x)))))
          (r2 (eval `(let ((b *r22-box*))
                       (setf (r22-box-get b) (+ ,s 4))
                       (r22-box-get b))))
          (r3 (eval `(progn
                       (setf *r22-gsm* (+ ,s 7))
                       (incf *r22-gsm* 2)
                       *r22-gsm*)))
          (r4 (eval `(let ((vv *r22-v*))
                       (setf (svref vv 3) (lambda (z) "doc" (+ z ,s)))
                       (funcall (svref vv 3) 5)))))
      (logand #xffffff (+ r1 r2 r3 r4))))

  ;; 97. eval shiftf, 3-place rotatef, nested ldb/mask-field, psetf ldb/getf
  (row22 "eval22/eval-shiftf-rotatef3-and-nested-ldb-mask-field-places" 40
    (setf (svref *r22-v* 0) 10 (svref *r22-v* 1) 20 (svref *r22-v* 2) 30
          (car *r22-c*) #x55 (getf *r22-pl* :a) 1)
    (let ((r1 (eval `(let ((vv *r22-v*))
                       (shiftf (svref vv 0) (svref vv 1) ,s))))
          (r2 (eval `(let ((vv *r22-v*))
                       (rotatef (svref vv 0) (svref vv 1) (svref vv 2))
                       (+ (svref vv 0) (svref vv 1) (svref vv 2)))))
          (r3 (eval `(let ((vv *r22-v*) (cc *r22-c*))
                       (setf (ldb (byte 4 4) (svref vv 0)) (logand ,s 15))
                       (setf (mask-field (byte 4 0) (car cc)) (logand ,s 15))
                       (+ (svref vv 0) (car cc)))))
          (r4 (eval `(let ((x 0) (p *r22-pl*))
                       (psetf (ldb (byte 4 0) x) (logand ,s 15)
                              (getf p :a) (+ ,s 3))
                       (+ x (getf p :a))))))
      (logand #xffffff (+ r1 r2 r3 r4))))

  ;; 98. eval loop named/initially/on-by/append-into/unless/minimize/thereis/never
  (row22 "eval22/eval-loop-on-append-minimize-thereis-never-initially-named" 25
    (let ((r1 (eval `(let ((n ,s))
                       (loop named r22-lp
                             with base = 2
                             initially (incf base n)
                             for tail on ',ev-xs by #'cddr
                             for m = 1 then (+ m 3)
                             append (list (+ (car tail) m base)) into out
                             finally (return-from r22-lp (+ (length out) (car out) (car (last out))))))))
          (r2 (eval `(let ((n ,s))
                       (loop for x in ',ev-xs
                             unless (oddp x)
                             minimize (+ x n)))))
          (r3 (eval `(let ((n ,s))
                       (or (loop for x in ',ev-xs thereis (and (> x 5) (+ x n))) 0))))
          (r4 (eval `(if (loop for x in ',ev-xs never (< x 0)) ,s 0))))
      (logand #xffffff (+ r1 r2 r3 r4))))

  ;; 99. eval catch/throw across unwind-protect, with-condition-restarts, with-compilation-unit
  (row22 "eval22/eval-catch-throw-unwind-protect-with-cond-restarts-and-comp-unit" 30
    (let ((r1 (eval `(let ((cleanup 0))
                       (let ((val (catch 'r22-tag
                                    (unwind-protect
                                         (progn (incf cleanup 10)
                                                (throw 'r22-tag (+ ,s 42)))
                                      (incf cleanup 7)))))
                         (+ val cleanup)))))
          (r2 (eval `(let ((c (make-condition 'simple-error :format-control "e")))
                       (with-condition-restarts c nil
                         (multiple-value-call (lambda (a b c d e f) (+ a b c d e f))
                           (values ,s 1) (values 2 3) (values 4 5))))))
          (r3 (eval `(with-compilation-unit ()
                       (let ((x ,s))
                         (locally (declare (fixnum x))
                           (+ x 11)))))))
      (logand #xffffff (+ r1 r2 r3))))

  ;; 100. compile declared lambdas & alternating named function recompilation
  (row22 "eval22/compile-declared-lambdas-and-named-function-recompilation" 20
    (let* ((f1 (compile nil `(lambda (x y)
                               (declare (type fixnum x y))
                               (+ (* x ,(+ s 3)) y))))
           (f2 (compile nil `(lambda (x)
                               (declare (type fixnum x))
                               (let ((a (+ x ,s)))
                                 (cond ((< a 10) (+ a 1))
                                       ((< a 20) (+ a 2))
                                       (t (+ a 3)))))))
           (n1 (compile 'r22-named-a `(lambda (x) (+ x ,s))))
           (n2 (compile 'r22-named-b `(lambda (x) (* x ,(+ 1 (logand s 7)))))))
      (logand #xffffff (+ (funcall f1 4 5) (funcall f2 12)
                          (funcall n1 9) (funcall n2 6)))))

  ;; 101. format >128-byte dynamic control, ~Newline, synonym-stream
  (row22 "io22/format-long-dyn-ctrl-over-128-tilde-newline-and-synonym-stream" 200
    (let* ((s1 (format nil long-ctrl "alpha" s (+ s 255) (+ 1.25d0 (* s 0.25d0))))
           (s2 (format nil "line1=~D ~
                            line2=~A ~:
                            line3=~D ~@
                            line4=~A" s "beta" (+ s 1) "gamma"))
           (os (make-string-output-stream))
           (*r22-syn* os)
           (syn (make-synonym-stream '*r22-syn*)))
      (declare (special *r22-syn*))
      (format syn long-ctrl "delta" (+ s 2) (+ s 16) (+ 2.5d0 (* s 0.25d0)))
      (logand #xffffff (+ (sdigest22 s1) (sdigest22 s2) (sdigest22 (get-output-stream-string os))))))

  ;; 102. format justify ~:@< ~:< ~@< and conditional overflow ~<prefix~:;seg~>
  (row22 "io22/format-justify-colon-at-and-conditional-overflow-prefix" 150
    (let* ((s1 (format nil "~26:@<~A~;~D~;~A~> | ~20:<~A~;~A~> | ~16@<~A~>"
                       "left" s "right" "aa" "bb" "mid"))
           (s2 (format nil dyn-just-ca "left" s "right" "aa" "bb" "mid"))
           (s3 (format nil dyn-just-ov "first-key" s "second-key" (+ s 1))))
      (logand #xffffff (+ (sdigest22 s1) (sdigest22 s2) (sdigest22 s3)))))

  ;; 103. format ~@{~} formatter O(N^2), ~V,V^, interpreted formatter fallback
  (row22 "io22/format-at-iter-formatter-o-n2-up-params-and-interpreted-formatter" 200
    (let* ((s1 (format nil "~@{~}" fmtr-iter 'a s 'b (+ s 1) 'c (+ s 2) 'd (+ s 3)
                       'e (+ s 4) 'f (+ s 5) 'g (+ s 6) 'h (+ s 7)))
           (s2 (format nil dyn-up (list 1 1 2 2 1 2 3 2 2 4 1 2)))
           (s3 (with-output-to-string (out)
                 (funcall fmtr-slow out (+ 123456 s) (+ 42 s) (+ 1 (logand s 1))
                          (+ 12.625d0 (* s 0.25d0))))))
      (logand #xffffff (+ (sdigest22 s1) (sdigest22 s2) (sdigest22 s3)))))

  ;; 104. format general ~w,d,eG branches & ~C/~:C/~@C named chars
  (row22 "io22/format-general-g-width-prec-exp-branches-and-tilde-c-named" 200
    (let* ((d-fix (+ 12.345d0 (* s 0.25d0)))
           (d-exp (+ 1.23456d-7 (* s 1.0d-9)))
           (d-big (+ 9.87654d9 (* s 1234.0d0)))
           (s1 (format nil "~12,4G | ~12,4,2@G | ~10,3G" d-fix d-exp d-big))
           (s2 (format nil "~C ~:C ~@C ~:C ~@C" #\A #\Space #\Newline #\Tab #\Backspace)))
      (logand #xffffff (+ (sdigest22 s1) (sdigest22 s2)))))

  ;; 105. read-from-string >32-char token loop, read-delimited-list, concatenated-stream read
  (row22 "io22/read-from-string-loop-syms-neg-ints-delimited-list-and-concat-read" 150
    (let ((pos 0) (len (length sym-buf)) (acc (logand s 255)))
      (loop while (< pos len) do
        (multiple-value-bind (v next) (read-from-string sym-buf nil :eof :start pos)
          (when (eq v :eof) (return))
          (setq pos next)
          (setq acc (logand #xffffff (+ acc (cond ((integerp v) (abs v))
                                                  ((symbolp v) (length (symbol-name v)))
                                                  ((consp v) (length v))
                                                  (t 1)))))))
      (let* ((dl (with-input-from-string (in delim-buf) (read-delimited-list #\] in)))
             (cat (make-concatenated-stream (make-string-input-stream cat-part1)
                                            (make-string-input-stream cat-part2)))
             (cr (read cat)))
        (logand #xffffff (+ acc (length dl) (abs (second dl)) (length cr)
                            (char-code (third cr)) (abs (seventh cr)))))))

  ;; 106. read :downcase readtable, #0A, #S, wide named chars, set-syntax-from-char
  (row22 "io22/read-downcase-rt-sharp-0a-struct-wide-named-chars-and-set-syntax" 200
    (set-syntax-from-char #\! #\; rt-syn)
    (let* ((r1 (let ((*readtable* rt-down))
                 (read-from-string "(Alpha BETA mixed-Case |KEEP| :Kw)")))
           (r2 (read-from-string "#0A42"))
           (r3 (read-from-string "#S(R22-REC :A 11 :B 22 :C 33)"))
           (r4 (read-from-string wide-chars-in))
           (r5 (let ((*readtable* rt-syn)) (read-from-string bang-in))))
      (logand #xffffff (+ s (sdigest22 (symbol-name (first r1))) (sdigest22 (symbol-name (second r1)))
                          (aref r2) (+ (r22-rec-a r3) (r22-rec-b r3) (r22-rec-c r3))
                          (char-code (second r4)) (char-code (eighth r4)) (length r5)))))

  ;; 107. printer :invert/:downcase readtable symbols, complex floats/bignums, extreme floats
  (row22 "io22/printer-invert-downcase-rt-symbols-complex-floats-and-extreme-floats" 150
    (let* ((s1 (let ((*readtable* rt-inv) (*print-pretty* nil)) (prin1-to-string syms-pr)))
           (s2 (let ((*readtable* rt-down) (*print-case* :capitalize) (*print-pretty* nil)) (prin1-to-string syms-pr)))
           (s3 (with-output-to-string (st)
                 (dotimes (i 3) (write-string (prin1-to-string (svref cpx-arr i)) st) (write-char #\Space st))))
           (s4 (with-output-to-string (st)
                 (dotimes (i 4) (prin1 (svref ext-arr i) st) (write-char #\Space st)))))
      (logand #xffffff (+ (sdigest22 s1) (sdigest22 s2) (if (> (length s3) 20) 1 0) (if (> (length s4) 20) 2 0) s))))

  ;; 108. printer pprint-dispatch typep/suppressed, pretty typed arrays, unreadable-object
  (row22 "io22/printer-pprint-dispatch-typep-suppressed-typed-arrays-and-unreadable" 120
    (let* ((s1 (let ((*print-pprint-dispatch* pp-tbl) (*print-pretty* t)) (write-to-string pp-tree)))
           (s2 (let ((*print-pprint-dispatch* pp-sup) (*print-pretty* t)) (write-to-string pp-tree)))
           (s3 (let ((*print-pretty* t) (*print-right-margin* 36))
                 (with-output-to-string (st) (write spec-m2 :stream st) (write spec-u8 :stream st))))
           (s4 (let ((*print-array* nil)) (prin1-to-string spec-m2)))
           (s5 (prin1-to-string unrd-obj)))
      (logand #xffffff (+ (sdigest22 s1) (sdigest22 s2) (if (> (length s3) 20) 4 0)
                          (if (> (length s4) 2) 8 0) (if (search "tag=99" s5) 16 0) s))))

  ;; 109. binary :direction :io file-position, u16 read/write-sequence sv, file-length
  (row22 "io22/streams-binary-io-file-position-u16-rw-seq-sv-list-and-file-len" 20
    (unwind-protect
         (let ((acc (logand s 255)))
           (with-open-file (st bin-path1 :direction :io :if-exists :supersede
                               :if-does-not-exist :create :element-type '(unsigned-byte 8))
             (dotimes (i 64) (setf (aref u8-buf i) (logand (+ i s) 255)))
             (write-sequence u8-buf st)
             (finish-output st)
             (let ((fl (file-length st)))
               (dotimes (j 8)
                 (file-position st (* j 4))
                 (let ((p (file-position st))
                       (b (read-byte st)))
                   (incf acc (+ p b))))
               (file-position st 0)
               (write-byte (logand (+ s 9) 255) st)
               (file-position st 0)
               (incf acc (+ fl (read-byte st)))))
           (with-open-file (st bin-path2 :direction :io :if-exists :supersede
                               :if-does-not-exist :create :element-type '(unsigned-byte 16))
             (write-sequence u16-sv st)
             (file-position st 0)
             (let ((n (read-sequence u16-dst st)))
               (incf acc (+ n (svref u16-dst 0) (svref u16-dst 31)))))
           (logand #xffffff acc))
      (ignore-errors (delete-file bin-path1))
      (ignore-errors (delete-file bin-path2))))

  ;; 110. concat/echo read-sequence sv/list, wide->base read-seq, HOF stream preds
  (row22 "io22/streams-concat-echo-rw-seq-sv-list-wide-bs-and-higher-order-preds" 200
    (let* ((s1 (make-string-input-stream "abcdefghij"))
           (s2 (make-string-input-stream "klmnopqrst"))
           (s3 (make-string-input-stream "uvwxyz012345"))
           (cat1 (make-concatenated-stream s1 s2 s3))
           (eo (make-string-output-stream))
           (ec (make-echo-stream (make-string-input-stream "0123456789abcdef") eo))
           (b1 (make-string-output-stream))
           (b2 (make-string-output-stream))
           (bc (make-broadcast-stream b1 b2))
           (st-list (list cat1 ec bc b1 b2))
           (ho-bits (+ (if (every #'open-stream-p st-list) 1 0)
                       (count-if #'input-stream-p st-list)
                       (* 4 (count-if #'output-stream-p st-list))
                       (count-if #'identity (mapcar #'stream-element-type st-list))))
           (n1 (read-sequence sv-dst cat1 :start 0 :end 32))
           (n2 (read-sequence ls-dst ec :start 0 :end 16))
           (n3 (with-input-from-string (wi wide-ascii)
                 (read-sequence bs-dst wi :start 0 :end 24)))
           (cat2 (make-concatenated-stream
                  (make-string-input-stream "part-one-")
                  (make-string-input-stream "part-two")
                  (make-string-input-stream (concatenate 'string "-part-three" (string #\Newline) "next"))))
           (ln (read-line cat2)))
      (clear-input cat2)
      (write-sequence ch-list bc :start 2 :end 26)
      (let ((res (logand #xffffff (+ ho-bits n1 n2 n3
                                     (char-code (svref sv-dst 15)) (char-code (nth 5 ls-dst))
                                     (char-code (char bs-dst 10)) (sdigest22 ln)
                                     (sdigest22 (get-output-stream-string b1))
                                     (sdigest22 (get-output-stream-string eo)) s))))
        (mapc #'close st-list)
        (close cat2)
        res)))

  ;; 111. pathnames make-pathname default host bug [BUG], enough-namestring, translate-logical
  (row22 "io22/pathnames-make-default-host-bug-enough-logical-wild-and-translate" 250
    (let* ((host-ok
             (let ((*default-pathname-defaults* pn-log-def))
               (let ((p-c (make-pathname :name "FOO"))
                     (p-d (apply #'make-pathname '(:name "FOO"))))
                 (+ (if (equal (pathname-host p-c) (pathname-host *default-pathname-defaults*)) 1 0)
                    (if (equal (pathname-host p-d) (pathname-host *default-pathname-defaults*)) 2 0)))))
           (en1 (enough-namestring pn-log-src pn-log-def))
           (en2 (enough-namestring pn-phys-up pn-phys-def))
           (tr (translate-logical-pathname pn-log-src)))
      (logand #xffffff (+ host-ok (if (plusp (length en1)) 4 0) (if (plusp (length en2)) 8 0)
                          (sdigest22 (string-downcase (pathname-name tr)))
                          (sdigest22 (string-downcase (pathname-type tr))) s)))))

(dolist (b (nreverse *adv-benches*))
  (adv-run (car b) (cdr b)))
