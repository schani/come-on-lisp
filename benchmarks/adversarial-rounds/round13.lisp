;;;; Adversarial micro-benchmarks, round 13: COL, SBCL and compiled CLISP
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

(defmacro repeat13 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row13 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat13 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun bstr13 (s)
  (make-array (length s) :element-type 'base-char :initial-contents s))

(defun wstr13 (s)
  (make-array (length s) :element-type 'character :initial-contents s))

(defun fold13 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest13 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest13 (s)
  (let ((h (length s)))
    (dotimes (i (min 64 (length s)) (logand #xffffff h))
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. Compiler, Types, Control Flow, Regalloc & Codegen (comp13/) — 9 rows
;;; ============================================================================

(defparameter *cp13-f64*
  (let ((v (make-array 512 :element-type 'double-float)))
    (dotimes (i 512 v)
      (setf (aref v i) (- (* 0.375d0 i) 95.125d0)))))

(defparameter *cp13-f32*
  (let ((v (make-array 512 :element-type 'single-float)))
    (dotimes (i 512 v)
      (setf (aref v i) (- (* 0.25f0 i) 63.5f0)))))

(defparameter *cp13-u64-a*
  (let ((v (make-array 256 :element-type '(unsigned-byte 64))))
    (dotimes (i 256 v)
      (setf (aref v i) (logand #xffffffffffffffff (+ #x9123456789abcdef (* i #x0305070b0d111317)))))))

(defparameter *cp13-u64-b*
  (let ((v (make-array 256 :element-type '(unsigned-byte 64))))
    (dotimes (i 256 v)
      (setf (aref v i) (logand #xffffffffffffffff (+ #x82468ace13579bdf (* i #x0102030405060708)))))))

(defstruct cp13-rec (x 0 :type fixnum) (y 0 :type fixnum))
(defstruct (cp13-boa (:constructor make-cp13-boa (a b &aux (sum (+ a b)) (diff (- a b)))))
  (a 0 :type fixnum)
  (b 0 :type fixnum)
  (sum 0 :type fixnum)
  (diff 0 :type fixnum))

(defparameter *cp13-recs*
  (let ((v (make-array 64)))
    (dotimes (i 64 v) (setf (aref v i) (make-cp13-rec :x i :y (* i 3))))))

(defparameter *cp13-f64-vecs*
  (let ((v (make-array 16)))
    (dotimes (i 16 v)
      (setf (aref v i) (make-array 4 :element-type 'double-float :initial-element (float i 1d0))))))

(defun cp13-catch-f64 (v seed)
  (declare (type (simple-array double-float (*)) v) (type fixnum seed))
  (let ((sum (float seed 1d0)) (cnt 0))
    (declare (type double-float sum) (type fixnum cnt))
    (catch 'cp13-abort
      (dotimes (i 512)
        (let ((x (aref v i)))
          (incf sum (* x 1.001d0))
          (incf cnt))))
    (+ (fdigest13 sum) cnt)))

(row13 "comp13/catch-outer-mutated-f64-cell-boxing" 3000
  (cp13-catch-f64 *cp13-f64* s))

(defun cp13-opt-tco-f64 (v i n &optional (acc 0d0))
  (declare (type (simple-array double-float (*)) v)
           (type fixnum i n) (type double-float acc))
  (if (>= i n)
      acc
      (cp13-opt-tco-f64 v (1+ i) n (+ acc (* (aref v i) 0.5d0)))))

(defun cp13-opt-tco-fix (n &optional (acc 0))
  (declare (type fixnum n acc))
  (if (<= n 0)
      acc
      (cp13-opt-tco-fix (1- n) (logand #xffffff (+ (* acc 3) n)))))

(row13 "comp13/self-tco-optional-acc-f64" 3000
  (logand #xffffff (+ (fdigest13 (cp13-opt-tco-f64 *cp13-f64* 0 512 (float s 1d0)))
                      (cp13-opt-tco-fix 256 s))))

(defun cp13-logcount-bits (va vb seed)
  (declare (type (simple-array (unsigned-byte 64) (*)) va vb) (type fixnum seed))
  (let ((acc 0) (f1 (+ #x12345678 seed)) (f2 (+ #x23456789 (* seed 3))))
    (declare (type fixnum acc f1 f2))
    (dotimes (i 256 acc)
      (let ((a (aref va i)) (b (aref vb i)))
        (declare (type (unsigned-byte 64) a b))
        (incf acc (logcount (ldb (byte 16 8) a)))
        (incf acc (logcount (mask-field (byte 12 4) b)))
        (incf acc (logcount (logand a b)))
        (incf acc (logcount (logand f1 f2)))
        (setq f1 (logand #x3fffffff (+ f1 17))
              f2 (logand #x3fffffff (+ f2 31)))))))

(row13 "comp13/logcount-ldb-and-logand-rtcall" 4000
  (cp13-logcount-bits *cp13-u64-a* *cp13-u64-b* s))

(defun cp13-u64-logtest-eql (va vb recs fvecs seed)
  (declare (type (simple-array (unsigned-byte 64) (*)) va vb)
           (type simple-vector recs fvecs) (type fixnum seed))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let* ((a (aref va i))
             (b (aref vb (logand (+ i seed) 255)))
             (r1 (svref recs (logand i 63)))
             (r2 (svref recs (logand (+ i seed) 63)))
             (fv1 (svref fvecs (logand i 15)))
             (fv2 (svref fvecs (logand (+ i seed) 15))))
        (declare (type (unsigned-byte 64) a b)
                 (type cp13-rec r1 r2)
                 (type (simple-array double-float (*)) fv1 fv2))
        (when (logtest a b) (incf acc 1))
        (when (eql a b) (incf acc 2))
        (when (eql r1 r2) (incf acc 4))
        (when (eql fv1 fv2) (incf acc 8))))))

(row13 "comp13/u64-logtest-and-eql-boxing" 3000
  (cp13-u64-logtest-eql *cp13-u64-a* *cp13-u64-b* *cp13-recs* *cp13-f64-vecs* s))

(defun cp13-labels-mvb-multi (v seed)
  (declare (type (simple-array double-float (*)) v) (type fixnum seed))
  (labels ((mvb-loop (i n acc)
             (declare (type fixnum i n) (type double-float acc))
             (if (>= i n)
                 acc
                 (multiple-value-bind (q r) (truncate (+ i seed) 7)
                   (declare (type fixnum q r))
                   (mvb-loop (1+ i) n (+ acc (aref v i) (float (+ q r) 1d0))))))
           (ev (i n acc)
             (declare (type fixnum i n) (type double-float acc))
             (if (>= i n) acc (od (1+ i) n (+ acc (aref v i)))))
           (od (i n acc)
             (declare (type fixnum i n) (type double-float acc))
             (if (>= i n) acc (ev (1+ i) n (- acc (* 0.5d0 (aref v i)))))))
    (let ((r1 (mvb-loop 0 256 0d0))
          (r2 (ev 0 256 0d0))
          (r3 (ev 128 384 (float seed 1d0))))
      (logand #xffffff (+ (fdigest13 r1) (fdigest13 r2) (fdigest13 r3))))))

(row13 "comp13/labels-contify-mvb-and-multi-call" 2500
  (cp13-labels-mvb-multi *cp13-f64* s))

(defparameter *cp13-chars* (bstr13 "aB3f9E0cD71234567890abcdefABCDEF"))
(defparameter *cp13-strs*
  (vector (bstr13 "alpha") (bstr13 "beta") (bstr13 "alpha") (bstr13 "gamma")))

(defun cp13-funcall-cm (cs strs seed)
  (declare (type simple-base-string cs) (type simple-vector strs) (type fixnum seed))
  (let ((acc 0) (len (length cs)))
    (declare (type fixnum acc len))
    (dotimes (i 128 acc)
      (let* ((c (schar cs (logand (+ i seed) (1- len))))
             (u (funcall #'char-upcase c))
             (d (or (funcall #'digit-char-p c 16) 0))
             (b (funcall #'ldb (byte 8 4) (+ (* i 37) seed)))
             (m (funcall #'logandc2 (+ i seed 255) 15))
             (eqp (funcall #'string= (svref strs (logand i 3)) (svref strs (logand (+ i 2) 3)))))
        (declare (type fixnum d b m))
        (setq acc (logand #xffffff (+ acc (char-code u) d b m (if eqp 1 0))))))))

(row13 "comp13/funcall-known-cm-fn" 4000
  (cp13-funcall-cm *cp13-chars* *cp13-strs* s))

(declaim (inline cp13-aux-f64 cp13-flet-f64))
(defun cp13-aux-f64 (x y &aux (s (+ x y)) (d (- x y)))
  (declare (type double-float x y s d))
  (+ (* s 0.75d0) (* d 0.25d0)))

(defun cp13-flet-f64 (x y)
  (declare (type double-float x y))
  (flet ((sq (z) (declare (type double-float z)) (* z z)))
    (+ (sq x) (* 0.5d0 (sq y)))))

(defun cp13-inline-runner (v seed)
  (declare (type (simple-array double-float (*)) v) (type fixnum seed))
  (let ((acc 0d0) (csum 0))
    (declare (type double-float acc) (type fixnum csum))
    (dotimes (i 256)
      (let* ((x (aref v i))
             (y (aref v (logand (+ i seed) 511)))
             (obj (make-cp13-boa i seed)))
        (incf acc (+ (cp13-aux-f64 x y) (cp13-flet-f64 x 0.25d0)))
        (incf csum (+ (cp13-boa-sum obj) (cp13-boa-diff obj)))))
    (logand #xffffff (+ (fdigest13 acc) csum))))

(row13 "comp13/inline-defun-aux-and-local-flet" 2000
  (cp13-inline-runner *cp13-f64* s))

(deftype cp13-small-pos () '(integer 0 1000))
(defparameter *cp13-tc-vec*
  (vector 42 -7 :foo 'bar 3.5d0 2.5f0 (bstr13 "hi") #C(1.0d0 2.0d0)
          (make-cp13-rec :x 5 :y 6) (cons 1 2) #*1010 (vector 1 2)))

(defun cp13-typecase-test (vec seed)
  (declare (type simple-vector vec) (type fixnum seed))
  (let ((acc 0) (n (length vec)))
    (declare (type fixnum acc n))
    (dotimes (i 128 acc)
      (let* ((x (svref vec (mod (+ i seed) n)))
             (v1 (typecase x
                   (cp13-small-pos (+ x 1))
                   (keyword 2)
                   (symbol 3)
                   (double-float 4)
                   (single-float 5)
                   (simple-base-string (length x))
                   ((complex double-float) 7)
                   (cp13-rec (cp13-rec-x x))
                   (cons (car x))
                   (vector (length x))
                   (integer (- x))
                   (t 99)))
             (v2 (ctypecase x
                   (fixnum (+ x 3))
                   (keyword 11)
                   (symbol 13)
                   (double-float 17)
                   (single-float 19)
                   (string (length x))
                   (complex 23)
                   (cp13-rec (cp13-rec-y x))
                   (cons (cdr x))
                   (vector (length x))
                   (t 29))))
        (setq acc (logand #xffffff (+ acc (the fixnum v1) (the fixnum v2))))))))

(row13 "comp13/typecase-deftype-keyword-and-ctypecase" 3000
  (cp13-typecase-test *cp13-tc-vec* s))

(defparameter *cp13-case-tokens*
  (vector :a :b :c :d :e :f :g :h
          #\a #\b #\c #\d #\e #\f #\g #\h
          10 20 30 40 50 60 70 80))

(defun cp13-case-and-float-ops (toks f64v f32v seed)
  (declare (type simple-vector toks)
           (type (simple-array double-float (*)) f64v)
           (type (simple-array single-float (*)) f32v)
           (type fixnum seed))
  (let ((acc 0) (fsum 0f0) (dsum 0d0))
    (declare (type fixnum acc) (type single-float fsum) (type double-float dsum))
    (dotimes (i 256)
      (let ((k (svref toks (mod (+ i seed) 24)))
            (d (aref f64v i))
            (f (aref f32v i)))
        (incf acc (the fixnum
                       (case k
                         (:a 1) (:b 2) (:c 3) (:d 4) (:e 5) (:f 6) (:g 7) (:h 8)
                         (#\a 9) (#\b 10) (#\c 11) (#\d 12) (#\e 13) (#\f 14) (#\g 15) (#\h 16)
                         (10 17) (20 18) (30 19) (40 20) (50 21) (60 22) (70 23) (80 24)
                         (otherwise 0))))
        (incf fsum (+ (float d 1f0) (signum f)))
        (incf dsum (signum d))))
    (logand #xffffff (+ acc (fdigest13 fsum) (fdigest13 dsum)))))

(row13 "comp13/case-3way-and-f64-to-f32-signum" 3000
  (cp13-case-and-float-ops *cp13-case-tokens* *cp13-f64* *cp13-f32* s))

;;; ============================================================================
;;; 2. Arrays, Multi-Dim, Displaced, Adjustable & Bit-Vectors (arr13/) — 8 rows
;;; ============================================================================

(defparameter *ar13-s16* (make-array 256 :element-type '(signed-byte 16) :adjustable t :initial-element 0))
(defparameter *ar13-c128* (make-array 256 :element-type '(complex double-float) :adjustable t :initial-element #C(0d0 0d0)))
(defparameter *ar13-c64* (make-array 256 :element-type '(complex single-float) :adjustable t :initial-element #C(0f0 0f0)))
(defparameter *ar13-u2* (make-array 256 :element-type '(unsigned-byte 2) :adjustable t :initial-element 0))
(dotimes (i 256)
  (setf (aref *ar13-s16* i) (- (* i 17) 2000)
        (aref *ar13-c128* i) (complex (float i 1d0) (* 0.5d0 i))
        (aref *ar13-c64* i) (complex (float i 1f0) (* 0.25f0 i))
        (aref *ar13-u2* i) (logand i 3)))

(defun ar13-typed-nonsimple (vs vc128 vc64 vu2 seed)
  (declare (type (vector (signed-byte 16)) vs)
           (type (vector (complex double-float)) vc128)
           (type (vector (complex single-float)) vc64)
           (type (vector (unsigned-byte 2)) vu2)
           (type fixnum seed))
  (let ((acc 0) (dsum 0d0))
    (declare (type fixnum acc) (type double-float dsum))
    (dotimes (i 256)
      (let ((sv (aref vs i))
            (c1 (aref vc128 i))
            (c2 (aref vc64 i))
            (u (aref vu2 i)))
        (setf (aref vs i) (if (< sv 30000) (+ sv 1) (- sv 30000)))
        (setf (aref vc128 i) (complex (+ (realpart c1) 0.25d0) (imagpart c1)))
        (setf (aref vc64 i) (complex (+ (realpart c2) 0.5f0) (imagpart c2)))
        (setf (aref vu2 i) (logand (+ u seed 1) 3))
        (incf acc (+ sv u))
        (incf dsum (+ (realpart c1) (float (realpart c2) 1d0)))))
    (logand #xffffff (+ acc (fdigest13 dsum)))))

(row13 "arr13/typed-1d-nonsimple-s16-c128-c64-u2" 1500
  (ar13-typed-nonsimple *ar13-s16* *ar13-c128* *ar13-c64* *ar13-u2* s))

(defparameter *ar13-adj-f64*
  (let ((v (make-array 512 :element-type 'double-float :adjustable t :initial-element 0d0)))
    (dotimes (i 512 v) (setf (aref v i) (* 0.5d0 i)))))
(defparameter *ar13-disp-f64*
  (make-array 256 :element-type 'double-float :displaced-to *ar13-adj-f64* :displaced-index-offset 64))
(defparameter *ar13-adj-u8*
  (let ((v (make-array 512 :element-type '(unsigned-byte 8) :adjustable t :initial-element 0)))
    (dotimes (i 512 v) (setf (aref v i) (logand i 255)))))
(defparameter *ar13-disp-2d-u8*
  (make-array '(16 16) :element-type '(unsigned-byte 8) :displaced-to *ar13-adj-u8* :displaced-index-offset 32))
(defparameter *ar13-adj-bit*
  (let ((v (make-array 512 :element-type 'bit :adjustable t :initial-element 0)))
    (dotimes (i 512 v) (setf (aref v i) (logand i 1)))))
(defparameter *ar13-disp-2d-bit*
  (make-array '(16 16) :element-type 'bit :displaced-to *ar13-adj-bit* :displaced-index-offset 16))

(defun ar13-chained-disp (df du db seed)
  (let ((acc 0) (dsum 0d0))
    (declare (type fixnum acc) (type double-float dsum))
    (dotimes (i 256)
      (let ((x (aref df i)))
        (setf (aref df i) (+ x 0.125d0))
        (incf dsum (row-major-aref df i))))
    (dotimes (r 16)
      (dotimes (c 16)
        (let ((b (aref du r c))
              (bt (bit db r c)))
          (setf (aref du r c) (logand (+ b seed 1) 255))
          (setf (bit db r c) (logxor bt 1))
          (incf acc (+ b bt)))))
    (logand #xffffff (+ acc (fdigest13 dsum)))))

(row13 "arr13/chained-displaced-to-adjustable-aref" 2000
  (ar13-chained-disp *ar13-disp-f64* *ar13-disp-2d-u8* *ar13-disp-2d-bit* s))

(defparameter *ar13-4d-f64*
  (make-array '(4 4 4 4) :element-type 'double-float :adjustable t :initial-element 1.25d0))
(defparameter *ar13-4d-bit*
  (make-array '(4 4 4 4) :element-type 'bit :initial-element 0))

(defun ar13-4d-rw (a4 b4 seed)
  (let ((acc 0) (dsum 0d0))
    (declare (type fixnum acc) (type double-float dsum))
    (dotimes (i 4)
      (dotimes (j 4)
        (dotimes (k 4)
          (dotimes (l 4)
            (let ((x (aref a4 i j k l))
                  (bt (sbit b4 i j k l)))
              (setf (aref a4 i j k l) (+ x 0.25d0))
              (setf (sbit b4 i j k l) (logxor bt (logand (+ l seed) 1)))
              (incf dsum x)
              (incf acc (bit b4 i j k l)))))))
    (logand #xffffff (+ acc (fdigest13 dsum)))))

(row13 "arr13/4d-aref-setf-and-4d-bit-sbit" 1500
  (ar13-4d-rw *ar13-4d-f64* *ar13-4d-bit* s))

(defparameter *ar13-adj-2d* (make-array '(16 16) :element-type 'double-float :adjustable t :initial-element 1d0))
(defparameter *ar13-adj-bv* (make-array 256 :element-type 'bit :adjustable t :initial-element 1))
(defparameter *ar13-adj-u2* (make-array 128 :element-type '(unsigned-byte 2) :adjustable t :initial-element 2))
(defparameter *ar13-adj-fp* (make-array 64 :element-type '(unsigned-byte 32) :adjustable t :fill-pointer 32 :initial-element 7))

(row13 "arr13/adjust-array-2d-and-1d-bit-u2-fp" 2400
  (let ((grow (evenp k)))
    (adjust-array *ar13-adj-2d* (if grow '(24 24) '(16 16)) :initial-element 2.5d0)
    (adjust-array *ar13-adj-bv* (if grow 512 256) :initial-element 0)
    (adjust-array *ar13-adj-u2* (if grow 256 128) :initial-element 1)
    (adjust-array *ar13-adj-fp* (if grow 128 64) :fill-pointer (if grow 48 24) :initial-element 9)
    (+ (array-total-size *ar13-adj-2d*)
       (length *ar13-adj-bv*)
       (length *ar13-adj-u2*)
       (fill-pointer *ar13-adj-fp*))))

(defparameter *ar13-rows-f64*
  (loop for i below 8 collect (loop for j below 8 collect (float (+ (* i 8) j) 1d0))))
(defparameter *ar13-rows-u8*
  (loop for i below 8 collect (loop for j below 8 collect (logand (+ (* i 13) j) 255))))
(defparameter *ar13-list-u15* (loop for i below 64 collect (logand (* i 257) 32767)))

(row13 "arr13/make-array-2d-init-contents-and-narrow" 1500
  (let ((m1 (make-array '(8 8) :element-type 'double-float :initial-contents *ar13-rows-f64*))
        (m2 (make-array '(8 8) :element-type '(unsigned-byte 8) :initial-contents *ar13-rows-u8*))
        (v15 (make-array 64 :element-type '(unsigned-byte 15) :initial-contents *ar13-list-u15*))
        (m15 (make-array '(8 8) :element-type '(unsigned-byte 15) :initial-element s)))
    (setf (aref m15 3 4) (+ s 100))
    (logand #xffffff (+ (fdigest13 (aref m1 7 7))
                        (aref m2 5 6)
                        (aref v15 (logand s 63))
                        (aref m15 3 4)))))

(defparameter *ar13-vp-u15* (make-array 256 :element-type '(unsigned-byte 15) :fill-pointer 0))
(defparameter *ar13-vpe-f64* (make-array 256 :element-type 'double-float :adjustable t :fill-pointer 0))
(defparameter *ar13-vpe-c64* (make-array 256 :element-type '(complex single-float) :adjustable t :fill-pointer 0))
(defparameter *ar13-vpe-s64* (make-array 256 :element-type '(signed-byte 64) :adjustable t :fill-pointer 0))

(row13 "arr13/vector-push-specialized-and-vpe-ext" 1500
  (setf (fill-pointer *ar13-vp-u15*) 0
        (fill-pointer *ar13-vpe-f64*) 0
        (fill-pointer *ar13-vpe-c64*) 0
        (fill-pointer *ar13-vpe-s64*) 0)
  (let ((acc 0) (hi (+ #x5000000000000000 s)))
    (dotimes (i 128)
      (vector-push (logand (+ i s) 32767) *ar13-vp-u15*)
      (vector-push-extend (float (+ i s) 1d0) *ar13-vpe-f64* 32)
      (vector-push-extend (complex (float i 1f0) 1.5f0) *ar13-vpe-c64* 16)
      (vector-push-extend (+ hi i) *ar13-vpe-s64* 16))
    (dotimes (i 64)
      (incf acc (logand #xffff (floor (realpart (vector-pop *ar13-vpe-c64*)))))
      (incf acc (logand #xffff (vector-pop *ar13-vpe-s64*))))
    (logand #xffffff (+ acc (fill-pointer *ar13-vp-u15*) (fill-pointer *ar13-vpe-f64*)))))

(defparameter *ar13-sbv*
  (let ((v (make-array 4096 :element-type 'bit)))
    (dotimes (i 4096 v) (setf (sbit v i) (logand (+ i (ash i -3)) 1)))))
(defparameter *ar13-abv*
  (let ((v (make-array 4096 :element-type 'bit :adjustable t)))
    (dotimes (i 4096 v) (setf (bit v i) (logand (+ i (ash i -2)) 1)))))
(defparameter *ar13-backing-bv*
  (let ((v (make-array 8192 :element-type 'bit)))
    (dotimes (i 8192 v) (setf (sbit v i) (logand (+ i (ash i -4)) 1)))))
(defparameter *ar13-slice-a* (make-array 4096 :element-type 'bit :displaced-to *ar13-backing-bv* :displaced-index-offset 0))
(defparameter *ar13-slice-b* (make-array 4096 :element-type 'bit :displaced-to *ar13-backing-bv* :displaced-index-offset 4096))

(row13 "arr13/bit-ops-mixed-simple-adj-and-slice" 3000
  (bit-xor *ar13-sbv* *ar13-abv* *ar13-abv*)
  (bit-and *ar13-slice-a* *ar13-sbv* *ar13-slice-b*)
  (bit-ior *ar13-slice-b* *ar13-abv* *ar13-slice-a*)
  (+ (bit *ar13-abv* s) (* 2 (bit *ar13-slice-a* (+ s 100))) (* 4 (bit *ar13-slice-b* (+ s 200)))))

(defparameter *ar13-simple-c128* (make-array 128 :element-type '(complex double-float) :initial-element #C(1.5d0 -0.5d0)))
(defparameter *ar13-simple-c64* (make-array 128 :element-type '(complex single-float) :initial-element #C(1.5f0 -0.5f0)))
(defparameter *ar13-simple-u2* (make-array 128 :element-type '(unsigned-byte 2) :initial-element 1))
(defparameter *ar13-simple-s64*
  (let ((v (make-array 128 :element-type '(signed-byte 64))))
    (dotimes (i 128 v)
      (setf (aref v i) (if (evenp i) (+ #x4800000000000000 i) (- (- #x4800000000000000) i))))))
(defparameter *ar13-0d-f64* (make-array nil :element-type 'double-float :initial-element 3.5d0))
(defparameter *ar13-0d-t* (make-array nil :initial-element 0))
(defparameter *ar13-disp-4d*
  (make-array '(2 4 4 4) :element-type '(unsigned-byte 8) :displaced-to *ar13-adj-u8* :displaced-index-offset 8))

(defun ar13-untyped-and-0d (vc128 vc64 vu2 vs64 a0f a0t d4 seed)
  (let ((acc 0))
    (dotimes (i 128)
      (let ((c1 (aref vc128 i))
            (c2 (aref vc64 i))
            (u (aref vu2 i))
            (sv (aref vs64 i)))
        (setf (aref vc128 i) (complex (+ (realpart c1) 0.25d0) (imagpart c1)))
        (setf (aref vc64 i) (complex (+ (realpart c2) 0.25f0) (imagpart c2)))
        (setf (aref vu2 i) (logand (+ u 1) 3))
        (incf acc (logand #xffff (+ u (logand #xff sv) (truncate (realpart c1)) (truncate (realpart c2)))))))
    (dotimes (i 32)
      (setf (aref a0f) (+ (aref a0f) 0.5d0))
      (setf (aref a0t) (+ (the fixnum (aref a0t)) seed))
      (incf acc (+ (length (array-dimensions d4)) (array-total-size d4))))
    (logand #xffffff (+ acc (fdigest13 (aref a0f)) (logand #xffff (the fixnum (aref a0t)))))))

(row13 "arr13/untyped-aref-aset-c128-c64-u2-s64-0d" 1200
  (ar13-untyped-and-0d *ar13-simple-c128* *ar13-simple-c64* *ar13-simple-u2*
                       *ar13-simple-s64* *ar13-0d-f64* *ar13-0d-t* *ar13-disp-4d* s))

;;; ============================================================================
;;; 3. Characters & Strings (str13/) — 8 rows
;;; ============================================================================

(defparameter *st13-base-a*
  (bstr13 (with-output-to-string (o)
            (dotimes (i 16) (write-string "AlphaBetaGamma12" o)))))
(defparameter *st13-base-b*
  (bstr13 (with-output-to-string (o)
            (dotimes (i 16) (write-string "aLPHAbETAgAMMA12" o)))))
(defparameter *st13-base-c*
  (bstr13 (with-output-to-string (o)
            (dotimes (i 15) (write-string "aLPHAbETAgAMMA12" o))
            (write-string "aLPHAbETAgAMMA13" o))))
(defparameter *st13-wide-a* (wstr13 *st13-base-a*))
(defparameter *st13-wide-b* (wstr13 *st13-base-b*))
(defparameter *st13-wide-c* (wstr13 *st13-base-c*))

(row13 "str13/string-equal-base-and-mixed-full" 10000
  (let ((acc 0))
    (declare (type fixnum acc))
    (when (string-equal *st13-base-a* *st13-base-b*) (incf acc 1))
    (when (string-equal *st13-base-a* *st13-base-c*) (incf acc 2))
    (when (string-equal *st13-base-a* *st13-wide-b*) (incf acc 4))
    (when (string-equal *st13-wide-a* *st13-base-c*) (incf acc 8))
    (+ acc s)))

(defparameter *st13-mis-b1* (bstr13 (concatenate 'string "X" *st13-base-a*)))
(defparameter *st13-mis-b2* (bstr13 (concatenate 'string "YZ" *st13-base-c*)))
(defparameter *st13-mis-w1* (wstr13 (concatenate 'string "X" *st13-base-a*)))
(defparameter *st13-mis-w2* (wstr13 (concatenate 'string "YZ" *st13-base-a* "Z")))

(row13 "str13/string-cmp-misaligned-ci-odd-wide-mixed" 8000
  (let ((acc 0))
    (declare (type fixnum acc))
    (when (string-lessp *st13-mis-b1* *st13-mis-b2* :start1 1 :end1 257 :start2 2 :end2 258) (incf acc 1))
    (when (string-equal *st13-mis-b1* *st13-mis-b2* :start1 1 :end1 240 :start2 2 :end2 241) (incf acc 2))
    (let ((p (string/= *st13-mis-w1* *st13-mis-w2* :start1 1 :end1 257 :start2 2 :end2 258)))
      (when p (incf acc p)))
    (when (string< *st13-mis-b1* *st13-mis-w2* :start1 1 :end1 257 :start2 2 :end2 258) (incf acc 4))
    (when (string= *st13-mis-b1* *st13-mis-w2* :start1 1 :end1 240 :start2 2 :end2 241) (incf acc 8))
    (+ acc s)))

(defparameter *st13-short-base* (bstr13 "hello-world-42"))
(defparameter *st13-short-wide* (wstr13 "hello-world-42"))

(row13 "str13/write-to-string-escape-nil-and-princ-prin1" 3000
  (let ((u64 (+ #x9000000000000000 s)))
    (logand #xffffff
            (+ (sdigest13 (write-to-string (+ 10000 s) :escape nil))
               (sdigest13 (write-to-string u64 :base 16))
               (sdigest13 (princ-to-string *st13-short-base*))
               (sdigest13 (princ-to-string #\A))
               (sdigest13 (prin1-to-string *st13-short-wide*))
               (sdigest13 (prin1-to-string #\Space))))))

(defparameter *st13-cap-wide*
  (wstr13 "the quick brown fox jumps over 123 lazy dogs and then runs back home again quickly"))
(defparameter *st13-cap-adj*
  (make-array 82 :element-type 'base-char :adjustable t :initial-contents *st13-cap-wide*))
(defparameter *st13-cap-disp*
  (make-array 70 :element-type 'base-char :displaced-to *st13-cap-adj* :displaced-index-offset 4))
(defparameter *st13-ncap-buf* (bstr13 *st13-cap-wide*))

(row13 "str13/string-capitalize-wide-disp-and-nstring" 3000
  (replace *st13-ncap-buf* *st13-cap-wide*)
  (let ((s1 (string-capitalize *st13-cap-wide*))
        (s2 (string-capitalize *st13-cap-adj*))
        (s3 (string-upcase *st13-cap-disp*))
        (s4 (nstring-capitalize *st13-ncap-buf*)))
    (logand #xffffff (+ (sdigest13 s1) (sdigest13 s2) (sdigest13 s3) (sdigest13 s4) s))))

(defun st13-code-char-int (str seed)
  (declare (type simple-base-string str) (type fixnum seed))
  (let ((acc 0) (n (length str)))
    (declare (type fixnum acc n))
    (dotimes (i n acc)
      (let* ((c (schar str i))
             (ci (char-int c))
             (c2 (code-char (+ 32 (logand (+ i seed ci) 95)))))
        (setq acc (logand #xffffff (+ acc ci (if c2 (char-int c2) 0))))))))

(row13 "str13/code-char-safe-and-char-int" 6000
  (st13-code-char-int *st13-base-a* s))

(defparameter *st13-trim-latin1-bag*
  (concatenate 'string (list #\Space #\Tab #\Newline #\Return (code-char #x00a0) #\-)))
(defparameter *st13-trim-target1*
  (concatenate 'string
               (make-string 12 :initial-element (code-char #x00a0))
               "  --payload-body-text--  "
               (make-string 12 :initial-element #\Space)))
(defparameter *st13-trim-target2*
  (concatenate 'string
               (make-string 10 :initial-element (code-char #x3000))
               "  unicode-payload  "
               (make-string 10 :initial-element (code-char #x3000))))

(row13 "str13/string-trim-5char-latin1-and-unicode-bag" 3000
  (let ((a (string-trim *st13-trim-latin1-bag* *st13-trim-target1*))
        (b (string-left-trim *st13-trim-latin1-bag* *st13-trim-target1*))
        (c (string-trim #.(concatenate 'string (list #\Space #\Tab #\Newline #\Return (code-char #x3000)))
                        *st13-trim-target2*)))
    (logand #xffffff (+ (sdigest13 a) (sdigest13 b) (sdigest13 c) s))))

(defparameter *st13-desigs* (vector *st13-short-base* 'alpha #\Z *st13-short-wide* :beta #\q))

(row13 "str13/make-string-key-and-string-desig" 8000
  (let ((acc 0))
    (dotimes (i 16)
      (let ((s1 (make-string 64 :element-type 'base-char :initial-element #\x))
            (s2 (make-string 48 :initial-element #\y))
            (s3 (string (svref *st13-desigs* (mod (+ i s) 6)))))
        (incf acc (+ (length s1) (length s2) (length s3) (char-code (char s3 0))))))
    (logand #xffffff acc)))

(defparameter *st13-pi-padded* (bstr13 "    -1234567890   "))
(defparameter *st13-pi-wide* (concatenate 'string "987654321" (string (code-char #x03b1)) "tail"))
(defparameter *st13-pi-bin48* (bstr13 "101101011010110101101011010110101101011010110101"))
(defparameter *st13-char-list* '(#\a #\c #\f #\j #\p #\z))
(defparameter *st13-long-lits*
  (vector (bstr13 "identifier1234") (bstr13 "identifier1235") (bstr13 "other") 'x))

(row13 "str13/parse-integer-padded-wide-radix2-and-desig" 4000
  (let ((n1 (parse-integer *st13-pi-padded*))
        (n2 (parse-integer *st13-pi-wide* :junk-allowed t))
        (n3 (parse-integer *st13-pi-bin48* :radix 2))
        (acc 0))
    (when (apply #'char< *st13-char-list*) (incf acc 1))
    (when (apply #'char/= *st13-char-list*) (incf acc 2))
    (when (string= (svref *st13-long-lits* (logand s 3)) "identifier1234") (incf acc 4))
    (when (string= (svref *st13-long-lits* 3) #\X) (incf acc 8))
    (when (string-equal #\a #\A) (incf acc 16))
    (logand #xffffff (+ acc (fold13 n1) (fold13 n2) (fold13 n3)))))

;;; ============================================================================
;;; 4. Garbage Collector & Allocation (gc13/) — 7 rows
;;; ============================================================================

(defun gc13-promote-churn ()
  (let ((acc 0))
    (dotimes (i 250000 acc)
      (let ((c (cons i (cons (+ i 1) nil))))
        (setq acc (logand #xffffff (+ acc (car c))))))))

(defparameter *gc13-old-syms*
  (let ((v (make-array 256)))
    (dotimes (i 256)
      (setf (aref v i) (make-symbol (format nil "G13S~D" i)))
      ;; Separate symbols onto distinct 16KB pages
      (make-array 2048 :initial-element i))
    v))
(defparameter *gc13-old-sym-list* (coerce *gc13-old-syms* 'list))
(defparameter *gc13-old-vals* (loop for i below 256 collect (+ i 100)))

(defparameter *gc13-old-sv*
  (let ((v (make-array 524288 :initial-element 0)))
    (dotimes (i 524288 v) (setf (svref v i) (logand i 255)))))

(defparameter *gc13-retained-12mb*
  (let ((v (make-array 96)))
    (dotimes (i 96 v)
      (setf (svref v i) (make-array 131072 :element-type '(unsigned-byte 8) :initial-element (logand i 255))))))

(defparameter *gc13-old-sv-1m*
  (let ((v (make-array 1048576 :initial-element nil)))
    (dotimes (i 1048576 v) (setf (svref v i) (logand i 15)))))

(defparameter *gc13-old-closures*
  (let ((v (make-array 2048)))
    (dotimes (i 2048 v)
      (let ((c i) (d (+ i 1)))
        (setf (svref v i)
              (lambda (dx)
                (setq c (logand #xffffff (+ c dx))
                      d (logand #xffffff (+ d 1)))
                (+ c d)))))))

;; Promote load-time old-gen fixtures out of the nursery
(eval-when (:load-toplevel :execute)
  (gc13-promote-churn)
  (gc13-promote-churn))

(defbench "gc13/old-gen-symbol-shallow-bind-mprotect"
  (let ((acc 0))
    (dotimes (round 15 acc)
      (progv *gc13-old-sym-list* *gc13-old-vals*
        (dotimes (i 256)
          (let ((sym (svref *gc13-old-syms* i)))
            (setf (symbol-value sym) (+ (the fixnum (symbol-value sym)) round))
            (setq acc (logand #xffffff (+ acc (the fixnum (symbol-value sym))))))))
      ;; ~4MB transient cons churn to trigger minor GC
      (dotimes (j 130000)
        (let ((c (cons j round)))
          (setq acc (logand #xffffff (+ acc (car c)))))))))

(defbench "gc13/old-gen-sv-fixnum-oldptr-scan-thrash"
  (let ((acc 0) (sv *gc13-old-sv*))
    (dotimes (round 18 acc)
      (dotimes (p 256)
        (let ((idx (* p 2048)))
          (setf (svref sv idx) (if (evenp (+ p round)) (+ round p) (svref *gc13-old-syms* p)))
          (incf acc (if (integerp (svref sv idx)) (svref sv idx) 1))))
      (dotimes (j 130000)
        (let ((c (cons j round)))
          (setq acc (logand #xffffff (+ acc (car c)))))))))

(defbench "gc13/nursery-sawtooth-shrink-5mb-major-gc"
  (let ((acc 0))
    (dotimes (round 8 acc)
      (dotimes (i 2000)
        (let ((b (make-array 2048 :element-type '(unsigned-byte 8) :initial-element (logand i 255))))
          (setq acc (logand #xffffff (+ acc (aref b 0) (aref b 2047))))))
      (let ((big (make-array 5242880 :element-type '(unsigned-byte 8) :initial-element (logand round 255))))
        (setq acc (logand #xffffff (+ acc (aref big 0) (aref big 5242879)
                                      (aref (svref *gc13-retained-12mb* round) 0))))))))

(defbench "gc13/sub-50pct-nursery-survival-tenuring"
  (let ((ring (make-array 16384 :initial-element nil))
        (acc 0))
    (dotimes (pass 15 acc)
      (dotimes (i 16384)
        (let ((rec (make-array 10 :initial-element (+ i pass))))
          (setf (svref ring i) (cons i rec))
          ;; ~160 bytes of short-lived garbage per 100-byte surviving record (~40% survival)
          (dotimes (g 5)
            (let ((tmp (cons g i)))
              (setq acc (logand #xffffff (+ acc (car tmp)))))))
        (setq acc (logand #xffffff (+ acc (car (svref ring i)))))))))

(defbench "gc13/persistent-512-dirty-pages-overscan"
  (let ((acc 0) (sv *gc13-old-sv-1m*))
    (dotimes (round 20 acc)
      (dotimes (p 512)
        (let ((c (cons p round)))
          (setf (svref sv (* p 2048)) c)
          (setq acc (logand #xffffff (+ acc (car c))))))
      (dotimes (j 130000)
        (let ((c (cons j round)))
          (setq acc (logand #xffffff (+ acc (car c)))))))))

(defbench "gc13/mutable-closure-cell-graph-thrash"
  (let ((ring (make-array 4096 :initial-element nil))
        (acc 0))
    (dotimes (round 12 acc)
      (dotimes (i 4096)
        (let ((c (+ i round)) (d (* i 3)))
          (setf (svref ring i)
                (lambda (dx)
                  (setq c (logand #xffffff (+ c dx))
                        d (logand #xffffff (+ d 1)))
                  (+ c d)))))
      (dotimes (i 2048)
        (setq acc (logand #xffffff (+ acc (funcall (svref *gc13-old-closures* i) 1)
                                      (funcall (svref ring i) 2)))))
      (dotimes (j 80000)
        (let ((tmp (cons j round)))
          (setq acc (logand #xffffff (+ acc (car tmp)))))))))

(defstruct gc13-small (a 0 :type fixnum) (b 0 :type fixnum) (c 0 :type fixnum))
(defstruct gc13-med (a 0) (b 0) (c 0) (d 0) (e 0) (f 0) (g 0) (h 0) (i 0))

(defun gc13-deep-stack (depth a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
  (if (<= depth 0)
      (let ((acc 0))
        (dotimes (j 60000 acc)
          (let ((c (cons j a1)))
            (setq acc (logand #xffffff (+ acc (car c)))))))
      (let ((l1 (cons a1 a2)) (l2 (cons a3 a4)) (l3 (cons a5 a6)))
        (logand #xffffff
                (+ (car l1) (car l2) (car l3)
                   (gc13-deep-stack (1- depth) a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 (+ a1 1)))))))

(defbench "gc13/medium-evac-deep-stack-and-small-vec-alloc"
  (let ((ring (make-array 8192 :initial-element nil))
        (small (make-gc13-small :a 1 :b 2 :c 3))
        (acc 0))
    (dotimes (round 12)
      (dotimes (i 8192)
        (let ((m (make-gc13-med :a i :b (+ i 1) :c (+ i 2) :d (+ i 3) :e (+ i 4)
                                :f (+ i 5) :g (+ i 6) :h (+ i 7) :i (+ i 8))))
          (setf (svref ring i) m)
          (setq acc (logand #xffffff (+ acc (gc13-med-a m))))))
      (dotimes (i 4000)
        (let ((v8 (make-array 16 :element-type '(unsigned-byte 8) :initial-element (logand i 255)))
              (cp (copy-structure small))
              (u (+ #x5000000000000000 i)))
          (setq acc (logand #xffffff (+ acc (aref v8 0) (gc13-small-a cp) (logand #xff u)))))))
    (logand #xffffff (+ acc (gc13-deep-stack 100 1 2 3 4 5 6 7 8 9 10 11 12)))))

;;; ============================================================================
;;; 5. Numerics, Math, Bignums, Ratios, Complex & Floats (num13/) — 7 rows
;;; ============================================================================

(defparameter *nm13-unit-f64*
  (let ((v (make-array 128 :element-type 'double-float)))
    (dotimes (i 128 v) (setf (aref v i) (- (* 0.014d0 i) 0.89d0)))))
(defparameter *nm13-unit-f32*
  (let ((v (make-array 128 :element-type 'single-float)))
    (dotimes (i 128 v) (setf (aref v i) (- (* 0.014f0 i) 0.89f0)))))
(defparameter *nm13-gt1-f64*
  (let ((v (make-array 128 :element-type 'double-float)))
    (dotimes (i 128 v) (setf (aref v i) (+ 1.0625d0 (* 0.0625d0 i))))))
(defparameter *nm13-gt1-f32*
  (let ((v (make-array 128 :element-type 'single-float)))
    (dotimes (i 128 v) (setf (aref v i) (+ 1.0625f0 (* 0.0625f0 i))))))

(row13 "num13/asin-acos-acosh-real-domain" 600
  (let ((dsum 0d0) (fsum 0f0))
    (dotimes (i 128)
      (let ((xd (aref *nm13-unit-f64* i))
            (xf (aref *nm13-unit-f32* i))
            (yd (aref *nm13-gt1-f64* i))
            (yf (aref *nm13-gt1-f32* i)))
        (incf dsum (+ (asin xd) (acos xd) (acosh yd)))
        (incf fsum (+ (asin xf) (acos xf) (acosh yf)))))
    (logand #xffffff (+ (fdigest13 dsum) (fdigest13 fsum) s))))

(defparameter *nm13-ratios*
  (let ((v (make-array 64)))
    (dotimes (i 64 v) (setf (aref v i) (/ (+ i 5) (+ (logand i 7) 3))))))

(row13 "num13/sqrt-exp-log-1arg-sfloat-fixnum-ratio" 1500
  (let ((sum 0d0))
    (dotimes (i 64)
      (let ((f (aref *nm13-gt1-f32* i))
            (n (+ i 2 s))
            (r (svref *nm13-ratios* i)))
        (incf sum (+ (float (sqrt f) 1d0)
                     (float (exp (* f 0.125f0)) 1d0)
                     (float (log f) 1d0)
                     (float (sqrt n) 1d0)
                     (float (log n) 1d0)
                     (float (log r) 1d0)))))
    (fdigest13 sum)))

(defparameter *nm13-c128*
  (let ((v (make-array 64)))
    (dotimes (i 64 v) (setf (svref v i) (complex (+ 1.5d0 (* 0.25d0 i)) (+ 0.5d0 (* 0.125d0 i)))))))

(row13 "num13/log-2arg-mixed-types-and-complex" 600
  (let ((sum 0d0))
    (dotimes (i 64)
      (let ((n (+ i 2 s))
            (f (aref *nm13-gt1-f32* i))
            (d (aref *nm13-gt1-f64* i))
            (c (svref *nm13-c128* i)))
        (incf sum (+ (log n 2.0d0)
                     (log f 10.0d0)
                     (log d 2.0f0)
                     (realpart (log c 2.0d0))))))
    (fdigest13 sum)))

(row13 "num13/ftruncate-ffloor-fround-mixed-and-mod-ratio" 1500
  (let ((dsum 0d0) (acc 0))
    (dotimes (i 64)
      (let ((d (+ 17.375d0 (* i 0.75d0)))
            (f (+ 17.375f0 (* i 0.75f0)))
            (r1 (svref *nm13-ratios* i))
            (r2 (svref *nm13-ratios* (logand (+ i 7) 63))))
        (multiple-value-bind (q1 rem1) (ffloor d 3)
          (incf dsum (+ q1 rem1)))
        (multiple-value-bind (q2 rem2) (fround f 3)
          (incf dsum (+ (float q2 1d0) (float rem2 1d0))))
        (multiple-value-bind (q3 rem3) (fceiling d 5)
          (incf dsum (+ q3 rem3)))
        (multiple-value-bind (q4 rem4) (ftruncate r1 r2)
          (incf dsum (+ (float q4 1d0) (float rem4 1d0))))
        (incf acc (numerator (mod r1 r2)))))
    (logand #xffffff (+ (fdigest13 dsum) acc s))))

(defparameter *nm13-crat-expt*
  (vector #C(1/2 1/3) #C(1/3 1/2) #C(2/3 1/4) #C(1/4 2/3)))

(row13 "num13/expt-neg-float-complex-ratio-even-int" 400
  (let ((dsum 0d0) (acc 0))
    (dotimes (i 32)
      (let* ((base (- -1.25d0 (* 0.0625d0 (logand (+ i s) 3))))
             (p1 (if (evenp i) 3.0d0 4.0d0))
             (p2 (+ 2.5d0 (logand i 1)))
             (e1 (expt base p1))
             (e2 (expt base p2))
             (e3 (expt (svref *nm13-crat-expt* (logand (+ i s) 3)) (+ 17 (logand i 3))))
             (e4 (expt (+ 6 (logand i 3)) (+ 13 (logand (+ i s) 7)))))
        (incf dsum (+ (realpart e1) (realpart e2) (float (realpart e3) 1d0)))
        (incf acc (fold13 e4))))
    (logand #xffffff (+ (fdigest13 dsum) acc))))

(defun nm13-multiarg (seed)
  (let ((acc 0) (dsum 0d0))
    (dotimes (i 128)
      (let* ((a (+ i seed)) (b (+ a 1)) (c (+ a 2)) (d (+ a 3)) (e (+ a 4)) (f (+ a 5))
             (x1 a) (x2 (+ 0.5d0 a)) (x3 (/ (+ a 3) 2)) (x4 (- a 1)) (x5 (+ 2.25f0 a)))
        (when (/= a b c d e f) (incf acc 1))
        (when (/= a b c d e a) (incf acc 2))
        (incf dsum (+ (float (min x1 x2 x3 x4 x5) 1d0)
                      (float (max x1 x2 x3 x4 x5) 1d0)))))
    (logand #xffffff (+ acc (fdigest13 dsum)))))

(row13 "num13/multiarg-neq-and-mixed-min-max" 2500
  (nm13-multiarg s))

(defparameter *nm13-crat*
  (let ((v (make-array 64)))
    (dotimes (i 64 v) (setf (svref v i) (complex (/ (+ i 3) 5) (/ (+ i 4) 7))))))

(row13 "num13/complex-dfloat-abs-ratio-phase-sfloat-scale" 2000
  (let ((dsum 0d0) (fsum 0f0))
    (dotimes (i 64)
      (let ((cd (svref *nm13-c128* i))
            (cr (svref *nm13-crat* i))
            (sf (aref *nm13-gt1-f32* i)))
        (incf dsum (+ (abs cd) (realpart (signum cr)) (float (phase cr) 1d0)))
        (incf fsum (+ (scale-float sf 3) (scale-float sf (- (logand (+ i s) 3)))))))
    (logand #xffffff (+ (fdigest13 dsum) (fdigest13 fsum)))))

;;; ============================================================================
;;; 6. Sequences (seq13/) — 7 rows
;;; ============================================================================

(defparameter *sq13-f64-1*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v) (setf (aref v i) (* 0.5d0 (+ i 1))))))
(defparameter *sq13-f64-2*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v) (setf (aref v i) (* 0.25d0 (+ i 3))))))
(defparameter *sq13-u32-1*
  (let ((v (make-array 256 :element-type '(unsigned-byte 32))))
    (dotimes (i 256 v) (setf (aref v i) (+ (* i 7) 1)))))
(defparameter *sq13-u32-dst* (make-array 256 :element-type '(unsigned-byte 32)))
(defparameter *sq13-sv-1* (coerce (loop for i below 256 collect i) 'vector))
(defparameter *sq13-sv-2* (coerce (loop for i below 256 collect (+ i 10)) 'vector))
(defparameter *sq13-sv-3* (coerce (loop for i below 256 collect (+ i 20)) 'vector))
(defparameter *sq13-sv-4* (coerce (loop for i below 256 collect (+ i 30)) 'vector))
(defparameter *sq13-sv-5* (coerce (loop for i below 256 collect (+ i 40)) 'vector))
(defparameter *sq13-fp-dst* (make-array 256 :fill-pointer 128 :initial-element 0))
(defparameter *sq13-s1* (bstr13 (make-string 128 :initial-element #\a)))
(defparameter *sq13-s2* (bstr13 (make-string 128 :initial-element #\b)))

(row13 "seq13/map-typed-5seq-and-map-into-fp" 600
  (let ((mf (map '(vector double-float) #'+ *sq13-f64-1* *sq13-f64-2*))
        (ms (map 'string (lambda (a b) (if (char< a b) a b)) *sq13-s1* *sq13-s2*))
        (m5 (map 'vector (lambda (a b c d e) (+ a b c d e))
                 *sq13-sv-1* *sq13-sv-2* *sq13-sv-3* *sq13-sv-4* *sq13-sv-5*)))
    (map-into *sq13-u32-dst* #'1+ *sq13-u32-1*)
    (setf (fill-pointer *sq13-fp-dst*) 128)
    (map-into *sq13-fp-dst* #'+ *sq13-sv-1* *sq13-sv-2*)
    (logand #xffffff (+ (fdigest13 (aref mf s)) (char-code (char ms s))
                        (svref m5 s) (aref *sq13-u32-dst* s) (aref *sq13-fp-dst* s)))))

(defparameter *sq13-l1* (loop for i below 256 collect i))
(defparameter *sq13-l4* (loop for i below 256 collect (+ i 30)))

(row13 "seq13/every-some-notany-4seq" 2500
  (let ((acc 0))
    (when (every (lambda (a b c d) (< a (+ b c d))) *sq13-sv-1* *sq13-sv-2* *sq13-sv-3* *sq13-sv-4*)
      (incf acc 1))
    (when (some (lambda (a b c d) (= (+ a b) (+ c d 99999))) *sq13-l1* *sq13-sv-2* *sq13-sv-3* *sq13-l4*)
      (incf acc 2))
    (when (notany (lambda (a b c d) (> a (+ b c d 100))) *sq13-sv-1* *sq13-sv-2* *sq13-sv-3* *sq13-sv-4*)
      (incf acc 4))
    (+ acc s)))

(defparameter *sq13-bv512*
  (let ((v (make-array 512 :element-type 'bit)))
    (dotimes (i 512 v) (setf (sbit v i) (logand (+ i (ash i -3)) 1)))))
(defparameter *sq13-u16-256*
  (let ((v (make-array 256 :element-type '(unsigned-byte 16))))
    (dotimes (i 256 v) (setf (aref v i) (logand (* i 17) 31)))))
(defparameter *sq13-u8-back*
  (let ((v (make-array 300 :element-type '(unsigned-byte 8))))
    (dotimes (i 300 v) (setf (aref v i) (logand (* i 13) 31)))))
(defparameter *sq13-disp-u8*
  (make-array 256 :element-type '(unsigned-byte 8) :displaced-to *sq13-u8-back* :displaced-index-offset 16))
(defparameter *sq13-wide-latin*
  (let ((s (make-array 256 :element-type 'character)))
    (dotimes (i 256 s)
      (setf (char s i)
            (if (evenp i)
                (code-char (+ #x00c0 (mod i 22)))
                (code-char (+ #x00e0 (mod i 22))))))))

(row13 "seq13/remove-dups-bit-u16-disp-wide-ci" 500
  (let ((r1 (remove-duplicates *sq13-bv512*))
        (r2 (remove-duplicates *sq13-u16-256*))
        (r3 (remove-duplicates *sq13-disp-u8*))
        (r4 (remove-duplicates *sq13-wide-latin* :test #'char-equal)))
    (logand #xffffff (+ (length r1) (* 3 (length r2)) (* 7 (length r3)) (* 11 (length r4)) s))))

(defparameter *sq13-bv-pat* #*101101001101)
(defparameter *sq13-bv-big*
  (let ((v (make-array 512 :element-type 'bit :initial-element 0)))
    (dotimes (i 512) (setf (sbit v i) (logand (+ i (ash i -2)) 1)))
    (replace v *sq13-bv-pat* :start1 420)
    v))
(defparameter *sq13-sym-list*
  (append (loop for i below 180 collect (intern (format nil "SQ13-~D" (mod i 30))))
          '(sq13-a sq13-b sq13-c)
          (loop for i below 40 collect (intern (format nil "SQ13-~D" (mod i 30))))))
(defparameter *sq13-mm-l1* (cons 1 (loop for i below 256 collect i)))
(defparameter *sq13-mm-l2* (cons 2 (loop for i below 256 collect i)))
(defparameter *sq13-disp-str*
  (make-array 200 :element-type 'base-char :displaced-to *st13-base-a* :displaced-index-offset 20))

(row13 "seq13/search-bit-disp-list-and-mismatch" 2000
  (let ((p1 (search *sq13-bv-pat* *sq13-bv-big*))
        (p2 (search (bstr13 "Gamma12Alpha") *sq13-disp-str*))
        (p3 (search '(sq13-a sq13-b sq13-c) *sq13-sym-list* :test #'eq :from-end t))
        (p4 (mismatch *sq13-mm-l1* *sq13-mm-l2*))
        (p5 (mismatch *st13-base-a* *st13-base-c* :from-end t :test #'char-equal)))
    (logand #xffffff (+ (or p1 0) (or p2 0) (or p3 0) (or p4 0) (or p5 0) s))))

(defparameter *sq13-sort-str*
  (make-array 128 :element-type 'base-char :adjustable t :fill-pointer 128
              :initial-contents (subseq *st13-base-b* 0 128)))
(defparameter *sq13-sort-bv* (subseq *sq13-bv512* 0 256))
(defparameter *sq13-sort-f64*
  (let ((v (make-array 128 :element-type 'double-float)))
    (dotimes (i 128 v) (setf (aref v i) (- (* 0.75d0 (mod (* i 37) 128)) 48.0d0)))))

(row13 "seq13/sort-adj-str-bit-and-custom-pred-f64" 500
  (let ((s1 (make-array 128 :element-type 'base-char :adjustable t :fill-pointer 128
                        :initial-contents *sq13-sort-str*))
        (b1 (copy-seq *sq13-sort-bv*))
        (f1 (copy-seq *sq13-sort-f64*)))
    (sort s1 #'char<)
    (sort b1 #'<)
    (sort f1 (lambda (a b) (< (abs a) (abs b))))
    (logand #xffffff (+ (char-code (char s1 s)) (sbit b1 (+ s 100)) (fdigest13 (abs (aref f1 s)))))))

(defparameter *sq13-sub-list* (loop for i below 256 collect (mod i 16)))
(defparameter *sq13-adj-u32*
  (let ((v (make-array 256 :element-type '(unsigned-byte 32) :adjustable t)))
    (dotimes (i 256 v) (setf (aref v i) i))))

(row13 "seq13/nsubstitute-list-and-bit-adj-if" 1000
  (let ((l1 (substitute 99 7 *sq13-sub-list*))
        (l2 (nsubstitute 88 5 (copy-list *sq13-sub-list*) :from-end t :count 8))
        (bv (copy-seq *sq13-sort-bv*)))
    (nsubstitute-if 1 #'zerop bv :count 32)
    (nsubstitute-if 0 #'evenp *sq13-adj-u32* :count 32)
    (logand #xffffff (+ (nth 7 l1) (nth 245 l2) (sbit bv 1) (aref *sq13-adj-u32* 2) s))))

(defparameter *sq13-rev-list* (loop for i below 512 collect i))
(defparameter *sq13-u64-128*
  (let ((v (make-array 128 :element-type '(unsigned-byte 64))))
    (dotimes (i 128 v) (setf (aref v i) (+ #x1000000000000 i)))))
(defparameter *sq13-adj-f64-128*
  (let ((v (make-array 128 :element-type 'double-float :adjustable t)))
    (dotimes (i 128 v) (setf (aref v i) (* 0.5d0 i)))))
(defparameter *sq13-adj-b1* (make-array 64 :element-type 'base-char :adjustable t :initial-element #\a))
(defparameter *sq13-adj-b2* (make-array 64 :element-type 'base-char :adjustable t :initial-element #\b))

(row13 "seq13/nreverse-list-concat-and-reduce-u64-bit" 1000
  (let ((rl (nreverse (copy-list *sq13-rev-list*)))
        (cl (concatenate 'list (subseq *sq13-u32-1* 0 64) (subseq *sq13-f64-1* 0 64)))
        (cs (concatenate 'simple-base-string *sq13-adj-b1* *sq13-adj-b2*))
        (r1 (reduce #'+ *sq13-u64-128*))
        (r2 (reduce #'+ *sq13-adj-f64-128*))
        (r3 (reduce #'+ *sq13-sort-bv*)))
    (logand #xffffff (+ (car rl) (length cl) (length cs) (fold13 r1) (fdigest13 r2) r3 s))))

;;; ============================================================================
;;; 7. Lists, Trees, Sets, Alists & Plists (list13/) — 7 rows
;;; ============================================================================

(defparameter *ls13-l1* (loop for i below 128 collect i))
(defparameter *ls13-l2* (loop for i below 128 collect (+ i 1)))
(defparameter *ls13-l3* (loop for i below 128 collect (+ i 2)))
(defparameter *ls13-l4* (loop for i below 128 collect (+ i 3)))
(defparameter *ls13-l5* (loop for i below 128 collect (+ i 4)))

(row13 "list13/mapcar-mapc-mapcan-5lists" 1200
  (let ((acc 0))
    (let ((r1 (mapcar (lambda (a b c d e) (+ a b c d e))
                      *ls13-l1* *ls13-l2* *ls13-l3* *ls13-l4* *ls13-l5*))
          (r2 (mapcan (lambda (a b c d e) (when (zerop (logand a 3)) (list (+ a b c d e))))
                      *ls13-l1* *ls13-l2* *ls13-l3* *ls13-l4* *ls13-l5*)))
      (mapc (lambda (a b c d e) (incf acc (+ a b c d e)))
            *ls13-l1* *ls13-l2* *ls13-l3* *ls13-l4* *ls13-l5*)
      (logand #xffffff (+ acc (car r1) (length r2) s)))))

(defparameter *ls13-set-a48* (loop for i below 48 collect (intern (format nil "LS13-S~D" i))))
(defparameter *ls13-set-b48* (loop for i from 24 below 72 collect (intern (format nil "LS13-S~D" i))))
(defparameter *ls13-set-a10* (loop for i below 10 collect (intern (format nil "LS13-S~D" (* i 5)))))
(defparameter *ls13-set-b128* (loop for i below 128 collect (intern (format nil "LS13-S~D" i))))

(row13 "list13/set-exclusive-or-large-and-asym" 800
  (let ((x1 (set-exclusive-or *ls13-set-a48* *ls13-set-b48* :test #'eq))
        (x2 (nset-exclusive-or (copy-list *ls13-set-a48*) (copy-list *ls13-set-b48*) :test #'eq))
        (x3 (set-exclusive-or *ls13-set-a10* *ls13-set-b128* :test #'eq)))
    (logand #xffffff (+ (length x1) (* 3 (length x2)) (* 7 (length x3)) s))))

(defun ls13-make-tree (depth n)
  (if (<= depth 0)
      (intern (format nil "L13K~D" (mod n 16)))
      (cons (ls13-make-tree (1- depth) (* 2 n))
            (ls13-make-tree (1- depth) (1+ (* 2 n))))))

(defparameter *ls13-tree* (ls13-make-tree 6 1))
(defparameter *ls13-alist8*
  (loop for i below 8 collect (cons (intern (format nil "L13K~D" i))
                                    (intern (format nil "L13V~D" i)))))

(defun ls13-str-tree (depth n)
  (if (<= depth 0)
      (format nil "k~D" (mod n 16))
      (cons (ls13-str-tree (1- depth) (* 2 n))
            (ls13-str-tree (1- depth) (1+ (* 2 n))))))

(defparameter *ls13-stree* (ls13-str-tree 5 1))
(defparameter *ls13-salist8*
  (loop for i below 8 collect (cons (format nil "k~D" i) (format nil "v~D" i))))

(row13 "list13/sublis-nsublis-small-alist-test-key" 800
  (let ((t1 (sublis *ls13-alist8* *ls13-tree* :test #'eq))
        (t2 (sublis *ls13-salist8* *ls13-stree* :test #'equal))
        (t3 (nsublis *ls13-alist8* (copy-tree *ls13-tree*) :key #'identity)))
    (logand #xffffff (+ (if (eq (caar t1) (caar t3)) 1 0)
                        (length (the string (caaaar (car t2))))
                        s))))

(defparameter *ls13-a32* (loop for i below 32 collect i))
(defparameter *ls13-b32* (loop for i below 32 collect (+ i 32)))
(defparameter *ls13-c32* (loop for i below 32 collect (+ i 64)))
(defparameter *ls13-d32* (loop for i below 32 collect (+ i 96)))

(row13 "list13/append-and-nconc-4args" 4000
  (let ((r1 (append *ls13-a32* *ls13-b32* *ls13-c32* *ls13-d32*))
        (r2 (nconc (copy-list *ls13-a32*) (copy-list *ls13-b32*) (copy-list *ls13-c32*) *ls13-d32*)))
    (logand #xffffff (+ (car r1) (car r2) (length r1) s))))

(defparameter *ls13-alist128* (loop for i below 128 collect (cons i (* i 2))))
(defparameter *ls13-list256* (loop for i below 256 collect i))

(row13 "list13/copy-alist-revappend-list-length-make-list" 2500
  (let ((ca (copy-alist *ls13-alist128*))
        (ra (revappend *ls13-l1* *ls13-a32*))
        (ll (list-length *ls13-list256*))
        (ml (make-list 64 :initial-element s)))
    (logand #xffffff (+ (caar ca) (car ra) ll (car ml) (length ml)))))

(defparameter *ls13-sm-a12* (loop for i below 12 collect (intern (format nil "SM13-~D" i))))
(defparameter *ls13-sm-b12* (loop for i from 6 below 18 collect (intern (format nil "SM13-~D" i))))
(defparameter *ls13-sm-sa12* (loop for i below 12 collect (format nil "sm-~D" i)))
(defparameter *ls13-sm-sb12* (loop for i from 6 below 18 collect (format nil "sm-~D" i)))

(row13 "list13/nunion-nset-diff-small-and-test-not" 1500
  (let ((u1 (nunion (copy-list *ls13-sm-a12*) (copy-list *ls13-sm-b12*) :test #'eq))
        (d1 (nset-difference (copy-list *ls13-sm-sa12*) *ls13-sm-sb12* :test #'string=))
        (i1 (intersection *ls13-sm-sa12* *ls13-sm-sb12* :test-not #'string/=)))
    (logand #xffffff (+ (length u1) (* 3 (length d1)) (* 7 (length i1)) s))))

(defparameter *ls13-alist64*
  (loop for i below 64 collect (cons (cons i (+ (* i 3) 1)) (cons (+ (* i 2) 5) i))))
(defparameter *ls13-plist64*
  (loop for i below 64 append (list (intern (format nil "P13-~D" i) :keyword) i)))
(defparameter *ls13-pkeys* '(:p13-50 :p13-52 :p13-54 :p13-56 :p13-58 :p13-60))

(defun ls13-assoc-plist (al pl keys pred seed)
  (let ((a1 (assoc-if pred al :key #'cdr))
        (a2 (rassoc-if-not pred al :key #'car))
        (m1 (member 0 *ls13-a32* :test-not #'eql)))
    (multiple-value-bind (ind val tail) (get-properties pl keys)
      (logand #xffffff (+ (if a1 (caar a1) 0) (if a2 (cadr a2) 0) (if m1 (car m1) 0)
                          (if ind (the fixnum val) 0) (length tail) seed)))))

(row13 "list13/assoc-if-rassoc-if-key-and-get-properties" 4000
  (ls13-assoc-plist *ls13-alist64* *ls13-plist64* *ls13-pkeys*
                    (if (evenp s) (lambda (x) (> x 150)) (lambda (x) (> x 160)))
                    s))

;;; ============================================================================
;;; 8. CLOS, Structs, Types & Conditions (clos13/) — 7 rows
;;; ============================================================================

(defclass cl13-a () ((v :initarg :v :reader cl13-v)))
(defclass cl13-a1 (cl13-a) ())
(defclass cl13-a2 (cl13-a) ())
(defclass cl13-b () ((w :initarg :w :reader cl13-w)))
(defclass cl13-b1 (cl13-b) ())
(defclass cl13-b2 (cl13-b) ())

(defgeneric cl13-gf4 (a b c d))
(defmethod cl13-gf4 ((a cl13-a1) (b cl13-b1) (c cl13-a) (d cl13-b)) (+ (cl13-v a) (cl13-w b) (cl13-v c) (cl13-w d)))
(defmethod cl13-gf4 ((a cl13-a2) (b cl13-b2) (c cl13-a) (d cl13-b)) (+ (* 2 (cl13-v a)) (cl13-w b) (cl13-v c) (cl13-w d)))
(defmethod cl13-gf4 ((a cl13-a) (b cl13-b) (c cl13-a) (d cl13-b)) (+ (cl13-v a) (* 3 (cl13-w b)) (cl13-v c) (cl13-w d)))

(defgeneric cl13-gf3-eql (tag a b))
(defmethod cl13-gf3-eql ((tag (eql :special)) (a cl13-a) (b cl13-b)) (+ 100 (cl13-v a) (cl13-w b)))
(defmethod cl13-gf3-eql (tag (a cl13-a1) (b cl13-b1)) (+ (if (eq tag :x) 1 2) (cl13-v a) (cl13-w b)))
(defmethod cl13-gf3-eql (tag (a cl13-a) (b cl13-b)) (+ (if (eq tag :y) 3 4) (cl13-v a) (cl13-w b)))

(defparameter *cl13-as* (vector (make-instance 'cl13-a1 :v 5) (make-instance 'cl13-a2 :v 9)))
(defparameter *cl13-bs* (vector (make-instance 'cl13-b1 :w 7) (make-instance 'cl13-b2 :w 11)))
(defparameter *cl13-tags* (vector :x :y :z :special))

(row13 "clos13/gf-4arg-and-3arg-eql-dispatch" 1500
  (let ((acc 0))
    (dotimes (i 64 acc)
      (let ((a (svref *cl13-as* (logand i 1)))
            (b (svref *cl13-bs* (logand (ash i -1) 1)))
            (c (svref *cl13-as* (logand (+ i s) 1)))
            (d (svref *cl13-bs* (logand (+ i s 1) 1)))
            (tag (svref *cl13-tags* (logand i 3))))
        (setq acc (logand #xffffff (+ acc (cl13-gf4 a b c d) (cl13-gf3-eql tag a b))))))))

(defgeneric cl13-cnm (obj n))
(defmethod cl13-cnm ((obj cl13-a) n) (+ (cl13-v obj) n))
(defmethod cl13-cnm :around ((obj cl13-a) n)
  (if (next-method-p)
      (call-next-method (svref *cl13-as* (if (typep obj 'cl13-a1) 1 0)) (+ n 1))
      n))

(defgeneric cl13-cnm-eql (tag n))
(defmethod cl13-cnm-eql (tag n) (+ (if (eq tag :go) 10 1) n))
(defmethod cl13-cnm-eql ((tag (eql :go)) n)
  (if (next-method-p) (call-next-method :go (+ n 5)) n))

(row13 "clos13/call-next-method-modified-args-around" 2000
  (let ((acc 0))
    (dotimes (i 64 acc)
      (setq acc (logand #xffffff (+ acc (cl13-cnm (svref *cl13-as* (logand i 1)) (+ i s))
                                    (cl13-cnm-eql (if (zerop (logand i 3)) :go :other) i)))))))

(defun cl13-even-int-p (x) (and (integerp x) (evenp x)))

(defparameter *cl13-dyn-specs*
  (vector '(and integer (not (integer -10 10)))
          '(or (member :a :b :c) (cons fixnum string))
          '(real 0.0d0 100.0d0)
          '(complex double-float)
          '(simple-array (unsigned-byte 16) (*))
          '(satisfies cl13-even-int-p)))
(defparameter *cl13-dyn-objs*
  (vector 42 (cons 5 "hi") 12.5d0 #C(1.0d0 2.0d0)
          (make-array 8 :element-type '(unsigned-byte 16) :initial-element 3)
          8 :b -5))

(row13 "clos13/dynamic-typep-compound-specs" 2500
  (let ((acc 0))
    (dotimes (i 64 acc)
      (let ((spec (svref *cl13-dyn-specs* (mod i 6)))
            (obj (svref *cl13-dyn-objs* (logand (+ i s) 7))))
        (when (typep obj spec) (incf acc (+ i 1)))))))

(defparameter *cl13-coerce-f64-list* (loop for i below 64 collect (float i 1d0)))
(defparameter *cl13-coerce-u16-list* (loop for i below 64 collect (* i 7)))
(defparameter *cl13-coerce-u64-list* (loop for i below 64 collect (+ #x100000000 i)))
(defparameter *cl13-coerce-bit-vec* (coerce (loop for i below 64 collect (logand i 1)) 'vector))
(defparameter *cl13-coerce-u32-vec*
  (let ((v (make-array 64 :element-type '(unsigned-byte 32))))
    (dotimes (i 64 v) (setf (aref v i) (+ i 10)))))

(row13 "clos13/coerce-typed-vectors-and-bit-sv" 1200
  (let ((v1 (coerce *cl13-coerce-f64-list* '(vector double-float)))
        (v2 (coerce *cl13-coerce-u16-list* '(simple-array (unsigned-byte 16) (*))))
        (v3 (coerce *cl13-coerce-u64-list* '(simple-array (unsigned-byte 64) (*))))
        (v4 (coerce *cl13-coerce-bit-vec* 'simple-bit-vector))
        (v5 (coerce *cl13-coerce-u32-vec* 'simple-vector)))
    (logand #xffffff (+ (fdigest13 (aref v1 s)) (aref v2 s) (fold13 (aref v3 s))
                        (sbit v4 s) (svref v5 s)))))

(defun cl13-two-vals (n) (values (+ n 1) (* n 2)))

(row13 "clos13/cerror-continue-find-restart-no-error" 800
  (let ((acc 0))
    (dotimes (i 16)
      (handler-bind ((simple-error (lambda (c) (continue c))))
        (cerror "Continue test" "Error ~D" i)
        (incf acc (+ i 1)))
      (restart-bind ((r13-a (lambda () 1))
                     (r13-b (lambda () 2)))
        (let ((r (find-restart 'r13-b)))
          (when (and r (eq r (find-restart r)))
            (incf acc 3))))
      (incf acc (handler-case (cl13-two-vals (+ i s))
                  (error () -1)
                  (:no-error (a b) (+ a b)))))
    (logand #xffffff acc)))

(defstruct (cl13-vf64 (:type (vector double-float))) (x 0d0) (y 0d0) (z 0d0))
(defstruct (cl13-vu16 (:type (vector (unsigned-byte 16)))) (a 0) (b 0) (c 0))
(defstruct (cl13-lrec (:type list) :named (:initial-offset 2)) (u 0) (v 0))
(defstruct (cl13-opt-boa
             (:constructor make-cl13-opt-boa (a &optional (b 10) (c 20)))
             (:constructor make-cl13-key-boa (a &key (b 10) (c 20))))
  (a 0 :type fixnum) (b 0 :type fixnum) (c 0 :type fixnum))

(row13 "clos13/defstruct-typed-vec-boa-and-offset-list" 2000
  (let ((acc 0) (dsum 0d0))
    (dotimes (i 32)
      (let ((vf (make-cl13-vf64 :x (float i 1d0) :y 2.5d0 :z 3.5d0))
            (vu (make-cl13-vu16 :a i :b (+ i 1) :c (+ i 2)))
            (lr (make-cl13-lrec :u i :v s))
            (ob (make-cl13-opt-boa i (+ i 1)))
            (kb (make-cl13-key-boa i :c (+ s 3))))
        (setf (cl13-vf64-x vf) (+ (cl13-vf64-x vf) 1.0d0))
        (setf (cl13-vu16-a vu) (+ (cl13-vu16-a vu) 2))
        (incf dsum (+ (cl13-vf64-x vf) (cl13-vf64-y vf)))
        (incf acc (+ (cl13-vu16-a vu) (cl13-vu16-c vu)
                     (if (cl13-lrec-p lr) (+ (cl13-lrec-u lr) (cl13-lrec-v lr)) 0)
                     (cl13-opt-boa-a ob) (cl13-opt-boa-b ob) (cl13-opt-boa-c ob)
                     (cl13-opt-boa-c kb)))))
    (logand #xffffff (+ acc (fdigest13 dsum)))))

(defstruct cl13-big12
  (s1 0) (s2 0) (s3 0) (s4 0) (s5 "abc") (s6 1.5d0)
  (s7 0) (s8 0) (s9 0) (s10 0) (s11 "xyz") (s12 2.5d0))

(defparameter *cl13-big-a* (make-cl13-big12 :s1 1 :s2 2 :s3 3 :s4 4 :s7 7 :s8 8 :s9 9 :s10 10))
(defparameter *cl13-big-b* (make-cl13-big12 :s1 1 :s2 2 :s3 3 :s4 4 :s5 "ABC" :s7 7 :s8 8 :s9 9 :s10 10))
(defparameter *cl13-big-c* (make-cl13-big12 :s1 1 :s2 2 :s3 3 :s4 4 :s7 7 :s8 8 :s9 9 :s10 11))

(row13 "clos13/copy-structure-12slot-and-equalp-struct" 2500
  (let ((acc 0))
    (dotimes (i 32 acc)
      (let ((cp (copy-cl13-big12 *cl13-big-a*)))
        (when (equalp cp *cl13-big-b*) (incf acc 1))
        (when (equalp cp *cl13-big-c*) (incf acc 2))
        (incf acc (the fixnum (cl13-big12-s10 cp)))))))

;;; ============================================================================
;;; 9. Hash Tables, Packages & Symbols (hash13/) — 6 rows
;;; ============================================================================

(defparameter *hs13-proto-sym*
  (let ((sym (make-symbol "PROTO")))
    (setf (get sym :a) 1 (get sym :b) 2 (get sym :c) 3)
    sym))
(defparameter *hs13-wide-pfx* (wstr13 "G13-"))

(row13 "hash13/gensym-and-copy-symbol" 1500
  (let ((*gensym-counter* 1000)
        (acc 0))
    (dotimes (i 32 acc)
      (let ((g1 (gensym "TMP-"))
            (g2 (gensym *hs13-wide-pfx*))
            (cp (copy-symbol *hs13-proto-sym* t)))
        (incf acc (+ (length (symbol-name g1)) (length (symbol-name g2)) (get cp :b)))))))

(defstruct hs13-k (name "k") (a 0 :type fixnum) (b 0 :type fixnum) (c 0 :type fixnum))
(defparameter *hs13-eqp-ht* (make-hash-table :test 'equalp))
(defparameter *hs13-u64-keys*
  (let ((v (make-array 32)))
    (dotimes (i 32 v)
      (let ((k (make-array 4 :element-type '(unsigned-byte 64))))
        (dotimes (j 4) (setf (aref k j) (+ #x9000000000000000 (* i 17) j)))
        (setf (svref v i) k)
        (setf (gethash k *hs13-eqp-ht*) i)))))
(defparameter *hs13-2d-keys*
  (let ((v (make-array 32)))
    (dotimes (i 32 v)
      (let ((k (make-array '(2 4) :initial-element i)))
        (setf (aref k 1 3) (+ i 100))
        (setf (svref v i) k)
        (setf (gethash k *hs13-eqp-ht*) (+ i 100))))))
(defparameter *hs13-st-keys*
  (let ((v (make-array 32)))
    (dotimes (i 32 v)
      (let ((k (make-hs13-k :name (format nil "key~D" i) :a i :b (* i 2) :c (* i 3))))
        (setf (svref v i) k)
        (setf (gethash k *hs13-eqp-ht*) (+ i 200))))))
(defparameter *hs13-eql-ht* (make-hash-table :test 'eql))
(defparameter *hs13-c-keys*
  (let ((v (make-array 32)))
    (dotimes (i 32 v)
      (let ((c (complex (float (+ i 1) 1d0) 0.5d0)))
        (setf (svref v i) c)
        (setf (gethash c *hs13-eql-ht*) i)))))

(row13 "hash13/equalp-u64-2d-struct-and-eql-complex" 1000
  (let ((acc 0))
    (dotimes (i 32 acc)
      (let ((uk (svref *hs13-u64-keys* i))
            (ak (svref *hs13-2d-keys* i))
            (sk (svref *hs13-st-keys* i))
            (ck (svref *hs13-c-keys* i)))
        (incf acc (the fixnum (gethash uk *hs13-eqp-ht* 0)))
        (incf acc (the fixnum (gethash ak *hs13-eqp-ht* 0)))
        (incf acc (the fixnum (gethash sk *hs13-eqp-ht* 0)))
        (remhash ck *hs13-eql-ht*)
        (setf (gethash ck *hs13-eql-ht*) (+ i s))
        (incf acc (the fixnum (gethash ck *hs13-eql-ht* 0)))))))

(defparameter *hs13-clr-ht* (make-hash-table :test 'eql :size 256))

(row13 "hash13/clrhash-256-refill-shrink-thrash" 600
  (clrhash *hs13-clr-ht*)
  (dotimes (i 256)
    (setf (gethash i *hs13-clr-ht*) (+ i s)))
  (let ((acc 0))
    (dotimes (i 256 acc)
      (incf acc (the fixnum (gethash i *hs13-clr-ht* 0))))))

(defparameter *hs13-disp-back* (bstr13 "abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"))
(defparameter *hs13-disp-strs*
  (let ((v (make-array 32)))
    (dotimes (i 32 v)
      (setf (svref v i) (make-array 12 :element-type 'base-char :displaced-to *hs13-disp-back* :displaced-index-offset i)))))
(defparameter *hs13-eq-ht*
  (let ((ht (make-hash-table :test 'equal)))
    (dotimes (i 32 ht) (setf (gethash (svref *hs13-disp-strs* i) ht) i))))
(defparameter *hs13-tests* (vector 'eq 'eql 'equal 'equalp))

(row13 "hash13/make-ht-dyn-test-and-equal-disp-keys" 1000
  (let ((acc 0))
    (dotimes (i 8)
      (let ((ht (make-hash-table :test (svref *hs13-tests* (logand (+ i s) 3))
                                 :size 32 :rehash-size 1.5 :rehash-threshold 0.8)))
        (setf (gethash i ht) (+ i s))
        (incf acc (the fixnum (gethash i ht 0)))))
    (dotimes (i 32 acc)
      (let ((k (svref *hs13-disp-strs* i)))
        (incf acc (the fixnum (gethash k *hs13-eq-ht* 0)))
        (setf (gethash k *hs13-eq-ht*) (+ i s))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (dotimes (p 6)
    (let* ((pname (format nil "HS13-U~D" p))
           (pkg (or (find-package pname) (make-package pname :use nil))))
      (dotimes (i 40)
        (export (intern (format nil "U~D-S~D" p i) pkg) pkg))))
  (let ((user (or (find-package "HS13-USER")
                  (make-package "HS13-USER"
                                :use '("HS13-U0" "HS13-U1" "HS13-U2" "HS13-U3" "HS13-U4" "HS13-U5")))))
    (dotimes (i 24)
      (intern (format nil "LOCAL-~D" i) user))))

(defparameter *hs13-user-pkg* (find-package "HS13-USER"))
(defparameter *hs13-u0-pkg* (find-package "HS13-U0"))

(row13 "hash13/pkg-iter-inherited-and-do-symbols-6pkgs" 250
  (let ((acc 0))
    (with-package-iterator (next *hs13-user-pkg* :internal :external :inherited)
      (loop
        (multiple-value-bind (more sym status) (next)
          (declare (ignore status))
          (unless more (return))
          (incf acc (length (symbol-name sym))))))
    (do-symbols (sym *hs13-user-pkg*)
      (incf acc (char-code (char (symbol-name sym) 0))))
    (do-all-symbols (sym)
      (when (eq (symbol-package sym) *hs13-u0-pkg*)
        (incf acc 1)))
    (logand #xffffff (+ acc s))))

(defparameter *hs13-wide-names*
  (let ((v (make-array 32))
        (pkg *hs13-user-pkg*))
    (dotimes (i 32 v)
      (let ((nm (concatenate 'string (string (code-char (+ #x0391 (mod i 16)))) (format nil "-SYM-~D" i))))
        (intern nm pkg)
        (setf (svref v i) nm)))))
(defparameter *hs13-deep-names*
  (let ((v (make-array 32)))
    (dotimes (i 32 v)
      (setf (svref v i) (bstr13 (format nil "U5-S~D" i))))))

(row13 "hash13/intern-find-symbol-wide-and-deep-use" 1200
  (let ((acc 0) (pkg *hs13-user-pkg*))
    (dotimes (i 32 acc)
      (multiple-value-bind (s1 st1) (find-symbol (svref *hs13-wide-names* i) pkg)
        (multiple-value-bind (s2 st2) (intern (svref *hs13-wide-names* i) pkg)
          (multiple-value-bind (s3 st3) (find-symbol (svref *hs13-deep-names* i) pkg)
            (incf acc (+ (if (and s1 (eq st1 :internal)) 1 0)
                         (if (and s2 (eq st2 :internal)) 2 0)
                         (if (and s3 (eq st3 :inherited)) 4 0)))))))))

;;; ============================================================================
;;; 10. Streams, Reader, Printer, Format & Pathnames (io13/) — 6 rows
;;; ============================================================================

(row13 "io13/format-justify-and-case-conversion" 4000
  (let ((s1 (format nil "~24<~A~;~2,'0D~;~A~>" "item" s "ok"))
        (s2 (format nil "~:(~A-~A~) ~@(~A~) ~(~A~)" "hello" "world" "test" "LOWER")))
    (logand #xffffff (+ (sdigest13 s1) (sdigest13 s2)))))

(defparameter *io13-pairs* '((a 1) (b 2) (c 3) (d 4) (e 5) (f 6)))

(row13 "io13/format-monetary-dynamic-v-cond-iter" 3000
  (let ((s1 (format nil "~2,1,10,'0@$" (+ 12.25d0 (* s 0.25d0))))
        (s2 (format nil "~v,'0D ~v,vF" 6 s 8 2 (+ 1.5d0 (* s 0.25d0))))
        (s3 (format nil "~[zero~;one~;two~;many~]" (logand s 3)))
        (s4 (format nil "~:{~A=~D; ~}" *io13-pairs*)))
    (logand #xffffff (+ (sdigest13 s1) (sdigest13 s2) (sdigest13 s3) (sdigest13 s4)))))

(defparameter *io13-scan-str*
  (bstr13 ":alpha beta -42 3.5d0 :gamma delta -128 12.25d0 :eps zeta -7 0.5d0 :eta theta -999 4.25d0"))
(defparameter *io13-wide-quoted*
  (concatenate 'string "\"hello-" (string (code-char #x03b1)) "-world-12345\""))

(row13 "io13/read-from-string-seq-scan-and-wide-str" 800
  (let ((pos 0) (len (length *io13-scan-str*)) (acc 0))
    (loop
      (multiple-value-bind (obj next) (read-from-string *io13-scan-str* nil :eof :start pos)
        (when (eq obj :eof) (return))
        (setq pos next)
        (incf acc (cond ((integerp obj) (logand #xff (abs obj)))
                        ((floatp obj) (fdigest13 obj))
                        ((symbolp obj) (length (symbol-name obj)))
                        (t 1)))
        (when (>= pos len) (return))))
    (let ((ws (read-from-string *io13-wide-quoted*)))
      (logand #xffffff (+ acc (sdigest13 ws) s)))))

(defstruct io13-node (id 0 :type fixnum) (left nil) (right nil))
(defparameter *io13-dag*
  (let* ((leaf (make-io13-node :id 99))
         (m1 (make-io13-node :id 1 :left leaf :right leaf))
         (m2 (make-io13-node :id 2 :left m1 :right leaf)))
    (make-io13-node :id 3 :left m1 :right m2)))
(defparameter *io13-disp-bv*
  (make-array 128 :element-type 'bit :displaced-to *ar13-backing-bv* :displaced-index-offset 17))
(defparameter *io13-escaped-str* (bstr13 "hello \"quoted\" path\\to\\file \"end\""))

(row13 "io13/print-circle-struct-disp-bit-escaped-float" 1000
  (let* ((*print-pretty* nil)
         (s1 (let ((*print-circle* t)) (write-to-string *io13-dag*)))
         (s2 (prin1-to-string *io13-disp-bv*))
         (s3 (prin1-to-string *io13-escaped-str*))
         (s4 (write-to-string (+ 12.25d0 (* s 0.5d0)))))
    (logand #xffffff (+ (count #\# s1) (count #\= s1)
                        (sdigest13 s2) (sdigest13 s3) (length s4)))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (setf (logical-pathname-translations "ADV13")
        '(("**;*.*.*" "/tmp/adv13/**/*.*"))))

(defparameter *io13-phys-p* (pathname "/tmp/adv13/alpha/beta/gamma/report.lisp"))
(defparameter *io13-wild-p* (pathname "/tmp/adv13/**/g*a/r*t.*"))
(defparameter *io13-log-p* (logical-pathname "ADV13:ALPHA;BETA;REPORT.LISP"))

(row13 "io13/wild-pathname-logical-namestring-match" 2500
  (let ((w1 (wild-pathname-p *io13-wild-p*))
        (w2 (wild-pathname-p *io13-phys-p*))
        (ns (namestring *io13-log-p*))
        (m1 (pathname-match-p *io13-phys-p* *io13-wild-p*)))
    (logand #xffffff (+ (if w1 1 0) (if w2 2 0) (if m1 4 0) (sdigest13 ns) s))))

(defparameter *io13-chunk* (bstr13 "abcdef0123456789ABCDEF0123456789"))
(defparameter *io13-sharp-text*
  (bstr13 "#2A((1 2 3) (4 5 6)) #*101100101011 #x1a2b #b101101 #o765 (10 20 30 40 50)"))

(row13 "io13/compound-stream-and-sharp-reader" 800
  (let ((acc 0))
    (let* ((s1 (make-string-input-stream *io13-chunk*))
           (s2 (make-string-input-stream *io13-chunk*))
           (s3 (make-string-input-stream *io13-chunk*))
           (cat (make-concatenated-stream s1 s2 s3))
           (out (make-string-output-stream))
           (echo (make-echo-stream cat out)))
      (dotimes (i 96)
        (let ((pk (peek-char nil echo nil nil)))
          (when pk
            (let ((ch (read-char echo)))
              (when (zerop (logand i 7))
                (unread-char ch echo)
                (setq ch (read-char echo)))
              (incf acc (char-code ch))))))
      (incf acc (length (get-output-stream-string out))))
    (let ((ws (with-output-to-string (o)
                (write-string *io13-chunk* o)
                (write-char (code-char #x03b1) o)
                (write-string *io13-chunk* o))))
      (incf acc (length ws)))
    (with-input-from-string (in *io13-sharp-text*)
      (let ((a (read-preserving-whitespace in))
            (bv (read in))
            (hx (read in))
            (bn (read in))
            (oc (read in)))
        (peek-char t in)
        (read-char in) ;; consume (
        (let ((dl (read-delimited-list #\) in)))
          (incf acc (+ (aref a 1 2) (length bv) hx bn oc (length dl))))))
    (logand #xffffff (+ acc s))))

;;; ============================================================================
;;; 11. Eval, JIT, Loop, Macroexpand & Compile (eval13/) — 6 rows
;;; ============================================================================

(defparameter *ev13-list* '(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16))
(defparameter *ev13-vec* #(5 12 3 19 7 24 1 15 9 22 4 18))

(row13 "eval13/eval-loop-in-across-when-max" 80
  (let ((acc 0))
    (dotimes (i 10 acc)
      (let ((r1 (eval `(loop for x in ',*ev13-list* when (evenp x) sum (+ x ,(+ i s)))))
            (r2 (eval `(loop for x across ,*ev13-vec* maximize (+ x ,i)))))
        (setq acc (logand #xffffff (+ acc (the fixnum r1) (the fixnum r2))))))))

(row13 "eval13/eval-rotatef-pushnew-getf-setf" 80
  (let ((acc 0))
    (dotimes (i 10 acc)
      (let ((r1 (eval `(let ((a ,(+ i s)) (b ,(+ i 1)) (pl (list :k 0)))
                         (rotatef a b)
                         (setf (getf pl :k) (+ a (* b 3)))
                         (getf pl :k))))
            (r2 (eval `(let ((xs (list 1 2 3 4)))
                         (pushnew ,(+ i 2) xs)
                         (length xs)))))
        (setq acc (logand #xffffff (+ acc (the fixnum r1) (the fixnum r2))))))))

(row13 "eval13/compile-small-lambdas-case-dotimes" 25
  (let ((acc 0))
    (dotimes (i 6 acc)
      (let ((f1 (compile nil `(lambda (x)
                                (case x
                                  ((1 2) (+ x ,(+ i s)))
                                  ((3 4) (* x ,(+ i 2)))
                                  (otherwise ,i)))))
            (f2 (compile nil `(lambda (n)
                                (let ((sum 0))
                                  (dotimes (j n sum)
                                    (incf sum (+ j ,i))))))))
        (setq acc (logand #xffffff (+ acc (the fixnum (funcall f1 2))
                                      (the fixnum (funcall f2 16)))))))))

(defparameter *ev13-lol* (loop for i below 32 collect (list i (+ i 1) (+ i 2) (+ i 3))))
(defparameter *ev13-fvec1*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v) (setf (aref v i) (* 0.5d0 (+ i 1))))))
(defparameter *ev13-fvec2*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v) (setf (aref v i) (* 0.25d0 (+ i 2))))))

(defun ev13-compiled-loops (lol f1 f2 seed)
  (declare (type (simple-array double-float (*)) f1 f2) (type fixnum seed))
  (let ((ap (loop for xs in lol append xs))
        (dp (loop for i fixnum from 0
                  for x double-float across f1
                  for y double-float across f2
                  sum (+ (* x y) (float i 1d0)) double-float))
        (th (loop for i fixnum below 256
                  for a fixnum = seed then (logand #xffffff (+ a i))
                  sum a fixnum)))
    (logand #xffffff (+ (length ap) (fdigest13 dp) th))))

(row13 "eval13/compiled-loop-append-multi-across-then" 2500
  (ev13-compiled-loops *ev13-lol* *ev13-fvec1* *ev13-fvec2* s))

(defparameter *ev13-macro-forms*
  (vector
   '(case k
      (0 :a) (1 :b) (2 :c) (3 :d) (4 :e) (5 :f) (6 :g) (7 :h)
      (8 :i) (9 :j) (10 :k) (11 :l) (12 :m) (13 :n) (14 :o) (15 :p)
      (16 :q) (17 :r) (18 :s) (19 :t) (otherwise :z))
   '(typecase x
      (fixnum 1) (double-float 2) (string 3) (cons 4) (vector 5) (symbol 6) (t 7))
   '(restart-case (foo x)
      (use-val (v) v)
      (retry () 0)
      (abort () nil))
   '(destructuring-bind (&whole w (a . b) &optional (c 1) &key d e f g h i &allow-other-keys) rec
      (list w a b c d e f g h i))))

(row13 "eval13/macroexpand-case-typecase-restart-dbind" 300
  (let ((acc 0))
    (dotimes (i 4 acc)
      (let ((ex (macroexpand-1 (svref *ev13-macro-forms* i))))
        (incf acc (if (consp ex) 1 0))))
    (+ acc s)))

(defvar *ev13-s1* 1)
(defvar *ev13-s2* 2)
(defvar *ev13-s3* 3)
(defvar *ev13-s4* 4)
(defparameter *ev13-db-recs*
  (vector '((1 . 2) 3 :a 10 :c 30 :f 60 :extra 99)
          '((4 . 5) 6 :b 20 :d 40 :e 50)
          '((7 . 8) 9 :a 1 :b 2 :c 3 :d 4 :e 5 :f 6)
          '((9 . 10) 0)))
(defparameter *ev13-10vals* '(1 2 3 4 5 6 7 8 9 10))

(defun ev13-dbind-and-mvb (recs vals seed)
  (let ((acc 0))
    (dotimes (i 32)
      (destructuring-bind (&whole w (x . y) z &key (a 0) (b 0) (c 0) (d 0) (e 0) (f 0) &allow-other-keys)
          (svref recs (logand (+ i seed) 3))
        (incf acc (+ (length w) x y z a b c d e f)))
      (multiple-value-bind (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) (values-list vals)
        (incf acc (+ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9))))
    (let ((ev (eval `(progv '(*ev13-s1* *ev13-s2* *ev13-s3* *ev13-s4*)
                       (list ,seed ,(+ seed 1) ,(+ seed 2) ,(+ seed 3))
                       (multiple-value-bind (q r)
                           (floor (+ *ev13-s1* *ev13-s2* *ev13-s3* *ev13-s4*) 3)
                         (+ q r))))))
      (logand #xffffff (+ acc (the fixnum ev))))))

(row13 "eval13/compiled-dbind-10val-mvb-and-eval-progv" 600
  (ev13-dbind-and-mvb *ev13-db-recs* *ev13-10vals* s))

;;; ============================================================================
;;; Runner
;;; ============================================================================

(dolist (entry (reverse *adv-benches*))
  (adv-run (car entry) (cdr entry)))
