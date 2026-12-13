;;;; Adversarial micro-benchmarks, round 10: COL, SBCL and compiled CLISP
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

(defun adv10-tmp (file)
  (let ((impl (string-upcase (lisp-implementation-type))))
    (format nil "/tmp/adv10-~A-~A"
            (cond ((search "SBCL" impl) "sbcl") ((search "CLISP" impl) "clisp") (t "col"))
            file)))

(defmacro repeat10 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row10 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat10 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun lcg10 (x) (logand #xffff (+ (* 25173 x) 13849)))
(defun dense10 (bits seed)
  (loop with x = seed with n = 1 repeat (floor bits 16)
        do (setf x (lcg10 x) n (logior (ash n 16) x)) finally (return n)))
(defun fold10 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))
(defun fdigest10 (x)
  (multiple-value-bind (m e sign) (integer-decode-float (float x 1d0))
    (logand #xffffff (+ (if (minusp sign) 1 0)
                        (* 7 (logand #xfff (+ e 2048)))
                        (ash m -36)))))
(defun sdigest10 (s)
  (let ((h (length s)))
    (dotimes (i (min 64 (length s)) (logand #xffffff h))
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. Compiler, Codegen & Control Flow (comp10/)
;;; ============================================================================

(defparameter *cp10-f64*
  (let ((v (make-array 512 :element-type 'double-float)))
    (dotimes (i 512 v) (setf (aref v i) (+ 0.5d0 (* 0.0125d0 i))))))

(defparameter *cp10-u64-a*
  (let ((v (make-array 256 :element-type '(unsigned-byte 64))))
    (dotimes (i 256 v) (setf (aref v i) (+ #x9000000000000000 (* i #x1234567))))))

(defparameter *cp10-u64-b*
  (let ((v (make-array 256 :element-type '(unsigned-byte 64))))
    (dotimes (i 256 v) (setf (aref v i) (+ #x8000000000000001 (* i #x7654321))))))

(defparameter *cp10-s64-a*
  (let ((v (make-array 256 :element-type '(signed-byte 64))))
    (dotimes (i 256 v)
      (setf (aref v i) (if (evenp i) (+ #x5000000000000000 (* i 97))
                           (- (+ #x5000000000000000 (* i 97))))))))

(defparameter *cp10-s64-b*
  (let ((v (make-array 256 :element-type '(signed-byte 64))))
    (dotimes (i 256 v)
      (setf (aref v i) (if (zerop (mod i 3)) (- (+ 17 (* i 13))) (+ 17 (* i 13)))))))

(defparameter *cp10-mixed-keys*
  (vector :k0 :k1 :k2 :k3 :k4 :k5 :k6 :k7 :k8 :k9 :k10 :k11 :k12 :k13 :k14 :k15
          :k16 :k17 :k18 :k19 :k20 :k21 :k22 :k23 0 1 2 3 4 5 6 7))

(defun cp10-catch-loop (v seed)
  (declare (type (simple-array double-float (*)) v) (type fixnum seed))
  (catch 'cp10-abort
    (let ((acc (float seed 1d0)) (n (length v)))
      (declare (type double-float acc) (type fixnum n))
      (dotimes (i n acc)
        (let ((x (aref v i)))
          (declare (type double-float x))
          (setq acc (+ (* acc 0.999d0) (* x x))))))))

(declaim (inline cp10-inline-opt cp10-inline-key))
(defun cp10-inline-opt (x &optional (scale 1.25d0) (bias 0.5d0))
  (declare (type double-float x scale bias))
  (+ (* x scale) bias))

(defun cp10-inline-key (x &key (scale 1.25d0) (bias 0.5d0))
  (declare (type double-float x scale bias))
  (+ (* x scale) bias))

(defun cp10-flet-opt-run (n seed)
  (declare (type fixnum n seed))
  (let ((acc seed))
    (declare (type fixnum acc))
    (flet ((step-fn (x &optional (mult 3) (add 7))
             (declare (type fixnum x mult add))
             (logand #xffffff (+ (* x mult) add))))
      (dotimes (i n acc)
        (setq acc (logand #xffffff (+ acc (step-fn i) (step-fn i 5) (step-fn i 5 11))))))))

(defun cp10-labels-key-run (n seed)
  (declare (type fixnum n seed))
  (let ((acc seed))
    (declare (type fixnum acc))
    (labels ((combine (x &key (a 3) (b 7))
               (declare (type fixnum x a b))
               (logand #xffffff (+ (* x a) b))))
      (dotimes (i n acc)
        (setq acc (logand #xffffff (+ acc (combine i) (combine i :a 5) (combine i :b 11 :a 2))))))))

(defun cp10-ccase-32 (k)
  (ccase k
    (0 101) (1 103) (2 107) (3 109) (4 113) (5 127) (6 131) (7 137)
    (8 139) (9 149) (10 151) (11 157) (12 163) (13 167) (14 173) (15 179)
    (16 181) (17 191) (18 193) (19 197) (20 199) (21 211) (22 223) (23 227)
    (24 229) (25 233) (26 239) (27 241) (28 251) (29 257) (30 263) (31 269)))

(defun cp10-mixed-case-32 (k)
  (case k
    (:k0 1) (:k1 2) (:k2 3) (:k3 4) (:k4 5) (:k5 6) (:k6 7) (:k7 8)
    (:k8 9) (:k9 10) (:k10 11) (:k11 12) (:k12 13) (:k13 14) (:k14 15) (:k15 16)
    (:k16 17) (:k17 18) (:k18 19) (:k19 20) (:k20 21) (:k21 22) (:k22 23) (:k23 24)
    (0 25) (1 26) (2 27) (3 28) (4 29) (5 30) (6 31) (7 32)
    (otherwise 0)))

(row10 "comp10/catch-outer-loop-f64" 500
  (fdigest10 (cp10-catch-loop *cp10-f64* s)))

(row10 "comp10/flet-optional-loop" 400
  (cp10-flet-opt-run 256 s))

(row10 "comp10/labels-key-loop" 400
  (cp10-labels-key-run 256 s))

(row10 "comp10/inline-defun-optional" 400
  (let ((v *cp10-f64*) (acc 0d0))
    (declare (type (simple-array double-float (*)) v) (type double-float acc))
    (dotimes (i 512 (fdigest10 acc))
      (setq acc (+ acc (cp10-inline-opt (aref v i)) (cp10-inline-opt (aref v i) 2.0d0))))))

(row10 "comp10/inline-defun-key" 400
  (let ((v *cp10-f64*) (acc 0d0))
    (declare (type (simple-array double-float (*)) v) (type double-float acc))
    (dotimes (i 512 (fdigest10 acc))
      (setq acc (+ acc (cp10-inline-key (aref v i) :scale 1.5d0)
                   (cp10-inline-key (aref v i) :bias 0.25d0))))))

(row10 "comp10/funcall-known-mul-cmp" 500
  (let ((acc s))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (when (funcall #'< i 200)
        (setq acc (funcall #'logand #xffffff (+ acc (funcall #'* i 7))))))))

(row10 "comp10/multi-arg-f64-range" 500
  (let ((v *cp10-f64*) (lo (+ 1.0d0 (* 0.02d0 s))) (hi (+ 5.0d0 (* 0.02d0 s))) (cnt 0))
    (declare (type (simple-array double-float (*)) v) (type double-float lo hi) (type fixnum cnt))
    (dotimes (i 512 cnt)
      (let ((x (aref v i)))
        (declare (type double-float x))
        (when (<= lo x hi) (incf cnt))
        (when (< lo x hi) (incf cnt))))))

(row10 "comp10/multi-arg-eq-neq-fixnum" 500
  (let ((cnt 0))
    (declare (type fixnum cnt))
    (dotimes (i 256 cnt)
      (let ((a (logand (+ i s) 7)) (b (logand (+ i s) 7))
            (c (logand (+ i s 1) 7)) (d (logand (+ i s 2) 7)))
        (declare (type fixnum a b c d))
        (when (= a b a b) (incf cnt))
        (when (/= a c d (+ d 1)) (incf cnt 2))))))

(row10 "comp10/reciprocal-and-3arg-div-f64" 500
  (let ((v *cp10-f64*) (acc 0d0))
    (declare (type (simple-array double-float (*)) v) (type double-float acc))
    (dotimes (i 512 (fdigest10 acc))
      (let ((x (aref v i)))
        (declare (type double-float x))
        (setq acc (+ acc (/ x) (/ x 2.0d0 3.0d0)))))))

(row10 "comp10/ccase-32-and-mixed-case" 500
  (let ((keys *cp10-mixed-keys*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 128 acc)
      (let ((idx (logand (+ i s) 31)))
        (setq acc (logand #xffffff (+ acc (cp10-ccase-32 idx)
                                      (cp10-mixed-case-32 (svref keys idx)))))))))

(row10 "comp10/s64-mod-u64-minmax-boole" 400
  (let ((ua *cp10-u64-a*) (ub *cp10-u64-b*) (sa *cp10-s64-a*) (sb *cp10-s64-b*)
        (acc 0) (facc 0d0))
    (declare (type (simple-array (unsigned-byte 64) (*)) ua ub)
             (type (simple-array (signed-byte 64) (*)) sa sb)
             (type fixnum acc) (type double-float facc))
    (dotimes (i 256 (logand #xffffff (+ acc (fdigest10 facc))))
      (let* ((u1 (aref ua i)) (u2 (aref ub i))
             (m1 (max u1 u2)) (m2 (min u1 u2))
             (b1 (logandc2 u1 u2)) (b2 (logand #xffffffffffffffff (logeqv u1 u2)))
             (r (mod (aref sa i) (aref sb i))))
        (declare (type (unsigned-byte 64) u1 u2 m1 m2 b1 b2)
                 (type (signed-byte 64) r))
        (setq acc (logand #xffffff (+ acc (logand #xffff m1) (logand #xffff m2)
                                      (logand #xffff b1) (logand #xffff b2)
                                      (logand #xffff r))))
        (setq facc (+ facc (max i 100.5d0)))))))

;;; ============================================================================
;;; 2. Arrays, Non-Simple/Displaced Views & Bit-Vectors (arr10/)
;;; ============================================================================

(defparameter *a10-fp-f64* (make-array 256 :element-type 'double-float :adjustable t :fill-pointer 0))
(defparameter *a10-fp-u32* (make-array 256 :element-type '(unsigned-byte 32) :adjustable t :fill-pointer 0))
(defparameter *a10-fp-chr* (make-array 256 :element-type 'character :adjustable t :fill-pointer 0))

(defparameter *a10-mat-f64*
  (let ((m (make-array '(32 32) :element-type 'double-float)))
    (dotimes (i 1024 m) (setf (row-major-aref m i) (* 0.5d0 (1+ i))))))

(defparameter *a10-mat-u8*
  (let ((m (make-array '(32 32) :element-type '(unsigned-byte 8))))
    (dotimes (i 1024 m) (setf (row-major-aref m i) (logand i 255)))))

(defparameter *a10-f32* (make-array 512 :element-type 'single-float :initial-element 1.0f0))
(defparameter *a10-s16* (make-array 512 :element-type '(signed-byte 16) :initial-element 0))
(defparameter *a10-u8-base* (make-array 600 :element-type '(unsigned-byte 8) :initial-element 1))
(defparameter *a10-u8-disp* (make-array 512 :element-type '(unsigned-byte 8) :displaced-to *a10-u8-base* :displaced-index-offset 32))

(defparameter *a10-s32*
  (let ((v (make-array 512 :element-type '(signed-byte 32))))
    (dotimes (i 512 v) (setf (aref v i) (- (* i 7) 1000)))))
(defparameter *a10-u64*
  (let ((v (make-array 512 :element-type '(unsigned-byte 64))))
    (dotimes (i 512 v) (setf (aref v i) (+ #x1000000000000000 i)))))
(defparameter *a10-u2*
  (let ((v (make-array 512 :element-type '(unsigned-byte 2))))
    (dotimes (i 512 v) (setf (aref v i) (logand i 3)))))

(defparameter *a10-mat-s16* (make-array '(32 32) :element-type '(signed-byte 16) :initial-element 0))
(defparameter *a10-mat-bit* (make-array '(32 32) :element-type 'bit :initial-element 0))
(defparameter *a10-mat-f64-base* (make-array 1200 :element-type 'double-float :initial-element 1.0d0))
(defparameter *a10-mat-f64-disp* (make-array '(32 32) :element-type 'double-float :displaced-to *a10-mat-f64-base* :displaced-index-offset 64))

(defparameter *a10-adj-u16* (make-array 512 :element-type '(unsigned-byte 16) :adjustable t :initial-element 7))
(defparameter *a10-bit-base*
  (let ((v (make-array 600 :element-type 'bit)))
    (dotimes (i 600 v) (setf (sbit v i) (logand i 1)))))
(defparameter *a10-bit-disp* (make-array 512 :element-type 'bit :displaced-to *a10-bit-base* :displaced-index-offset 17))

(defparameter *a10-adj-str*
  (let ((s (make-array 512 :element-type 'character :adjustable t :fill-pointer 512 :initial-element #\a)))
    (dotimes (i 512 s) (setf (char s i) (code-char (+ 65 (mod i 26)))))))
(defparameter *a10-disp-str* (make-array 256 :element-type 'character :displaced-to *a10-adj-str* :displaced-index-offset 64))

(defparameter *a10-u8-list* (loop for i below 256 collect (logand i 255)))
(defparameter *a10-f64-list* (loop for i below 256 collect (float i 1d0)))
(defparameter *a10-3d-list*
  (loop for i below 6 collect
        (loop for j below 6 collect
              (loop for k below 6 collect (float (+ (* i 36) (* j 6) k) 1d0)))))

(defparameter *a10-bit-alias-base*
  (let ((v (make-array 4096 :element-type 'bit)))
    (dotimes (i 4096 v) (setf (sbit v i) (logand (ash (* i 17) -2) 1)))))
(defparameter *a10-bit-w1* (make-array 2048 :element-type 'bit :displaced-to *a10-bit-alias-base* :displaced-index-offset 0))
(defparameter *a10-bit-w2* (make-array 2048 :element-type 'bit :displaced-to *a10-bit-alias-base* :displaced-index-offset 37))
(defparameter *a10-bit-w3* (make-array 2048 :element-type 'bit :displaced-to *a10-bit-alias-base* :displaced-index-offset 113))
(defparameter *a10-bit-2d-a* (make-array '(32 32) :element-type 'bit :initial-element 1))
(defparameter *a10-bit-2d-b* (make-array '(32 32) :element-type 'bit :initial-element 0))
(defparameter *a10-bit-2d-c* (make-array '(32 32) :element-type 'bit :initial-element 0))

(defun a10-untyped-write-f32 (v seed)
  (dotimes (i 512) (setf (aref v i) (float (+ i seed) 1f0)))
  (fdigest10 (aref v 511)))

(defun a10-untyped-write-int (v seed)
  (dotimes (i 512) (setf (aref v i) (logand (+ i seed) 255)))
  (aref v 511))

(defun a10-untyped-sum (v)
  (let ((acc 0))
    (dotimes (i 512 acc)
      (setq acc (logand #xffffff (+ acc (logand #xffff (aref v i))))))))

(defun a10-untyped-write2d-int (m mask seed)
  (dotimes (i 32)
    (dotimes (j 32)
      (setf (aref m i j) (logand (+ i j seed) mask))))
  (aref m 31 31))

(defun a10-untyped-write2d-f64 (m seed)
  (let ((base (float seed 1d0)))
    (dotimes (i 32)
      (dotimes (j 32)
        (setf (aref m i j) (+ base (float (+ i j) 1d0))))))
  (fdigest10 (aref m 31 31)))

(row10 "arr10/vector-pop-f64-u32-char" 300
  (let ((vf *a10-fp-f64*) (vu *a10-fp-u32*) (vc *a10-fp-chr*) (acc 0))
    (setf (fill-pointer vf) 0 (fill-pointer vu) 0 (fill-pointer vc) 0)
    (dotimes (i 128)
      (vector-push (float (+ i s) 1d0) vf)
      (vector-push (+ i s) vu)
      (vector-push (code-char (+ 65 (mod (+ i s) 26))) vc))
    (dotimes (i 128 acc)
      (setq acc (logand #xffffff (+ acc (truncate (vector-pop vf))
                                    (vector-pop vu) (char-code (vector-pop vc))))))))

(row10 "arr10/vpe-u64-and-c128" 250
  (let ((vu (make-array 16 :element-type '(unsigned-byte 64) :adjustable t :fill-pointer 0))
        (vc (make-array 16 :element-type '(complex double-float) :adjustable t :fill-pointer 0)))
    (dotimes (i 128)
      (vector-push-extend (+ #x1000000000000000 i s) vu)
      (vector-push-extend (complex (float i 1d0) (float s 1d0)) vc))
    (logand #xffffff (+ (logand #xffff (aref vu 127))
                        (fdigest10 (realpart (aref vc 127)))))))

(row10 "arr10/vpe-3arg-extension" 250
  (let ((vu (make-array 16 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0))
        (vf (make-array 16 :element-type 'double-float :adjustable t :fill-pointer 0)))
    (dotimes (i 256)
      (vector-push-extend (logand (+ i s) 255) vu 64)
      (vector-push-extend (float (+ i s) 1d0) vf 64))
    (logand #xffffff (+ (aref vu 255) (fdigest10 (aref vf 255))))))

(row10 "arr10/row-major-aref-setf-2d-f64" 250
  (let ((m *a10-mat-f64*) (delta (* 0.001d0 (1+ s))))
    (declare (type (simple-array double-float (* *)) m) (type double-float delta))
    (dotimes (i 1024)
      (setf (row-major-aref m i) (+ (row-major-aref m i) delta)))
    (fdigest10 (row-major-aref m 1023))))

(row10 "arr10/row-major-aref-setf-2d-u8" 300
  (let ((m *a10-mat-u8*))
    (declare (type (simple-array (unsigned-byte 8) (* *)) m))
    (dotimes (i 1024)
      (setf (row-major-aref m i) (logand (+ (row-major-aref m i) s 1) 255)))
    (row-major-aref m 1023)))

(row10 "arr10/untyped-aset-f32-s16-disp" 250
  (logand #xffffff (+ (a10-untyped-write-f32 *a10-f32* s)
                      (a10-untyped-write-int *a10-s16* s)
                      (a10-untyped-write-int *a10-u8-disp* s))))

(row10 "arr10/untyped-aref-s32-u64-u2" 250
  (logand #xffffff (+ (a10-untyped-sum *a10-s32*)
                      (a10-untyped-sum *a10-u64*)
                      (a10-untyped-sum *a10-u2*))))

(row10 "arr10/untyped-aset2-s16-bit-disp" 150
  (logand #xffffff (+ (a10-untyped-write2d-int *a10-mat-s16* 255 s)
                      (a10-untyped-write2d-int *a10-mat-bit* 1 s)
                      (a10-untyped-write2d-f64 *a10-mat-f64-disp* s))))

(row10 "arr10/typed-adj-u16-and-disp-bit" 300
  (let ((au *a10-adj-u16*) (db *a10-bit-disp*) (acc 0))
    (declare (type (array (unsigned-byte 16) (*)) au)
             (type (array bit (*)) db) (type fixnum acc))
    (dotimes (i 512 acc)
      (setf (aref au i) (logand (+ i s) #xffff))
      (setf (aref db i) (logand (+ i s) 1))
      (setq acc (logand #xffffff (+ acc (aref au i) (aref db i)))))))

(row10 "arr10/char-setf-adj-and-disp-str" 300
  (let ((as *a10-adj-str*) (ds *a10-disp-str*) (acc 0))
    (declare (type string as ds) (type fixnum acc))
    (dotimes (i 256 acc)
      (setf (char as i) (code-char (+ 65 (mod (+ i s) 26))))
      (setq acc (logand #xffffff (+ acc (char-code (char ds i))))))))

(row10 "arr10/make-array-init-contents-1d-3d" 200
  (let ((v1 (make-array 256 :element-type '(unsigned-byte 8) :initial-contents *a10-u8-list*))
        (v2 (make-array 256 :element-type 'double-float :initial-contents *a10-f64-list*))
        (a3 (make-array '(6 6 6) :element-type 'double-float :initial-contents *a10-3d-list*)))
    (logand #xffffff (+ (aref v1 s) (fdigest10 (aref v2 s))
                        (fdigest10 (aref a3 5 5 5))))))

(row10 "arr10/adjust-array-bit-and-nonadj" 200
  (let* ((b (make-array '(32 32) :element-type 'bit :adjustable t :initial-element 1))
         (b2 (adjust-array b '(40 40) :initial-element 0))
         (u (make-array 256 :element-type '(unsigned-byte 8) :initial-element (logand s 255)))
         (u2 (adjust-array u 384 :initial-element 7)))
    (logand #xffffff (+ (aref b2 31 31) (aref b2 39 39) (aref u2 0) (aref u2 383)))))

(row10 "arr10/array-meta-1d-inbounds-fp" 500
  (let ((m *a10-mat-f64*) (v *a10-adj-str*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 128 acc)
      (setf (fill-pointer v) (+ 100 (logand (+ i s) 127)))
      (when (array-in-bounds-p v i)
        (setq acc (logand #xffffff (+ acc (array-row-major-index v i)
                                      (array-dimension m 1)
                                      (array-total-size m))))))))

(row10 "arr10/bit-op-aliased-disp-and-2d" 300
  (bit-xor *a10-bit-w1* *a10-bit-w2* *a10-bit-w3*)
  (bit-andc1 *a10-bit-2d-a* *a10-bit-2d-b* *a10-bit-2d-c*)
  (logand #xffffff (+ (bit *a10-bit-w3* s) (aref *a10-bit-2d-c* (logand s 31) 0))))

;;; ============================================================================
;;; 3. Numerics — Floats, Rounding, Complex, Ratios, Bignums & Random (num10/)
;;; ============================================================================

(defparameter *n10-f64*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v)
      (setf (aref v i) (* (if (evenp i) 1d0 -1d0) (+ 0.375d0 (* 0.173d0 i)))))))

(defparameter *n10-f32-a*
  (let ((v (make-array 256 :element-type 'single-float)))
    (dotimes (i 256 v)
      (setf (aref v i) (float (* (if (evenp i) 1f0 -1f0) (+ 0.375f0 (* 0.125f0 (mod i 32)))) 1f0)))))

(defparameter *n10-f32-pos*
  (let ((v (make-array 256 :element-type 'single-float)))
    (dotimes (i 256 v)
      (setf (aref v i) (float (+ 1.05f0 (* 0.015f0 (mod i 64))) 1f0)))))

(defparameter *n10-f32-exp*
  (let ((v (make-array 256 :element-type 'single-float)))
    (dotimes (i 256 v)
      (setf (aref v i) (float (+ 1.25f0 (* 0.05f0 (mod i 32))) 1f0)))))

(defparameter *n10-c128*
  (let ((v (make-array 64 :element-type '(complex double-float))))
    (dotimes (i 64 v)
      (setf (aref v i) (complex (+ 0.5d0 (* 0.01d0 i)) (+ 0.25d0 (* 0.008d0 i)))))))

(defparameter *n10-c64*
  (let ((v (make-array 64 :element-type '(complex single-float))))
    (dotimes (i 64 v)
      (setf (aref v i) (complex (float (+ 0.5f0 (* 0.02f0 i)) 1f0)
                                (float (+ 0.25f0 (* 0.015f0 i)) 1f0))))))

(defparameter *n10-ratios-big*
  (coerce (loop for i below 64 collect
                (/ (+ #x1000000000 (* i 97)) (+ #x1000000003 (* i 101))))
          'vector))

(defparameter *n10-ratios-small*
  (coerce (loop for i below 64 collect
                (/ (* (if (evenp i) 1 -1) (+ 13 (* i 7))) (+ 5 (mod i 11))))
          'vector))

(defparameter *n10-big128*
  (coerce (loop for i below 64 collect (dense10 128 (+ 19 i))) 'vector))
(defparameter *n10-big1024-a*
  (coerce (loop for i below 64 collect (* (if (evenp i) 1 -1) (dense10 1024 (+ 31 i)))) 'vector))
(defparameter *n10-big1024-b*
  (coerce (loop for i below 64 collect (dense10 1024 (+ 107 (* i 3)))) 'vector))
(defparameter *n10-fix-vec*
  (coerce (loop for i below 256 collect (+ 1000 (* i 13579))) 'vector))
(defparameter *n10-rstate* (make-random-state t))

(row10 "num10/float-sign-1arg-f64-2arg-f32" 400
  (let ((fd *n10-f64*) (fs *n10-f32-a*) (ad 0d0) (as 0f0))
    (declare (type (simple-array double-float (*)) fd)
             (type (simple-array single-float (*)) fs)
             (type double-float ad) (type single-float as))
    (dotimes (i 256 (logand #xffffff (+ (fdigest10 ad) (fdigest10 as))))
      (setq ad (+ ad (float-sign (aref fd i))))
      (setq as (+ as (float-sign (aref fs i) (aref fs (logand (+ i s) 255))))))))

(row10 "num10/ffloor-fround-2val-f64" 400
  (let ((fd *n10-f64*) (acc 0d0))
    (declare (type (simple-array double-float (*)) fd) (type double-float acc))
    (dotimes (i 256 (fdigest10 acc))
      (let ((x (aref fd i)))
        (declare (type double-float x))
        (multiple-value-bind (q1 r1) (ffloor x)
          (declare (type double-float q1 r1))
          (multiple-value-bind (q2 r2) (fround x)
            (declare (type double-float q2 r2))
            (setq acc (+ acc q1 (* 0.5d0 r1) q2 (* 0.25d0 r2)))))))))

(row10 "num10/ftruncate-ffloor-2arg-f32" 400
  (let ((fs *n10-f32-a*) (acc 0f0))
    (declare (type (simple-array single-float (*)) fs) (type single-float acc))
    (dotimes (i 256 (fdigest10 acc))
      (let ((x (aref fs i)))
        (declare (type single-float x))
        (multiple-value-bind (q1 r1) (ftruncate x 2.5f0)
          (multiple-value-bind (q2 r2) (ffloor x 3.25f0)
            (setq acc (+ acc q1 r1 q2 r2))))))))

(row10 "num10/floor-round-1arg-f32" 400
  (let ((fs *n10-f32-a*) (acc 0))
    (declare (type (simple-array single-float (*)) fs) (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((x (aref fs i)))
        (declare (type single-float x))
        (setq acc (logand #xffffff (+ acc (floor x) (round x) (truncate x))))))))

(row10 "num10/floor-trunc-round-2arg-neg-f64" 400
  (let ((fd *n10-f64*) (acc 0))
    (declare (type (simple-array double-float (*)) fd) (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((x (aref fd i)))
        (declare (type double-float x))
        (setq acc (logand #xffffff (+ acc (floor x 3.5d0) (truncate x 3.5d0) (round x 2.5d0))))))))

(row10 "num10/mod-rem-f64-f32" 400
  (let ((fd *n10-f64*) (fs *n10-f32-a*) (ad 0d0) (as 0f0))
    (declare (type (simple-array double-float (*)) fd)
             (type (simple-array single-float (*)) fs)
             (type double-float ad) (type single-float as))
    (dotimes (i 256 (logand #xffffff (+ (fdigest10 ad) (fdigest10 as))))
      (setq ad (+ ad (mod (aref fd i) 6.283185307179586d0) (rem (aref fd i) 2.5d0)))
      (setq as (+ as (mod (aref fs i) 3.0f0) (rem (aref fs i) 1.5f0))))))

(row10 "num10/rational-f32-and-float-prec" 400
  (let ((fs *n10-f32-a*) (fd *n10-f64*) (acc 0))
    (declare (type (simple-array single-float (*)) fs)
             (type (simple-array double-float (*)) fd) (type fixnum acc))
    (dotimes (i 128 acc)
      (let ((r (rational (aref fs i))))
        (setq acc (logand #xffffff (+ acc (fold10 (numerator r))
                                      (fold10 (denominator r))
                                      (float-precision (aref fd i)))))))))

(row10 "num10/decode-float-f64" 500
  (let ((fd *n10-f64*) (acc 0d0) (esum 0))
    (declare (type (simple-array double-float (*)) fd)
             (type double-float acc) (type fixnum esum))
    (dotimes (i 256 (logand #xffffff (+ esum (fdigest10 acc))))
      (multiple-value-bind (sig exp sign) (decode-float (aref fd i))
        (declare (type double-float sig sign) (type fixnum exp))
        (setq acc (+ acc (* sig sign)) esum (+ esum exp))))))

(row10 "num10/f32-hyperbolic-and-expt" 200
  (let ((fp *n10-f32-pos*) (fe *n10-f32-exp*) (acc 0f0))
    (declare (type (simple-array single-float (*)) fp fe) (type single-float acc))
    (dotimes (i 128 (fdigest10 acc))
      (let ((x (aref fp i)) (y (aref fe i)))
        (declare (type single-float x y))
        (setq acc (+ acc (sinh (* 0.5f0 x)) (cosh (* 0.5f0 x))
                     (tanh x) (asinh x) (expt x y)))))))

(row10 "num10/expt-c128-fixnum-and-c128" 250
  (let ((vc *n10-c128*) (acc #C(0d0 0d0)))
    (dotimes (i 64 (logand #xffffff (+ (fdigest10 (realpart acc)) (fdigest10 (imagpart acc)))))
      (let* ((z (aref vc i))
             (p1 (expt z (+ 5 (logand (+ i s) 7))))
             (p2 (expt z #C(1.25d0 0.1d0))))
        (setq acc (+ acc p1 p2))))))

(row10 "num10/signum-c64-and-trig-c128" 250
  (let ((vc64 *n10-c64*) (vc128 *n10-c128*) (rsum 0d0))
    (dotimes (i 64 (fdigest10 rsum))
      (let* ((u (signum (aref vc64 i)))
             (z (aref vc128 i))
             (w (+ (sin z) (cos z) (sqrt z))))
        (setq rsum (+ rsum (float (realpart u) 1d0) (realpart w) (imagpart w)))))))

(row10 "num10/ratio-40bit-and-floor-mod" 300
  (let ((rb *n10-ratios-big*) (rs *n10-ratios-small*) (acc 0))
    (dotimes (i 64 acc)
      (let* ((r1 (svref rb i))
             (r2 (svref rb (logand (+ i s 1) 63)))
             (sum (+ r1 r2))
             (prod (* r1 r2))
             (s1 (svref rs i))
             (s2 (svref rs (logand (+ i s 7) 63))))
        (multiple-value-bind (q rem) (floor s1 (if (zerop s2) 1/3 s2))
          (setq acc (logand #xffffff (+ acc (fold10 (numerator sum))
                                        (fold10 (numerator prod))
                                        (logand #xffff q)
                                        (fold10 (numerator rem))))))))))

(row10 "num10/multi-arg-gcd-lcm-logeqv" 400
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((a (+ 12 (* (+ i s) 6))) (b (+ 18 (* (+ i s) 9)))
            (c (+ 24 (* (+ i s) 12))) (d (+ 30 (* (+ i s) 15))))
        (setq acc (logand #xffffff (+ acc (gcd a b c d)
                                      (logand #xffff (lcm (+ 2 (mod i 11)) (+ 3 (mod i 13))
                                                          (+ 4 (mod i 17)) (+ 5 (mod i 19))))
                                      (logand #xffff (logeqv a b c d)))))))))

(row10 "num10/expt-bignum-and-4755b" 60
  (let ((b1 (expt (svref *n10-big128* s) 16))
        (b2 (expt (+ 3 (logand s 3)) 2400)))
    (logand #xffffff (+ (fold10 b1) (fold10 b2)))))

(row10 "num10/bignum-logior-xor-ash-logcount" 200
  (let ((ba *n10-big1024-a*) (bb *n10-big1024-b*) (fv *n10-fix-vec*) (acc 0))
    (dotimes (i 64)
      (let* ((x (svref ba i)) (y (svref bb (logand (+ i s) 63)))
             (r1 (logior x y)) (r2 (logxor x y)) (r3 (logandc2 x y))
             (r4 (ash y 37)) (r5 (ash y -37)))
        (setq acc (logand #xffffff (+ acc (fold10 r1) (fold10 r2) (fold10 r3)
                                      (fold10 r4) (fold10 r5))))))
    (dotimes (i 256 acc)
      (setq acc (logand #xffffff (+ acc (logcount (svref fv i))))))))

(row10 "num10/random-dyn-f64-and-copy-state" 200
  (let ((rs (make-random-state *n10-rstate*)) (acc 0d0))
    (dotimes (i 128)
      (let ((bound (+ 1.0d0 (* 0.25d0 (1+ (logand (+ i s) 31))))))
        (setq acc (+ acc (random bound rs)))))
    ;; Return deterministic checksum of loop count so SBCL/CLISP/COL match (random is impl-specific)
    (setq *adv-sink* acc)
    (+ s 128)))

;;; ============================================================================
;;; 4. CLOS & MOP (clos10/)
;;; ============================================================================

(defclass cl10-a0 () ((v :initarg :v :initform 1 :accessor cl10-v)))
(defclass cl10-a1 (cl10-a0) ())
(defclass cl10-a2 (cl10-a0) ())
(defclass cl10-a3 (cl10-a0) ())
(defclass cl10-a4 (cl10-a0) ())
(defclass cl10-a5 (cl10-a0) ())
(defclass cl10-a6 (cl10-a0) ())
(defclass cl10-a7 (cl10-a0) ())

(defgeneric cl10-gf3 (x y z))
(defmethod cl10-gf3 ((x cl10-a0) (y cl10-a0) (z cl10-a0)) (+ (cl10-v x) (cl10-v y) (cl10-v z)))
(defmethod cl10-gf3 ((x cl10-a1) (y cl10-a2) (z cl10-a3)) (+ (* 2 (cl10-v x)) (cl10-v y) (cl10-v z)))
(defmethod cl10-gf3 ((x cl10-a4) (y cl10-a5) (z cl10-a6)) (+ (cl10-v x) (* 3 (cl10-v y)) (cl10-v z)))

(defgeneric cl10-gf3-opt (x y z &optional extra))
(defvar *cl10-side* 0)
(defmethod cl10-gf3-opt :before ((x cl10-a0) (y cl10-a0) (z cl10-a0) &optional (extra 0))
  (incf *cl10-side* extra))
(defmethod cl10-gf3-opt ((x cl10-a0) (y cl10-a0) (z cl10-a0) &optional (extra 5))
  (+ (cl10-v x) (cl10-v y) (cl10-v z) extra))
(defmethod cl10-gf3-opt :after ((x cl10-a0) (y cl10-a0) (z cl10-a0) &optional (extra 0))
  (declare (ignore extra))
  (incf *cl10-side*))

(defgeneric cl10-gf2-key (x y &key scale))
(defmethod cl10-gf2-key :before ((x cl10-a0) (y cl10-a0) &key (scale 1))
  (incf *cl10-side* scale))
(defmethod cl10-gf2-key ((x cl10-a0) (y cl10-a0) &key (scale 2))
  (* (+ (cl10-v x) (cl10-v y)) scale))
(defmethod cl10-gf2-key :after ((x cl10-a0) (y cl10-a0) &key (scale 1))
  (declare (ignore scale))
  (incf *cl10-side*))

(defgeneric cl10-gf2-poly (x y))
(defmethod cl10-gf2-poly ((x cl10-a0) (y cl10-a0)) (+ (cl10-v x) (cl10-v y)))
(defmethod cl10-gf2-poly ((x cl10-a1) (y cl10-a0)) (+ (* 2 (cl10-v x)) (cl10-v y)))
(defmethod cl10-gf2-poly ((x cl10-a2) (y cl10-a0)) (+ (* 3 (cl10-v x)) (cl10-v y)))
(defmethod cl10-gf2-poly ((x cl10-a3) (y cl10-a0)) (+ (* 4 (cl10-v x)) (cl10-v y)))
(defmethod cl10-gf2-poly ((x cl10-a0) (y cl10-a4)) (+ (cl10-v x) (* 5 (cl10-v y))))
(defmethod cl10-gf2-poly ((x cl10-a0) (y cl10-a5)) (+ (cl10-v x) (* 6 (cl10-v y))))
(defmethod cl10-gf2-poly ((x cl10-a6) (y cl10-a7)) (+ (* 7 (cl10-v x)) (* 8 (cl10-v y))))

(define-method-combination cl10-weighted ()
  ((primary () :required t))
  (:arguments obj mult)
  `(let ((m (if (integerp ,mult) ,mult 1)))
     (+ m ,@(mapcar (lambda (method) `(call-method ,method)) primary))))

(defgeneric cl10-lfmc (obj mult)
  (:method-combination cl10-weighted))
(defmethod cl10-lfmc ((obj cl10-a0) mult) (declare (ignore mult)) (cl10-v obj))
(defmethod cl10-lfmc ((obj cl10-a1) mult) (declare (ignore mult)) (* 2 (cl10-v obj)))
(defmethod cl10-lfmc ((obj cl10-a2) mult) (declare (ignore mult)) (* 3 (cl10-v obj)))

(defclass cl10-wide ()
  ((s0 :initform 0) (s1 :initform 1) (s2 :initform 2) (s3 :initform 3)
   (s4 :initform 4) (s5 :initform 5) (s6 :initform 6) (s7 :initform 7)
   (s8 :initform 8) (s9 :initform 9) (s10 :initform 10) (s11 :initform 11)
   (s12 :initform 12) (s13 :initform 13) (s14 :initform 14) (s15 :initform 15)))

(defstruct cl10-st1 (x 1) (y 2))
(defstruct cl10-st2 (z 3) (x 4) (y 5))
(defstruct cl10-st3 (a 6) (b 7) (x 8))

(defparameter *cl10-objs*
  (vector (make-instance 'cl10-a0 :v 1) (make-instance 'cl10-a1 :v 2)
          (make-instance 'cl10-a2 :v 3) (make-instance 'cl10-a3 :v 4)
          (make-instance 'cl10-a4 :v 5) (make-instance 'cl10-a5 :v 6)
          (make-instance 'cl10-a6 :v 7) (make-instance 'cl10-a7 :v 8)))
(defparameter *cl10-gf3-var* #'cl10-gf3)
(defparameter *cl10-mixed-objs*
  (vector (make-cl10-st1) #'cl10-gf3 #'car #(1 2 3) (svref *cl10-objs* 0)
          (make-cl10-st2) #'cl10-gf2-poly #'cdr))
(defparameter *cl10-structs*
  (vector (make-cl10-st1 :x 10) (make-cl10-st2 :x 20) (make-cl10-st3 :x 30)))
(defparameter *cl10-wide-insts*
  (coerce (loop for i below 64 collect (make-instance 'cl10-wide)) 'vector))

(row10 "clos10/gf-3arg-indirect-funcall" 400
  (let ((fn *cl10-gf3-var*) (objs *cl10-objs*) (acc 0))
    (dotimes (i 64 acc)
      (setq acc (logand #xffffff (+ acc (funcall fn (svref objs (logand i 7))
                                                 (svref objs (logand (+ i 1) 7))
                                                 (svref objs (logand (+ i 2) 7)))))))))

(row10 "clos10/gf-3arg-opt-before-after" 400
  (let ((objs *cl10-objs*) (acc 0))
    (setq *cl10-side* 0)
    (dotimes (i 64 (logand #xffffff (+ acc *cl10-side*)))
      (setq acc (logand #xffffff (+ acc (cl10-gf3-opt (svref objs (logand i 7))
                                                      (svref objs (logand (+ i 1) 7))
                                                      (svref objs (logand (+ i 2) 7))
                                                      (logand (+ i s) 7))))))))

(row10 "clos10/gf-2arg-key-before-after" 400
  (let ((objs *cl10-objs*) (acc 0))
    (setq *cl10-side* 0)
    (dotimes (i 64 (logand #xffffff (+ acc *cl10-side*)))
      (setq acc (logand #xffffff (+ acc (cl10-gf2-key (svref objs (logand i 7))
                                                      (svref objs (logand (+ i 3) 7))
                                                      :scale (1+ (logand (+ i s) 3)))))))))

(row10 "clos10/gf-2arg-poly-8x8" 400
  (let ((objs *cl10-objs*) (acc 0))
    (dotimes (i 8 acc)
      (dotimes (j 8)
        (setq acc (logand #xffffff (+ acc (cl10-gf2-poly (svref objs i) (svref objs j)))))))))

(row10 "clos10/long-form-method-comb" 400
  (let ((objs *cl10-objs*) (acc 0))
    (dotimes (i 64 acc)
      (setq acc (logand #xffffff (+ acc (cl10-lfmc (svref objs (mod i 3)) (logand (+ i s) 7))))))))

(row10 "clos10/make-instances-obsolete" 40
  (let ((cls (find-class 'cl10-wide)) (insts *cl10-wide-insts*) (acc 0))
    (make-instances-obsolete cls)
    (dotimes (i 64 acc)
      (let ((obj (svref insts i)))
        (setq acc (logand #xffffff (+ acc (slot-value obj 's0) (slot-value obj 's15))))))))

(row10 "clos10/compute-applicable-find-method" 200
  (let* ((gf #'cl10-gf2-poly)
         (c0 (find-class 'cl10-a0)) (c1 (find-class 'cl10-a1))
         (o1 (svref *cl10-objs* 1)) (o4 (svref *cl10-objs* 4))
         (acc 0))
    (dotimes (i 32 acc)
      (let ((ms (compute-applicable-methods gf (list o1 o4)))
            (m (find-method gf nil (list c1 c0) nil)))
        (setq acc (logand #xffffff (+ acc (length ms) (if m 1 0))))))))

(row10 "clos10/class-of-and-type-of-mixed" 400
  (let ((objs *cl10-mixed-objs*) (acc 0))
    (dotimes (i 64 acc)
      (let* ((o (svref objs (logand i 7)))
             (c (class-of o))
             (ty (type-of o)))
        (setq acc (logand #xffffff (+ acc (if c 1 0) (if ty 2 0))))))))

(row10 "clos10/slot-value-poly-structs" 400
  (let ((sts *cl10-structs*) (acc 0))
    (dotimes (i 96 acc)
      (let ((st (svref sts (mod i 3))))
        (setf (slot-value st 'x) (logand (+ i s) 255))
        (setq acc (logand #xffffff (+ acc (slot-value st 'x))))))))

;;; ============================================================================
;;; 5. Conditions, Restarts & Dynamic Control (cond10/)
;;; ============================================================================

(define-condition c10-err-a (error) ((code :initarg :code :reader c10-code)))
(define-condition c10-err-b (error) ((code :initarg :code :reader c10-code)))
(define-condition c10-warn (warning) ((code :initarg :code :reader c10-code)))

(defvar *c10-sp1* 1)
(defvar *c10-sp2* 2)
(defvar *c10-sp3* 3)
(defparameter *c10-sp-syms* '(*c10-sp1* *c10-sp2* *c10-sp3*))

(row10 "cond10/handler-case-signal-2clauses" 400
  (let ((acc 0))
    (dotimes (i 32 acc)
      (setq acc (logand #xffffff
                        (+ acc
                           (handler-case
                               (if (evenp i)
                                   (error 'c10-err-a :code (+ i s))
                                   (error 'c10-err-b :code (+ i s 10)))
                             (c10-err-a (c) (c10-code c))
                             (c10-err-b (c) (* 2 (c10-code c)))
                             (error () 0))))))))

(row10 "cond10/warn-muffle-warning" 200
  (let ((cnt 0))
    (handler-bind ((warning (lambda (c) (incf cnt) (muffle-warning c))))
      (dotimes (i 32 cnt)
        (warn 'c10-warn :code (+ i s))))))

(row10 "cond10/restart-case-2clauses-invoke" 300
  (let ((acc 0))
    (dotimes (i 32 acc)
      (setq acc (logand #xffffff
                        (+ acc
                           (restart-case
                               (if (evenp i)
                                   (invoke-restart 'c10-use-val (+ i s) 3)
                                   (invoke-restart 'c10-alt-val (+ i s)))
                             (c10-use-val (a b) (+ a (* b 7)))
                             (c10-alt-val (a) (* a 5))
                             (c10-abort () 0))))))))

(row10 "cond10/with-simple-restart-unused" 400
  (let ((acc 0))
    (dotimes (i 64 acc)
      (with-simple-restart (c10-skip "Skip step ~D" i)
        (let ((r (find-restart 'c10-skip)))
          (setq acc (logand #xffffff (+ acc (if r 1 0) i s))))))))

(row10 "cond10/compute-restarts-loop" 300
  (let ((acc 0))
    (restart-case
        (restart-case
            (dotimes (i 32 acc)
              (let ((rs (compute-restarts)))
                (setq *adv-sink* rs)
                (setq acc (logand #xffffff (+ acc (if (>= (length rs) 2) 1 0))))))
          (c10-r2 () 2))
      (c10-r1 () 1))))

(row10 "cond10/progv-3-specials" 400
  (let ((syms *c10-sp-syms*) (acc 0))
    (dotimes (i 64 acc)
      (progv syms (list i (+ i s) (* i 3))
        (setq acc (logand #xffffff (+ acc *c10-sp1* *c10-sp2* *c10-sp3*)))))))

;;; ============================================================================
;;; 6. Lists, Trees, Alists & Sets (list10/)
;;; ============================================================================

(defparameter *l10-pairs* (loop for i below 64 collect (cons i (* i 3))))
(defparameter *l10-strs* (loop for i below 64 collect (format nil "Key-~2,'0D" i)))
(defparameter *l10-ralist* (loop for i below 64 collect (cons i (list 'v (mod i 32)))))
(defparameter *l10-tree*
  (labels ((mk (d v)
             (if (zerop d) (list 'leaf (mod v 32))
                 (cons (mk (1- d) (* 2 v)) (mk (1- d) (1+ (* 2 v)))))))
    (mk 7 1)))
(defparameter *l10-sublis-alist*
  (loop for i below 30 collect (cons (list 'leaf i) (list 'rep (* i 2)))))
(defparameter *l10-set-big* (loop for i below 400 collect (cons i (logand i 31))))
(defparameter *l10-set-small* (loop for i below 12 collect (cons (* i 25) i)))
(defparameter *l10-m1* (loop for i below 64 collect i))
(defparameter *l10-m2* (loop for i below 64 collect (+ i 10)))
(defparameter *l10-m3* (loop for i below 64 collect (+ i 20)))

(row10 "list10/member-key-and-string-equal" 400
  (let ((m1 (member s *l10-pairs* :key #'car))
        (m2 (member (format nil "key-~2,'0D" s) *l10-strs* :test #'string-equal))
        (m3 (member (list 'leaf (mod s 32)) *l10-ralist* :key #'cdr :test #'equalp)))
    (logand #xffffff (+ (length m1) (length m2) (if m3 1 0)))))

(row10 "list10/rassoc-equal-key-assoc-if" 400
  (let* ((target (list 'v (mod s 32)))
         (r1 (rassoc target *l10-ralist* :test #'equal))
         (r2 (assoc-if (lambda (k) (= k s)) *l10-pairs*))
         (r3 (rassoc-if (lambda (v) (= v (* s 3))) *l10-pairs*))
         (r4 (member-if (lambda (p) (= (car p) s)) *l10-pairs*)))
    (logand #xffffff (+ (if r1 (car r1) 0) (if r2 (cdr r2) 0)
                        (if r3 (car r3) 0) (length r4)))))

(row10 "list10/subst-nsubst-equal-key" 200
  (let* ((t1 (subst 'hit (list 'leaf (mod s 32)) *l10-tree* :test #'equal))
         (t2 (copy-tree *l10-tree*))
         (t3 (nsubst 'hit2 'leaf t2 :test #'eq)))
    (logand #xffffff (+ (if (consp t1) 1 0) (if (consp t3) 2 0) s))))

(row10 "list10/sublis-equal-30-alist" 120
  (let ((res (sublis *l10-sublis-alist* *l10-tree* :test #'equal)))
    (logand #xffffff (+ s (if (consp res) 1 0)))))

(row10 "list10/nunion-nset-diff-asym-key" 150
  (let ((u (nunion (copy-list *l10-set-big*) (copy-list *l10-set-small*) :key #'car))
        (d (nset-difference (copy-list *l10-set-big*) *l10-set-small* :key #'car))
        (n (nintersection (copy-list *l10-set-big*) *l10-set-small* :key #'car)))
    (logand #xffffff (+ (length u) (length d) (length n)))))

(row10 "list10/mapcon-and-3list-maplist" 300
  (let ((mc (mapcon (lambda (xs) (when (evenp (car xs)) (list (car xs)))) *l10-m1*))
        (ml (maplist (lambda (a b c) (+ (car a) (car b) (car c))) *l10-m1* *l10-m2* *l10-m3*))
        (mcan (mapcan (lambda (a b c) (list (+ a b c))) *l10-m1* *l10-m2* *l10-m3*)))
    (logand #xffffff (+ (length mc) (car ml) (car mcan) (length mcan)))))

;;; ============================================================================
;;; 7. Sequences, Strings & Characters (seq10/)
;;; ============================================================================

(defparameter *sq10-u8*
  (let ((v (make-array 512 :element-type '(unsigned-byte 8))))
    (dotimes (i 512 v) (setf (aref v i) (logand i 63)))))
(defparameter *sq10-s32*
  (let ((v (make-array 512 :element-type '(signed-byte 32))))
    (dotimes (i 512 v) (setf (aref v i) (- (mod i 64) 32)))))
(defparameter *sq10-f64*
  (let ((v (make-array 512 :element-type 'double-float)))
    (dotimes (i 512 v) (setf (aref v i) (float (mod i 64) 1d0)))))
(defparameter *sq10-f64-out* (make-array 512 :element-type 'double-float :initial-element 0d0))
(defparameter *sq10-u32-out* (make-array 512 :element-type '(unsigned-byte 32) :initial-element 0))
(defparameter *sq10-sv* (coerce (loop for i below 512 collect (logand i 255)) 'vector))
(defparameter *sq10-wstr*
  (let ((s (make-string 512 :element-type 'character)))
    (dotimes (i 512 s) (setf (char s i) (code-char (+ 65 (mod i 26)))))))
(defparameter *sq10-bstr-out* (make-array 512 :element-type 'base-char :initial-element #\a))
(defparameter *sq10-bstr1* (make-array 128 :element-type 'base-char :initial-element #\A))
(defparameter *sq10-bstr2* (make-array 128 :element-type 'base-char :initial-element #\B))
(defparameter *sq10-bstr3* (make-array 128 :element-type 'base-char :initial-element #\C))
(defparameter *sq10-u8-pat* (make-array 4 :element-type '(unsigned-byte 8) :initial-contents '(28 29 30 31)))
(defparameter *sq10-s32-pat* (make-array 4 :element-type '(signed-byte 32) :initial-contents '(-4 -3 -2 -1)))
(defparameter *sq10-f64-pat* (make-array 4 :element-type 'double-float :initial-contents '(28d0 29d0 30d0 31d0)))
(defparameter *sq10-u8-b* (copy-seq *sq10-u8*))
(defparameter *sq10-f64-b* (copy-seq *sq10-f64*))
(defparameter *sq10-long-list* (loop for i below 2000 collect (logand i 63)))
(defparameter *sq10-wname* (coerce "Space" 'string))

(row10 "seq10/substitute-nsubstitute-typed" 250
  (let* ((u1 (substitute 99 s *sq10-u8*))
         (s1 (substitute 777 (- s 32) *sq10-s32*))
         (f1 (substitute 99d0 (float s 1d0) *sq10-f64*)))
    (nsubstitute 88 99 u1)
    (logand #xffffff (+ (aref u1 s) (aref s1 s) (truncate (aref f1 s))))))

(row10 "seq10/substitute-if-keywords-typed" 250
  (let* ((u1 (substitute-if 99 (lambda (x) (= x s)) *sq10-u8* :start 32 :end 480 :count 3 :from-end t))
         (s1 (nsubstitute-if 55 (lambda (x) (= x (- s 32))) (copy-seq *sq10-s32*) :start 16 :end 400 :count 4)))
    (logand #xffffff (+ (aref u1 479) (aref s1 16)))))

(row10 "seq10/replace-cross-type-and-disp" 300
  (replace *sq10-u32-out* *sq10-u8*)
  (replace *a10-u8-disp* *sq10-sv*)
  (replace *sq10-bstr-out* *sq10-wstr*)
  (logand #xffffff (+ (aref *sq10-u32-out* s) (aref *a10-u8-disp* s)
                      (char-code (char *sq10-bstr-out* s)))))

(row10 "seq10/concatenate-base-u8-list-3str" 300
  (let ((s1 (concatenate 'string *sq10-bstr1* *sq10-bstr2* *sq10-bstr3*))
        (s2 (concatenate 'simple-base-string *sq10-bstr1* *sq10-bstr2*))
        (u1 (concatenate '(vector (unsigned-byte 8)) *sq10-u8-pat* *sq10-u8*))
        (l1 (concatenate 'list *sq10-u8-pat* *sq10-u8-pat*)))
    (logand #xffffff (+ (length s1) (length s2) (length u1) (length l1)))))

(row10 "seq10/map-into-typed-and-map-nil" 300
  (let ((acc 0))
    (map-into *sq10-f64-out* #'+ *sq10-f64* *sq10-f64-b*)
    (map-into *sq10-u32-out* (lambda (a b c) (+ a b c)) *sq10-u8* *sq10-u8-b* *sq10-sv*)
    (map nil (lambda (x) (setq acc (logand #xffffff (+ acc x)))) *sq10-u8*)
    (logand #xffffff (+ acc (truncate (aref *sq10-f64-out* s)) (aref *sq10-u32-out* s)))))

(row10 "seq10/position-find-count-typed" 300
  (let ((p1 (position s *sq10-u8* :from-end t))
        (p2 (position (- s 32) *sq10-s32*))
        (f1 (find (float s 1d0) *sq10-f64* :from-end t))
        (c1 (count (- s 32) *sq10-s32*))
        (c2 (count (float s 1d0) *sq10-f64*)))
    (logand #xffffff (+ (or p1 0) (or p2 0) (if f1 (truncate f1) 0) c1 c2))))

(row10 "seq10/search-mismatch-typed-from-end" 250
  (let ((s1 (search *sq10-u8-pat* *sq10-u8* :from-end t))
        (s2 (search *sq10-s32-pat* *sq10-s32*))
        (s3 (search *sq10-f64-pat* *sq10-f64*))
        (m1 (mismatch *sq10-u8* *sq10-u8-b*))
        (m2 (mismatch *sq10-f64* *sq10-f64-b* :from-end t))
        (m3 (mismatch *sq10-wstr* *sq10-wstr* :from-end t)))
    (logand #xffffff (+ (or s1 0) (or s2 0) (or s3 0) (if m1 1 0) (if m2 2 0) (if m3 4 0)))))

(row10 "seq10/reduce-typed-and-list-window" 300
  (let ((r1 (reduce #'max *sq10-f64*))
        (r2 (reduce #'+ *sq10-u8*))
        (r3 (reduce #'+ *sq10-s32*))
        (r4 (reduce #'+ *sq10-f64* :from-end t))
        (r5 (reduce #'+ *sq10-long-list* :start 0 :end 50)))
    (logand #xffffff (+ (truncate r1) r2 (logand #xffff r3) (truncate r4) r5))))

(row10 "seq10/string-cmp-subrange-and-name-char" 400
  (let ((a *sq10-wstr*) (b *sq10-bstr-out*) (acc 0))
    (dotimes (i 32 acc)
      (let ((st (logand (+ i s) 31)))
        (when (string-equal a b :start1 st :end1 (+ st 64) :start2 st :end2 (+ st 64))
          (incf acc))
        (when (string< a "ZZZZ" :start1 st :end1 (+ st 16))
          (incf acc 2))
        (when (name-char *sq10-wname*)
          (incf acc 4))
        (when (char-name (code-char 10))
          (incf acc 8))))))

;;; ============================================================================
;;; 8. Hash Tables & Packages (hash10/)
;;; ============================================================================

(defparameter *h10-bigs* (coerce (loop for i below 64 collect (dense10 128 (+ 55 i))) 'vector))
(defparameter *h10-cpxs* (coerce (loop for i below 64 collect (complex (float i 1d0) 1.5d0)) 'vector))
(defparameter *h10-eql-ht*
  (let ((ht (make-hash-table :test 'eql :size 256)))
    (dotimes (i 64 ht)
      (setf (gethash (svref *h10-bigs* i) ht) (* i 3))
      (setf (gethash (svref *h10-cpxs* i) ht) (* i 5)))))

(defparameter *h10-paths*
  (coerce (loop for i below 64 collect (make-pathname :directory '(:absolute "tmp" "col10")
                                                      :name (format nil "file~D" i) :type "dat"))
          'vector))
(defparameter *h10-trees*
  (coerce (loop for i below 64 collect (cons (format nil "node-~D" i) (list i (format nil "v~D" i))))
          'vector))
(defparameter *h10-eq-ht*
  (let ((ht (make-hash-table :test 'equal :size 256)))
    (dotimes (i 64 ht)
      (setf (gethash (svref *h10-paths* i) ht) (+ i 100))
      (setf (gethash (svref *h10-trees* i) ht) (+ i 200)))))

(defparameter *h10-pkg*
  (let ((p (or (find-package "COL-R10-TEST-PKG")
               (make-package "COL-R10-TEST-PKG" :use nil))))
    (dotimes (i 64 p)
      (let ((sym (intern (format nil "R10-SYM-~D" i) p)))
        (when (evenp i) (export sym p))))))
(defparameter *h10-wide-sym-name* (coerce "R10-WIDE-NAME" 'string))

(row10 "hash10/eql-bignum-and-complex-keys" 300
  (let ((ht *h10-eql-ht*) (bs *h10-bigs*) (cs *h10-cpxs*) (acc 0))
    (dotimes (i 64 acc)
      (let ((k1 (svref bs i)) (k2 (svref cs i)))
        (setq acc (logand #xffffff (+ acc (gethash k1 ht 0) (gethash k2 ht 0))))
        (when (= i s)
          (remhash k1 ht)
          (setf (gethash k1 ht) (* i 3)))))))

(row10 "hash10/equal-pathname-and-tree-keys" 250
  (let ((ht *h10-eq-ht*) (ps *h10-paths*) (ts *h10-trees*) (acc 0))
    (dotimes (i 64 acc)
      (let ((p (svref ps i)) (tr (svref ts i)))
        (setq acc (logand #xffffff (+ acc (gethash p ht 0) (gethash tr ht 0))))
        (when (= i s)
          (remhash p ht)
          (setf (gethash p ht) (+ i 100)))))))

(row10 "hash10/find-all-symbols-pkg-iter-wide" 200
  (let ((acc 0))
    (setq acc (+ acc (length (find-all-symbols "R10-SYM-10"))))
    (with-package-iterator (next *h10-pkg* :internal :external)
      (loop (multiple-value-bind (more sym) (next)
              (unless more (return))
              (when sym (incf acc)))))
    (dotimes (i 32 acc)
      (let ((sym (make-symbol *h10-wide-sym-name*)))
        (setq acc (logand #xffffff (+ acc (length (symbol-name sym)))))))))

;;; ============================================================================
;;; 9. Reader, Printer, Format, Streams & Pathnames (io10/)
;;; ============================================================================

(defstruct io10-pt (x 0) (y 0))
(defparameter *io10-colon-data* (loop for i below 16 collect (list i (* i 10) (format nil "v~D" i))))
(defparameter *io10-sym-tree*
  '(define-something (alpha-beta gamma-delta epsilon)
    (zeta-eta theta-iota kappa-lambda)
    (mu-nu xi-omicron pi-rho sigma-tau)))
(defparameter *io10-read-str*
  "(#(1 2 3 4 5) #2A((1 2 3) (4 5 6)) #S(IO10-PT :X 10 :Y 20) `(a ,b ,@c) |Escaped Sym|)")
(defparameter *io10-path-a* (make-pathname :directory '(:absolute "usr" "local" "share" "lisp") :name "demo-file" :type "lisp"))
(defparameter *io10-path-wild* (make-pathname :directory '(:absolute "usr" "local" :wild-inferiors) :name :wild :type "lisp"))
(defparameter *io10-path-to* (make-pathname :directory '(:absolute "opt" "out" :wild-inferiors) :name :wild :type "fasl"))
(defparameter *io10-path-base* (make-pathname :directory '(:absolute "usr" "local")))

(defparameter *io10-char-file* (adv10-tmp "char-seek.txt"))
(defparameter *io10-u32-file* (adv10-tmp "u32-seek.bin"))
(with-open-file (f *io10-char-file* :direction :output :if-exists :supersede :if-does-not-exist :create)
  (dotimes (i 256) (write-string "0123456789abcdef" f)))
(with-open-file (f *io10-u32-file* :direction :output :element-type '(unsigned-byte 32)
                   :if-exists :supersede :if-does-not-exist :create)
  (dotimes (i 1024) (write-byte (+ #x100000 i) f)))

(defparameter *io10-sv-buf* (make-array 256 :initial-element nil))
(defparameter *io10-adj-buf* (make-array 256 :element-type 'character :adjustable t :fill-pointer 256 :initial-element #\Space))
(defparameter *io10-src-text*
  (with-output-to-string (out) (dotimes (i 16) (write-string "abcdefghijklmnop" out))))
(defvar *io10-syn-target* nil)

(row10 "io10/with-standard-io-syntax" 200
  (with-standard-io-syntax
    (let* ((str (write-to-string (list s (+ s 1) "abc")))
           (val (read-from-string str)))
      (logand #xffffff (+ (length str) (car val))))))

(row10 "io10/format-colon-iter-tab-goto-ind" 200
  (let ((s1 (format nil "~:{~A:~8T~D=~A;~}" *io10-colon-data*))
        (s2 (format nil "~D item~:P ~@[extra=~A~] ~*skip ~:*back=~D" (1+ s) (when (evenp s) s) s))
        (s3 (format nil "~?" "x=~D,y=~D" (list s (+ s 5)))))
    (logand #xffffff (+ (sdigest10 s1) (sdigest10 s2) (sdigest10 s3)))))

(row10 "io10/format-radix-r-and-roman" 250
  (let ((s1 (format nil "~36R ~2R ~16,8,'0R" (+ 100000 s) (+ 1000 s) (+ #x1234 s)))
        (s2 (format nil "~@R ~:R" (+ 42 s) (+ 101 s))))
    (logand #xffffff (+ (sdigest10 s1) (sdigest10 s2)))))

(row10 "io10/write-downcase-and-base16-syms" 250
  (let ((s1 (let ((*print-case* :downcase) (*print-pretty* nil))
              (write-to-string *io10-sym-tree*)))
        (s2 (let ((*print-case* :capitalize) (*print-pretty* nil))
              (write-to-string *io10-sym-tree*)))
        (s3 (let ((*print-base* 16) (*print-radix* t) (*print-pretty* nil))
              (write-to-string *io10-sym-tree*))))
    (logand #xffffff (+ (sdigest10 s1) (sdigest10 s2) (sdigest10 s3)))))

(row10 "io10/read-from-string-structured" 150
  (let ((form (read-from-string *io10-read-str*)))
    (logand #xffffff (+ (length form) (length (first form))
                        (aref (second form) 1 2)
                        (io10-pt-x (third form))
                        (length (symbol-name (fifth form)))))))

(row10 "io10/pathname-dir-file-wild-trans" 300
  (let ((d (directory-namestring *io10-path-a*))
        (f (file-namestring *io10-path-a*))
        (e (enough-namestring *io10-path-a* *io10-path-base*))
        (w1 (wild-pathname-p *io10-path-a*))
        (w2 (wild-pathname-p *io10-path-wild*))
        (m (pathname-match-p *io10-path-a* *io10-path-wild*))
        (tr (translate-pathname *io10-path-a* *io10-path-wild* *io10-path-to*)))
    (logand #xffffff (+ (length d) (length f) (length e)
                        (if w1 1 0) (if w2 2 0) (if m 4 0)
                        (length (namestring tr))))))

(row10 "io10/file-position-char-and-u32-seek" 80
  (let ((acc 0))
    (with-open-file (fc *io10-char-file* :direction :input)
      (dotimes (i 32)
        (let ((pos (* i 32)))
          (file-position fc pos)
          (setq acc (logand #xffffff (+ acc (file-position fc) (char-code (read-char fc))))))))
    (with-open-file (fb *io10-u32-file* :direction :input :element-type '(unsigned-byte 32))
      (dotimes (i 32 acc)
        (let ((pos (* i 8)))
          (file-position fb pos)
          (setq acc (logand #xffffff (+ acc (file-position fb) (logand #xffff (read-byte fb))))))))))

(row10 "io10/read-seq-sv-adj-and-compound" 200
  (let ((acc 0))
    (with-input-from-string (in *io10-src-text*)
      (setq acc (+ acc (read-sequence *io10-sv-buf* in))))
    (with-input-from-string (in *io10-src-text*)
      (setq acc (+ acc (read-sequence *io10-adj-buf* in))))
    (with-input-from-string (in *io10-src-text*)
      (let* ((*io10-syn-target* in)
             (syn (make-synonym-stream '*io10-syn-target*))
             (tw (make-two-way-stream syn (make-broadcast-stream))))
        (dotimes (i 64)
          (peek-char nil tw)
          (setq acc (logand #xffffff (+ acc (char-code (read-char tw))))))))
    (let* ((os1 (make-string-output-stream))
           (os2 (make-string-output-stream))
           (bc (make-broadcast-stream os1 os2)))
      (dotimes (i 8) (write-string "hello-world!" bc))
      (logand #xffffff (+ acc (length (get-output-stream-string os1))
                          (length (get-output-stream-string os2)))))))

;;; ============================================================================
;;; 10. Eval, Compile & Macroexpand (eval10/)
;;; ============================================================================

(defvar *e10-a* 1)
(defvar *e10-b* 2)
(defvar *e10-c* 3)
(defparameter *e10-vec* (vector 0 1 2 3 4 5 6 7))
(defparameter *e10-loop-form*
  '(loop for i from 0 below 100
         when (evenp i)
         sum (* i i) into total
         and collect i into evens
         finally (return (values total evens))))
(defparameter *e10-dbind-form*
  '(destructuring-bind (a (b &optional (c 10)) &key (d 20) (e 30)) xs
     (+ a b c d e)))
(defparameter *e10-setf-form*
  '(setf (aref v (+ i 1)) (incf (getf plist :count 0))))

(row10 "eval10/eval-flet-labels-opt-key" 150
  (eval `(flet ((add-opt (x &optional (y 10)) (+ x y)))
           (labels ((comb (n &key (k 2))
                      (if (<= n 0) 0 (+ (add-opt n k) (comb (1- n) :k k)))))
             (comb 6 :k ,(1+ (logand s 3)))))))

(row10 "eval10/eval-typecase-setf-specials" 150
  (eval `(let* ((*e10-a* ,s) (*e10-b* ,(+ s 1)) (*e10-c* ,(+ s 2)))
           (setf (svref *e10-vec* ,(logand s 7)) (+ *e10-a* *e10-b* *e10-c*))
           (typecase (svref *e10-vec* ,(logand s 7))
             (string 0)
             (cons 1)
             (fixnum (svref *e10-vec* ,(logand s 7)))
             (t 2)))))

(row10 "eval10/compile-small-lambdas" 30
  (let ((fn (compile nil `(lambda (x y) (+ (* x ,(+ 2 (logand s 7))) y)))))
    (funcall fn 10 5)))

(row10 "eval10/macroexpand-loop-setf-dbind" 200
  (let ((e1 (macroexpand-1 *e10-loop-form*))
        (e2 (macroexpand-1 *e10-dbind-form*))
        (e3 (macroexpand-1 *e10-setf-form*)))
    (setq *adv-sink* e1)
    (logand #xffffff (+ s (if (and (consp e1) (consp e2) (consp e3)) 7 0)))))

;;; ============================================================================
;;; 11. GC & Memory Patterns (gc10/)
;;; ============================================================================

(defstruct gc10-node
  (w 0d0 :type double-float)
  (a nil)
  (b nil)
  (c nil)
  (d 0))

(defparameter *gc10-retained*
  (coerce (loop for i below 16 collect
                (make-array (* 1024 1024) :element-type '(unsigned-byte 8)
                            :initial-element (logand i 255)))
          'vector))

(defun gc10-deep-churn (depth seed)
  (declare (type fixnum depth seed))
  (let ((v1 (cons depth seed))
        (v2 (cons (+ depth 1) (+ seed 1)))
        (v3 (cons (+ depth 2) (+ seed 2))))
    (if (> depth 0)
        (let ((r (gc10-deep-churn (1- depth) seed)))
          (logand #xffffff (+ r (car v1) (cdr v2) (car v3))))
        (let ((acc 0))
          (dotimes (i 20000 acc)
            (let ((tmp (list i (1+ i) (+ i 2) (+ i 3))))
              (setq acc (logand #xffffff (+ acc (car tmp) (cadddr tmp))))))))))

(row10 "gc10/large-retained-buffers-churn" 8
  (let ((acc 0))
    (dotimes (i 4 acc)
      (let ((tmp (make-array (* 1024 1024) :element-type '(unsigned-byte 8) :initial-element (logand (+ i s) 255))))
        (setq acc (logand #xffffff (+ acc (aref tmp 0) (aref tmp 1048575)
                                      (aref (svref *gc10-retained* (logand (+ i s) 15)) 0))))))))

(row10 "gc10/raw-struct-graph-sliding" 15
  (let ((win (make-array 4096 :initial-element nil))
        (acc 0))
    (dotimes (i 12000 acc)
      (let ((nd (make-gc10-node :w (float i 1d0)
                                :a (svref win (logand (1- i) 4095))
                                :b (list i) :c (cons i s) :d i)))
        (setf (svref win (logand i 4095)) nd)
        (setq acc (logand #xffffff (+ acc (gc10-node-d nd))))))))

(row10 "gc10/deep-stack-minor-gc-churn" 5
  (gc10-deep-churn 300 s))

;;; ============================================================================
;;; Run all benchmarks
;;; ============================================================================

(dolist (entry (nreverse *adv-benches*))
  (adv-run (car entry) (cdr entry)))
