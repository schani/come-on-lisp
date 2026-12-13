;;;; Adversarial micro-benchmarks, round 11: COL, SBCL and compiled CLISP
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

(defun adv11-tmp (file)
  (let ((impl (string-upcase (lisp-implementation-type))))
    (format nil "/tmp/adv11-~A-~A"
            (cond ((search "SBCL" impl) "sbcl") ((search "CLISP" impl) "clisp") (t "col"))
            file)))

(defmacro repeat11 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row11 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat11 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun lcg11 (x) (logand #xffff (+ (* 25173 x) 13849)))
(defun dense11 (bits seed)
  (loop with x = seed with n = 1 repeat (floor bits 16)
        do (setf x (lcg11 x) n (logior (ash n 16) x)) finally (return n)))
(defun fold11 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))
(defun fdigest11 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))
(defun sdigest11 (s)
  (let ((h (length s)))
    (dotimes (i (min 64 (length s)) (logand #xffffff h))
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. Compiler, Codegen & Control Flow (comp11/)
;;; ============================================================================

(defparameter *cp11-f64-a*
  (let ((v (make-array 512 :element-type 'double-float)))
    (dotimes (i 512 v) (setf (aref v i) (+ 0.25d0 (* 0.015d0 i))))))
(defparameter *cp11-f64-b*
  (let ((v (make-array 512 :element-type 'double-float)))
    (dotimes (i 512 v) (setf (aref v i) (+ 1.125d0 (* 0.007d0 i))))))
(defparameter *cp11-f32*
  (let ((v (make-array 256 :element-type 'single-float)))
    (dotimes (i 256 v) (setf (aref v i) (float (- (* 0.75f0 i) 40.0f0) 1f0)))))
(defparameter *cp11-u8*
  (let ((v (make-array 512 :element-type '(unsigned-byte 8))))
    (dotimes (i 512 v) (setf (aref v i) (logand (+ (* i 37) 11) 255)))))
(defparameter *cp11-u64-a*
  (let ((v (make-array 256 :element-type '(unsigned-byte 64))))
    (dotimes (i 256 v) (setf (aref v i) (+ #x9123456789abcdef (* i #x102030405))))))
(defparameter *cp11-u64-b*
  (let ((v (make-array 256 :element-type '(unsigned-byte 64))))
    (dotimes (i 256 v) (setf (aref v i) (+ #x52468ace13579bdf (* i #x706050403))))))
(defparameter *cp11-s64*
  (let ((v (make-array 256 :element-type '(signed-byte 64))))
    (dotimes (i 256 v)
      (setf (aref v i) (if (evenp i) (+ #x5123456789abcde0 (* i 101))
                           (- (+ #x5123456789abcde0 (* i 101))))))))
(defun bstr11 (s) (make-array (length s) :element-type 'base-char :initial-contents s))
(defparameter *cp11-mixed*
  (vector 42 #x9000000000000001 123 7/3 (bstr11 "hello") #*101010 *cp11-f64-a*
          -55 #x8000000000000007 200 11/5 (bstr11 "world") #*110011 *cp11-f64-b*
          0 255))
(defparameter *cp11-ctype-vals*
  (vector 17 2.5d0 (bstr11 "alpha") '(3 . 4) 99 -3.25d0 (bstr11 "beta") '(7 . 8)))
(defparameter *cp11-ops*
  #(:op-add :op-sub :op-mul :op-xor :op-and :op-ior :op-shl :op-shr
    :op-inc :op-dec :op-neg :op-abs :op-min :op-max :op-rot :op-mix))
(defparameter *cp11-list4* '(3 5 7 11))
(defparameter *cp11-list12* '(1 2 3 4 5 6 7 8 9 10 11 12))
(defparameter *cp11-pairs*
  (coerce (loop for i below 64 collect (cons (+ i 10) (+ i 20))) 'vector))
(defparameter *cp11-fn-syms* #(cp11-fn-a cp11-fn-b cp11-fn-c cp11-fn-d))

(defun cp11-fn-a (a b) (declare (type fixnum a b)) (logand #xffffff (+ a (* b 3))))
(defun cp11-fn-b (a b) (declare (type fixnum a b)) (logand #xffffff (logxor a (+ b 7))))
(defun cp11-fn-c (a b) (declare (type fixnum a b)) (logand #xffffff (- (* a 5) b)))
(defun cp11-fn-d (a b) (declare (type fixnum a b)) (logand #xffffff (+ a b 19)))

(defun cp11-vec-dot-and-u8 (a b u)
  (declare (type (vector double-float) a b)
           (type (vector (unsigned-byte 8)) u))
  (let ((sum 0d0) (usum 0))
    (declare (type double-float sum) (type fixnum usum))
    (dotimes (i 512 (logand #xffffff (+ (fdigest11 sum) usum)))
      (incf sum (* (aref a i) (aref b i)))
      (setf usum (logand #xffffff (+ usum (aref u i)))))))

(defun cp11-typecase-dispatch (v)
  (declare (type simple-vector v))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((x (svref v (logand i 15))))
        (setq acc
              (logand #xffffff
                      (+ acc
                         (typecase x
                           ((mod 256) (+ x 1))
                           ((signed-byte 32) (+ x 7))
                           ((unsigned-byte 64) (logand x #xffff))
                           (ratio (+ (numerator x) (denominator x)))
                           (simple-base-string (length x))
                           (simple-bit-vector (length x))
                           ((vector double-float) (length x))
                           (t 0)))))))))

(defun cp11-ctypecase-step (x op)
  (let ((v x) (k op))
    (ctypecase v
      (fixnum (setq v (+ v 13)))
      (double-float (setq v (truncate (* v 4d0))))
      (simple-base-string (setq v (length v)))
      (cons (setq v (+ (the fixnum (car v)) (the fixnum (cdr v))))))
    (ccase k
      (:a (+ (the fixnum v) 1))
      (:b (+ (the fixnum v) 2))
      (:c (+ (the fixnum v) 3))
      (:d (+ (the fixnum v) 4)))))

(defun cp11-sum8 (a b c d e f g h)
  (declare (type fixnum a b c d e f g h))
  (logand #xffffff (+ a b c d e f g h)))

(defun cp11-sum14 (a b c d e f g h i j k l m n)
  (declare (type fixnum a b c d e f g h i j k l m n))
  (logand #xffffff (+ a b c d e f g h i j k l m n)))

(defun cp11-prod10 (x)
  (declare (type fixnum x))
  (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7) (+ x 8) (+ x 9)))

(defun cp11-p2 (x) (declare (type fixnum x)) (values x (+ x 3)))
(defun cp11-p3 (x) (declare (type fixnum x)) (values (+ x 1) (+ x 5) (+ x 9)))

(defstruct cp11-box (val 0 :type fixnum) (a 1 :type fixnum) (b 2 :type fixnum) (c 3 :type fixnum))
(defun cp11-box-x (b) (cp11-box-val b))
(defun (setf cp11-box-x) (nv b) (setf (cp11-box-val b) nv))
(defparameter *cp11-box* (make-cp11-box))

(defun cp11-ecase-vm (ops s)
  (declare (type simple-vector ops) (type fixnum s))
  (let ((acc s))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((op (svref ops (logand (+ i s) 15))))
        (setq acc
              (logand #xffffff
                      (ecase op
                        (:op-add (+ acc i 3))
                        (:op-sub (- acc i 1))
                        (:op-mul (+ (* (logand acc #xfff) 3) i))
                        (:op-xor (logxor acc (+ i 17)))
                        (:op-and (+ (logand acc #xff0f) i))
                        (:op-ior (logior acc (logand i 63)))
                        (:op-shl (logand #xffffff (ash (logand acc #xffff) 1)))
                        (:op-shr (+ (ash acc -1) i))
                        (:op-inc (+ acc 7))
                        (:op-dec (- acc 5))
                        (:op-neg (logand #xffffff (- #xffffff acc)))
                        (:op-abs (+ (abs (- acc 500)) i))
                        (:op-min (min acc (+ i 9999)))
                        (:op-max (max acc (+ i 100)))
                        (:op-rot (logior (ash (logand acc #xff) 8) (ash acc -8)))
                        (:op-mix (+ (logxor acc (* i 11)) 29)))))))))

(defun cp11-flet-nonconst-and-mutual (n factor bias)
  (declare (type fixnum n factor bias))
  (flet ((step-fn (x &optional (m factor) (b bias))
           (declare (type fixnum x m b))
           (logand #xffffff (+ (* (logand x #xfff) m) b))))
    (let ((acc 0))
      (declare (type fixnum acc))
      (dotimes (i n acc)
        (labels ((ev (k a)
                   (declare (type fixnum k a))
                   (if (<= k 0) a (od (1- k) (logand #xffffff (+ a k 1)))))
                 (od (k a)
                   (declare (type fixnum k a))
                   (if (<= k 0) a (ev (1- k) (logand #xffffff (logxor a (+ k 3)))))))
          (setq acc (logand #xffffff (+ acc (step-fn i) (ev 12 (logand i 31))))))))))

(defun cp11-escaping-tagbody (n s)
  (declare (type fixnum n s))
  (let ((i 0) (acc s) (jump nil))
    (declare (type fixnum i acc))
    (tagbody
       (setq jump (lambda (k)
                    (declare (type fixnum k))
                    (if (zerop (logand k 1)) (go even-lbl) (go odd-lbl))))
       (go start)
     start
       (when (>= i n) (go done))
       (incf i)
       (funcall (the function jump) (+ i s))
     even-lbl
       (setq acc (logand #xffffff (+ acc i 3)))
       (go start)
     odd-lbl
       (setq acc (logand #xffffff (+ acc (* i 2) 1)))
       (go start)
     done)
    acc))

(defun cp11-nested-uwp (n s)
  (declare (type fixnum n s))
  (let ((c1 0) (c2 0) (acc 0))
    (declare (type fixnum c1 c2 acc))
    (dotimes (i n (logand #xffffff (+ acc c1 c2)))
      (let ((res
             (block out
               (unwind-protect
                    (unwind-protect
                         (let ((v (logand #xffffff (+ i s 5))))
                           (declare (type fixnum v))
                           (if (evenp i)
                               (return-from out v)
                               (+ v 1)))
                      (incf c1))
                 (incf c2)))))
        (declare (type fixnum res))
        (setq acc (logand #xffffff (+ acc res)))))))

(defun cp11-fp-pressure-10live (fd)
  (declare (type (simple-array double-float (*)) fd))
  (let ((a0 0d0) (a1 0d0) (a2 0d0) (a3 0d0) (a4 0d0)
        (a5 0d0) (a6 0d0) (a7 0d0) (a8 0d0) (a9 0d0))
    (declare (type double-float a0 a1 a2 a3 a4 a5 a6 a7 a8 a9))
    (dotimes (i 256 (fdigest11 (+ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))
      (let* ((x (aref fd i))
             (sv (sin x)))
        (declare (type double-float x sv))
        (incf a0 (+ sv 0.125d0))
        (incf a1 (* sv 0.5d0))
        (incf a2 (- sv 0.25d0))
        (incf a3 (+ (* sv 0.75d0) 0.0625d0))
        (incf a4 (- (* sv 0.25d0) 0.125d0))
        (incf a5 (+ a0 (* sv 0.01d0)))
        (incf a6 (+ a1 (* sv 0.02d0)))
        (incf a7 (+ a2 (* sv 0.03d0)))
        (incf a8 (+ a3 (* sv 0.04d0)))
        (incf a9 (+ a4 (* sv 0.05d0)))))))

(row11 "comp11/vector-type-decl-f64-u8" 350
  (cp11-vec-dot-and-u8 *cp11-f64-a* *cp11-f64-b* *cp11-u8*))

(row11 "comp11/typep-typecase-compound-types" 250
  (cp11-typecase-dispatch *cp11-mixed*))

(row11 "comp11/ctypecase-ccase-local-place" 300
  (let ((vals *cp11-ctype-vals*) (ops #(:a :b :c :d)) (acc 0))
    (declare (type simple-vector vals ops) (type fixnum acc))
    (dotimes (i 128 acc)
      (setq acc (logand #xffffff
                        (+ acc (cp11-ctypecase-step (svref vals (logand (+ i s) 7))
                                                    (svref ops (logand i 3)))))))))

(row11 "comp11/byte-spec-var-and-u64-highbits" 300
  (let ((ua *cp11-u64-a*) (ub *cp11-u64-b*)
        (bs1 (byte 8 12)) (bs2 (byte 12 4)) (acc 0))
    (declare (type (simple-array (unsigned-byte 64) (*)) ua ub) (type fixnum acc))
    (dotimes (i 256 acc)
      (let* ((w (+ 4 (logand (+ i s) 7)))
             (p (logand i 15))
             (x (logand #xfffffff (+ (* i 13579) s)))
             (u (aref ua i))
             (v (aref ub i))
             (f1 (ldb bs1 x))
             (f2 (dpb (logand i 255) bs2 x))
             (f3 (mask-field (byte w p) x))
             (f4 (deposit-field (+ i 3) (byte w p) x))
             (f5 (if (ldb-test (byte w p) x) 1 0))
             (m64 (mask-field (byte 16 48) u))
             (d64 (deposit-field v (byte 16 48) u))
             (t64 (if (ldb-test (byte 16 48) u) 1 0))
             (p64 (dpb (logand i #xffff) (byte 16 48) u)))
        (declare (type (integer 4 11) w) (type (integer 0 15) p)
                 (type fixnum x f1 f2 f3 f4 f5 t64)
                 (type (unsigned-byte 64) u v m64 d64 p64))
        (setq acc (logand #xffffff
                          (+ acc f1 (logand f2 #xffff) (logand f3 #xffff)
                             (logand f4 #xffff) f5 (byte-size bs1) (byte-position bs2)
                             (logand #xffff (ash m64 -48))
                             (logand #xffff (ash d64 -48))
                             (logand #xffff (ash p64 -48)) t64)))))))

(row11 "comp11/ash-unmasked-s64-u64-and-minmax" 300
  (let ((sv *cp11-s64*) (uv *cp11-u64-a*) (fv *cp11-f32*) (acc 0) (facc 0f0))
    (declare (type (simple-array (signed-byte 64) (*)) sv)
             (type (simple-array (unsigned-byte 64) (*)) uv)
             (type (simple-array single-float (*)) fv)
             (type fixnum acc) (type single-float facc))
    (dotimes (i 256 (logand #xffffff (+ acc (fdigest11 facc))))
      (let* ((sh (+ 1 (logand (+ i s) 31)))
             (a (ash (aref sv i) (- sh)))
             (b (ash (aref uv i) (- sh)))
             (c (max 0 (min (aref sv i) 1000000000000000)))
             (d (max 0 (min (aref fv i) 100))))
        (declare (type (integer 1 32) sh))
        (setq acc (logand #xffffff (+ acc (logand #xffff a) (logand #xffff b) (logand #xffff c))))
        (incf facc (float d 1f0))))))

(row11 "comp11/boole-dyn-and-3arg-logeqv" 300
  (let ((ua *cp11-u64-a*) (ub *cp11-u64-b*)
        (ops (vector boole-and boole-ior boole-xor boole-eqv boole-andc1 boole-andc2 boole-orc1 boole-nor))
        (acc 0))
    (declare (type (simple-array (unsigned-byte 64) (*)) ua ub)
             (type simple-vector ops) (type fixnum acc))
    (dotimes (i 256 acc)
      (let* ((op (svref ops (logand (+ i s) 7)))
             (b0 (boole op (+ i 123) (+ s 456)))
             (u1 (aref ua i))
             (u2 (aref ub i))
             (u3 (aref ua (logand (+ i 7) 255)))
             (e3 (logand #xffffffffffffffff (logeqv u1 u2 u3)))
             (o1 (logand #xffffffffffffffff (logorc1 u1 u2)))
             (n1 (logand #xffffffffffffffff (lognor u1 u2))))
        (declare (type (unsigned-byte 64) u1 u2 u3 e3 o1 n1))
        (setq acc (logand #xffffff
                          (+ acc (logand #xffff b0)
                             (logand #xffff e3) (logand #xffff o1) (logand #xffff n1))))))))

(row11 "comp11/flet-nonconst-opt-and-mutual-labels" 250
  (cp11-flet-nonconst-and-mutual 128 (+ 3 (logand s 7)) (+ 11 s)))

(row11 "comp11/escaping-tagbody-and-nested-uwp" 150
  (logand #xffffff (+ (cp11-escaping-tagbody 64 s) (cp11-nested-uwp 128 s))))

(row11 "comp11/apply-4prefix-and-nth-value-8" 250
  (let ((l4 *cp11-list4*) (l12 *cp11-list12*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 128 acc)
      (let* ((v1 (apply #'cp11-sum8 i s 1 2 l4))
             (v2 (apply #'cp11-sum14 i s l12))
             (v3 (nth-value 8 (cp11-prod10 (+ i s))))
             (v4 (multiple-value-call #'cp11-sum8
                   (cp11-p2 i) (cp11-p3 s) (cp11-p2 (+ i 1)) (values 7))))
        (setq acc (logand #xffffff (+ acc v1 v2 v3 v4)))))))

(row11 "comp11/ecase-common-prefix-and-setf-fn" 250
  (let ((b *cp11-box*) (fns *cp11-fn-syms*) (acc (cp11-ecase-vm *cp11-ops* s)))
    (declare (type simple-vector fns) (type fixnum acc))
    (dotimes (i 128 acc)
      (setf (cp11-box-x b) (+ i s))
      (setq acc (logand #xffffff
                        (+ acc (cp11-box-x b)
                           (funcall (svref fns (logand i 3)) i s)))))))

(row11 "comp11/the-compound-and-shiftf-struct" 300
  (let ((b *cp11-box*) (ps *cp11-pairs*) (acc 0))
    (declare (type simple-vector ps) (type fixnum acc))
    (dotimes (i 256 acc)
      (let* ((x (the (integer (0) (1000)) (+ 1 (logand (+ i s) 511))))
             (m (the (member 1 2 3 5 8) (svref #(1 2 3 5 8 1 2 3) (logand i 7))))
             (p (the (cons fixnum fixnum) (svref ps (logand i 63))))
             (old (shiftf (cp11-box-a b) (cp11-box-b b) (cp11-box-c b) (+ x m))))
        (setq acc (logand #xffffff (+ acc (* x m) (car p) (cdr p) old)))))))

(row11 "comp11/fp-reg-pressure-10live-sin" 250
  (cp11-fp-pressure-10live *cp11-f64-a*))

;;; ============================================================================
;;; 2. Arrays & Bit-Vectors (arr11/)
;;; ============================================================================

(defparameter *a11-f32* (make-array 256 :element-type 'single-float :initial-element 1.25f0))
(defparameter *a11-s32* (make-array 256 :element-type '(signed-byte 32) :initial-element 7))
(defparameter *a11-u32* (make-array 256 :element-type '(unsigned-byte 32) :initial-element 11))
(defparameter *a11-bit* (make-array 256 :element-type 'bit :initial-element 0))
(defparameter *a11-u8-back*
  (let ((v (make-array 512 :element-type '(unsigned-byte 8))))
    (dotimes (i 512 v) (setf (aref v i) (logand i 255)))))
(defparameter *a11-u8-disp*
  (make-array 256 :element-type '(unsigned-byte 8) :adjustable t
              :displaced-to *a11-u8-back* :displaced-index-offset 64))

(defparameter *a11-mat-i64*
  (let ((a (make-array '(16 16) :element-type 'fixnum)))
    (dotimes (i 16 a) (dotimes (j 16) (setf (aref a i j) (+ (* i 17) j))))))
(defparameter *a11-mat-u64*
  (let ((a (make-array '(16 16) :element-type '(unsigned-byte 64))))
    (dotimes (i 16 a) (dotimes (j 16) (setf (aref a i j) (+ #x8000000000000000 (* i 31) j))))))
(defparameter *a11-mat-c128*
  (let ((a (make-array '(16 16) :element-type '(complex double-float))))
    (dotimes (i 16 a) (dotimes (j 16) (setf (aref a i j) (complex (float i 1d0) (float j 1d0)))))))
(defparameter *a11-mat-f32-back* (make-array 512 :element-type 'single-float :initial-element 1.5f0))
(defparameter *a11-mat-f32-disp*
  (make-array '(16 16) :element-type 'single-float :displaced-to *a11-mat-f32-back* :displaced-index-offset 32))
(defparameter *a11-mat-s32-back* (make-array 512 :element-type '(signed-byte 32) :initial-element 5))
(defparameter *a11-mat-s32-disp*
  (make-array '(16 16) :element-type '(signed-byte 32) :displaced-to *a11-mat-s32-back* :displaced-index-offset 16))

(defparameter *a11-bit-2d-back* (make-array 512 :element-type 'bit :initial-element 1))
(defparameter *a11-bit-2d-disp*
  (make-array '(16 16) :element-type 'bit :displaced-to *a11-bit-2d-back* :displaced-index-offset 17))
(defparameter *a11-bit-3d* (make-array '(8 8 8) :element-type 'bit :initial-element 0))

(defun a11-untyped-2d-sum (a)
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 16 acc)
      (dotimes (j 16)
        (let ((v (aref a i j)))
          (setq acc (logand #xffffff (+ acc (if (complexp v) (truncate (realpart v)) (logand #xffff v))))))))))

(defun a11-typed-disp-2d (af as)
  (declare (type (array single-float (* *)) af)
           (type (array (signed-byte 32) (* *)) as))
  (let ((sf 0f0) (si 0))
    (declare (type single-float sf) (type fixnum si))
    (dotimes (i 16 (logand #xffffff (+ (fdigest11 sf) si)))
      (dotimes (j 16)
        (incf sf (aref af i j))
        (setq si (logand #xffffff (+ si (aref as i j))))))))

(defun a11-fill-sbit (bv b)
  (declare (type simple-bit-vector bv) (type bit b))
  (dotimes (i 256 (sbit bv 255))
    (setf (sbit bv i) b)))

(row11 "arr11/row-major-aref-setf-1d-typed" 250
  (let ((vf *a11-f32*) (vs *a11-s32*) (vu *a11-u32*) (vb *a11-bit*) (vd *a11-u8-disp*))
    (declare (type (simple-array single-float (*)) vf)
             (type (simple-array (signed-byte 32) (*)) vs)
             (type (simple-array (unsigned-byte 32) (*)) vu)
             (type simple-bit-vector vb))
    (dotimes (i 256)
      (setf (row-major-aref vf i) (+ (row-major-aref vf i) 0.25f0))
      (setf (row-major-aref vs i) (+ (row-major-aref vs i) 1))
      (setf (row-major-aref vu i) (logand #xffff (+ (row-major-aref vu i) s)))
      (setf (row-major-aref vb i) (logand (+ i s) 1))
      (setf (row-major-aref vd i) (logand (+ (row-major-aref vd i) 1) 255)))
    (logand #xffffff (+ (fdigest11 (row-major-aref vf 255))
                        (row-major-aref vs 255) (row-major-aref vu 255)
                        (row-major-aref vb 255) (row-major-aref vd 255)))))

(row11 "arr11/untyped-2d-i64-u64-c128" 200
  (logand #xffffff (+ (a11-untyped-2d-sum *a11-mat-i64*)
                      (a11-untyped-2d-sum *a11-mat-u64*)
                      (a11-untyped-2d-sum *a11-mat-c128*)
                      (a11-typed-disp-2d *a11-mat-f32-disp* *a11-mat-s32-disp*))))

(row11 "arr11/sbit-type-bit-and-3d-bit" 200
  (let ((b2 *a11-bit-2d-disp*) (b3 *a11-bit-3d*) (acc (a11-fill-sbit *a11-bit* (logand s 1))))
    (declare (type fixnum acc))
    (dotimes (i 16)
      (dotimes (j 16)
        (setf (bit b2 i j) (logand (+ i j s) 1))
        (incf acc (bit b2 i j))))
    (dotimes (i 8)
      (dotimes (j 8)
        (dotimes (k 8)
          (setf (bit b3 i j k) (logand (+ i j k s) 1))
          (incf acc (bit b3 i j k)))))
    (logand #xffffff acc)))

(row11 "arr11/array-meta-and-upgraded-et" 300
  (let ((arrs (vector *a11-f32* *a11-mat-i64* *a11-u8-disp* *a11-bit-3d*))
        (specs (vector '(unsigned-byte 8) '(integer 0 200) '(or bit (unsigned-byte 8))
                       '(member 0 1 2 3) '(single-float 0.0f0 1.0f0)))
        (acc 0))
    (declare (type simple-vector arrs specs) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((a (svref arrs (logand i 3)))
             (sp (svref specs (mod i 5)))
             (dims (array-dimensions a))
             (uaet (upgraded-array-element-type sp)))
        (multiple-value-bind (to off) (array-displacement a)
          (setq acc (logand #xffffff
                            (+ acc (length dims) (array-rank a)
                               (if (array-element-type a) 1 0)
                               (if (adjustable-array-p a) 2 0)
                               (if (array-has-fill-pointer-p a) 4 0)
                               (if to 8 0) off
                               (if uaet 1 0)))))))))

(row11 "arr11/make-array-dyn-disp-and-adj" 250
  (let ((buf *a11-u8-back*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((len (+ 32 (logand (+ i s) 63)))
             (off (logand i 63))
             (d (make-array len :element-type '(unsigned-byte 8)
                                :displaced-to buf :displaced-index-offset off))
             (a (make-array len :element-type '(signed-byte 32)
                                :adjustable t :fill-pointer 0 :initial-element 0)))
        (vector-push-extend (+ i s) a)
        (setq acc (logand #xffffff (+ acc (aref d 0) (aref a 0) (length d))))))))

;;; ============================================================================
;;; 3. Characters, Unicode, Strings & Parsing (str11/)
;;; ============================================================================

(defparameter *st11-ascii*
  "The quick brown fox jumps over 12345 lazy dogs! ABCDEF xyz 9876543210; hello_world-42.")
(defparameter *st11-unicode*
  (let ((s (make-string 128 :element-type 'character)))
    (dotimes (i 128 s)
      (setf (char s i)
            (code-char (case (logand i 3)
                         (0 (+ #x1E00 (mod i 64)))
                         (1 (+ #x1F00 (mod i 16)))
                         (2 (+ #xFF21 (mod i 26)))
                         (t (+ #xFF41 (mod i 26)))))))))
(defparameter *st11-long-a*
  (concatenate 'string (make-string 180 :initial-element #\a) "Hello_World_Alpha_1234567890"))
(defparameter *st11-long-b*
  (concatenate 'string (make-string 180 :initial-element #\a) "hello_world_beta__1234567890"))
(defparameter *st11-syms*
  #(alpha-one alpha-two beta-one beta-two gamma-one gamma-two delta-one delta-two))
(defparameter *st11-trim-base* "   	  hello-round11-trimmed-payload  	   ")
(defparameter *st11-trim-adj*
  (make-array (length *st11-trim-base*) :element-type 'character :adjustable t
              :initial-contents *st11-trim-base*))
(defparameter *st11-hex16*
  #("0123456789abcdef" "fedcba9876543210" "8000000000000001" "7fffffffffffffff"
    "deadbeefcafebabe" "123456789abcdef0" "abcdef0123456789" "9988776655443322"))
(defparameter *st11-wide-num*
  (let ((s (make-string 24 :element-type 'character :initial-element #\Space)))
    (setf (char s 0) (code-char #x03B1)) ; force wide string
    (replace s "  987654321xyz" :start1 2)
    s))
(defparameter *st11-disp-num*
  (let ((back (copy-seq "prefix:123456789:suffix")))
    (make-array 9 :element-type 'character :displaced-to back :displaced-index-offset 7)))
(defparameter *st11-wide-name*
  (let ((s (make-string 10 :element-type 'character)))
    (replace s "Backspace")
    (setf (char s 9) (code-char #x03B1))
    (subseq s 0 9)))

(row11 "str11/char-predicates-ascii-and-unicode" 200
  (let ((sa *st11-ascii*) (su *st11-unicode*) (acc 0))
    (declare (type string sa su) (type fixnum acc))
    (dotimes (i (length sa))
      (let ((c (char sa i)))
        (when (graphic-char-p c) (incf acc 1))
        (when (standard-char-p c) (incf acc 2))
        (when (alpha-char-p c) (incf acc 4))
        (when (alphanumericp c) (incf acc 8))))
    (dotimes (i (length su))
      (let ((c (char su i)))
        (when (alpha-char-p c) (incf acc 1))
        (when (both-case-p c) (incf acc 2))
        (when (upper-case-p c) (incf acc 4))
        (when (lower-case-p c) (incf acc 8))
        (incf acc (logand #xff (+ (char-code (char-upcase c))
                                  (char-code (char-downcase c)))))))
    (logand #xffffff acc)))

(row11 "str11/char-cmp-3arg-and-dyn-digit-char" 200
  (let ((sa *st11-ascii*) (rads #(8 10 16 36)) (acc 0))
    (declare (type string sa) (type simple-vector rads) (type fixnum acc))
    (dotimes (i (length sa) (logand #xffffff acc))
      (let* ((c (char sa i))
             (r (svref rads (logand (+ i s) 3))))
        (when (char<= #\0 c #\9) (incf acc 1))
        (when (char<= #\a c #\z) (incf acc 2))
        (when (char/= c #\" #\\ #\Newline) (incf acc 4))
        (when (char-equal c #\a #\A) (incf acc 8))
        (let ((d (digit-char-p c r)))
          (when d
            (incf acc (+ d (char-code (digit-char d r))))))))))

(row11 "str11/char-name-ctrl-and-name-char-uplus" 200
  (let ((ctrls #(1 2 3 4 5 6 7 14 15 16 17 18 19 20 21 22))
        (names #("Space" "Tab" "Newline" "Return" "Page" "Backspace" "NoSuchChar" "Linefeed"))
        (wn *st11-wide-name*) (acc 0))
    (declare (type simple-vector ctrls names) (type fixnum acc))
    (dotimes (i 16)
      (let ((nm (char-name (code-char (svref ctrls i)))))
        (when (and (stringp nm) (> (length nm) 0)) (incf acc 1))))
    (dotimes (i 8)
      (let ((c (name-char (svref names i))))
        (when c (incf acc (char-code c)))))
    (let ((c2 (name-char wn)))
      (when c2 (incf acc (char-code c2))))
    (logand #xffffff acc)))

(row11 "str11/string-case-subrange-and-sym" 200
  (let ((sa *st11-long-a*) (su *st11-unicode*) (syms *st11-syms*) (acc 0))
    (declare (type simple-vector syms) (type fixnum acc))
    (dotimes (i 8 acc)
      (let ((s1 (string-upcase sa :start 8 :end 200))
            (s2 (string-downcase sa :start 8 :end 200))
            (s3 (string-capitalize sa :start 8 :end 200))
            (s4 (string-downcase (svref syms (logand (+ i s) 7))))
            (s5 (string-capitalize su :start 0 :end 64)))
        (setq acc (logand #xffffff (+ acc (sdigest11 s1) (sdigest11 s2)
                                      (sdigest11 s3) (sdigest11 s4) (sdigest11 s5))))))))

(row11 "str11/string-cmp-subrange-and-syms" 300
  (let ((sa *st11-long-a*) (sb *st11-long-b*) (syms *st11-syms*) (acc 0))
    (declare (type simple-vector syms) (type fixnum acc))
    (dotimes (i 64 acc)
      (let ((p1 (svref syms (logand i 7)))
            (p2 (svref syms (logand (+ i s) 7))))
        (when (string< sa sb :start1 4 :end1 200 :start2 4 :end2 200) (incf acc 1))
        (when (string<= sa sb :start1 4 :end1 200 :start2 4 :end2 200) (incf acc 2))
        (when (string-lessp sa sb :start1 4 :end1 200 :start2 4 :end2 200) (incf acc 4))
        (when (string-equal sa sb :start1 4 :end1 190 :start2 4 :end2 190) (incf acc 8))
        (when (string= p1 p2) (incf acc 16))
        (when (string< p1 p2) (incf acc 32))
        (when (string-equal p1 p2) (incf acc 64))))))

(row11 "str11/string-trim-vec-bag-and-6char" 250
  (let ((vb #(#\Space #\Tab #\Newline))
        (b6 '(#\Space #\Tab #\Newline #\Return #\Page #\Backspace))
        (s1 *st11-trim-base*) (s2 *st11-trim-adj*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 16 acc)
      (let ((t1 (string-trim vb s1))
            (t2 (string-left-trim b6 s1))
            (t3 (string-right-trim b6 s2)))
        (setq acc (logand #xffffff (+ acc (length t1) (length t2) (length t3))))))))

(row11 "str11/parse-integer-hex16-and-wide-disp" 200
  (let ((hx *st11-hex16*) (wn *st11-wide-num*) (dn *st11-disp-num*) (acc 0))
    (declare (type simple-vector hx) (type fixnum acc))
    (dotimes (i 32 acc)
      (let ((h (parse-integer (svref hx (logand (+ i s) 7)) :radix 16))
            (w (parse-integer wn :start 2 :junk-allowed t))
            (d (parse-integer dn :radix 10)))
        (setq acc (logand #xffffff (+ acc (fold11 h) (logand #xffff w) (logand #xffff d))))))))

;;; ============================================================================
;;; 4. Garbage Collector (gc11/)
;;; ============================================================================

(defparameter *gc11-dyn1* 0)
(defparameter *gc11-dyn2* 0)
(defparameter *gc11-dyn3* 0)

(defun gc11-deep-dyn-churn (depth acc)
  (declare (type fixnum depth acc))
  (if (<= depth 0)
      (let ((s acc))
        (declare (type fixnum s))
        (dotimes (i 4000 s)
          (let ((c (cons i (cons (+ i 1) nil))))
            (setq s (logand #xffffff (+ s (the fixnum (car c))))))))
      (let ((*gc11-dyn1* depth)
            (*gc11-dyn2* (+ depth 1))
            (*gc11-dyn3* (+ depth 2)))
        (unwind-protect
             (gc11-deep-dyn-churn (1- depth) (logand #xffffff (+ acc *gc11-dyn1*)))
          (setq *gc11-dyn1* 0)))))

(row11 "gc11/major-gc-live-graph-churn" 4
  (let ((ring (make-array 512 :initial-element nil))
        (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 32000)
      (let ((v (make-array 32 :initial-element i)))
        (setf (svref ring (logand i 511)) (cons v (svref ring (logand (+ i 7) 511))))
        (when (zerop (logand i 63))
          (setf (svref ring (logand (+ i 1) 511)) nil))
        (incf acc (svref v 0))))
    (logand #xffffff acc)))

(row11 "gc11/deep-dynbind-uwp-minor-gc" 12
  (gc11-deep-dyn-churn 120 s))

;;; ============================================================================
;;; 5. Numerics & Bignums (num11/)
;;; ============================================================================

(defparameter *n11-u64-a*
  (let ((v (make-array 128 :element-type '(unsigned-byte 64))))
    (dotimes (i 128 v) (setf (aref v i) (+ #x4000000000000003 (* i #x123456789))))))
(defparameter *n11-u64-b*
  (let ((v (make-array 128 :element-type '(unsigned-byte 64))))
    (dotimes (i 128 v) (setf (aref v i) (+ #x5000000000000007 (* i #x987654321))))))
(defparameter *n11-big100*
  (coerce (loop for i below 64 collect (dense11 96 (+ 17 i))) 'vector))
(defparameter *n11-f64-big*
  (let ((v (make-array 64 :element-type 'double-float)))
    (dotimes (i 64 v) (setf (aref v i) (float (svref *n11-big100* i) 1d0)))))
(defparameter *n11-f32-big*
  (let ((v (make-array 64 :element-type 'single-float)))
    (dotimes (i 64 v) (setf (aref v i) (float (svref *n11-big100* i) 1f0)))))
(defparameter *n11-f64*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v) (setf (aref v i) (* (if (evenp i) 1d0 -1d0) (+ 1.15d0 (* 0.031d0 i)))))))
(defparameter *n11-f32*
  (let ((v (make-array 256 :element-type 'single-float)))
    (dotimes (i 256 v) (setf (aref v i) (float (* (if (evenp i) 1f0 -1f0) (+ 1.125f0 (* 0.025f0 (mod i 64)))) 1f0)))))
(defparameter *n11-neg1024*
  (coerce (loop for i below 32 collect (- (dense11 1024 (+ 41 i)))) 'vector))
(defparameter *n11-pos1024*
  (coerce (loop for i below 32 collect (dense11 1024 (+ 83 i))) 'vector))
(defparameter *n11-c64-sv*
  (coerce (loop for i below 64 collect
                (complex (float (+ 0.35f0 (* 0.008f0 i)) 1f0)
                         (float (+ 0.2f0 (* 0.006f0 i)) 1f0)))
          'vector))
(defparameter *n11-c128-sv*
  (coerce (loop for i below 64 collect
                (complex (+ 0.75d0 (* 0.012d0 i)) (+ 0.45d0 (* 0.009d0 i))))
          'vector))
(defparameter *n11-reals-sv*
  (coerce (loop for i below 64 collect
                (case (logand i 3)
                  (0 (+ 1.5d0 (* 0.05d0 i)))
                  (1 (+ 3 i))
                  (2 (float (- (* 0.25f0 i) 4.0f0) 1f0))
                  (t (/ (+ 7 i) (+ 3 (mod i 11))))))
          'vector))
(defparameter *n11-crat*
  (coerce (loop for i below 64 collect
                (if (evenp i)
                    (complex (+ 3 i) (+ 2 (mod i 13)))
                    (complex (/ (+ 5 i) (+ 2 (mod i 7))) (/ (+ 3 i) (+ 3 (mod i 5))))))
          'vector))
(defparameter *n11-ratios*
  (coerce (loop for i below 64 collect
                (/ (* (if (evenp i) 1 -1) (+ 17 (* i 11))) (+ 5 (mod i 13))))
          'vector))
(defparameter *n11-pos-ratios*
  (coerce (loop for i below 64 collect (/ (+ 19 (* i 7)) (+ 5 (mod i 11)))) 'vector))

(row11 "num11/u64-gcd-lcm-isqrt" 150
  (let ((ua *n11-u64-a*) (ub *n11-u64-b*) (acc 0))
    (declare (type (simple-array (unsigned-byte 64) (*)) ua ub) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((a (aref ua i))
             (b (aref ub (logand (+ i s) 127)))
             (g (gcd a b))
             (l (lcm (ash a -33) (ash b -33)))
             (r (isqrt a)))
        (setq acc (logand #xffffff (+ acc (logand #xffff g) (fold11 l) (logand #xffff r))))))))

(row11 "num11/float-bignum-f32-and-close-cmp" 200
  (let ((bs *n11-big100*) (fd *n11-f64-big*) (fs *n11-f32-big*) (acc 0))
    (declare (type simple-vector bs)
             (type (simple-array double-float (*)) fd)
             (type (simple-array single-float (*)) fs)
             (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((b (svref bs i))
             (f (float b 1f0))
             (d (aref fd i))
             (sf (aref fs i)))
        (incf acc (fdigest11 f))
        (when (< d b) (incf acc 1))
        (when (> d b) (incf acc 2))
        (when (= d b) (incf acc 4))
        (when (<= sf b) (incf acc 8))
        (setq acc (logand #xffffff acc))))))

(row11 "num11/integer-decode-and-dyn-scale-float" 250
  (let ((fd *n11-f64*) (fs *n11-f32*) (acc 0) (sd 0d0))
    (declare (type (simple-array double-float (*)) fd)
             (type (simple-array single-float (*)) fs)
             (type fixnum acc) (type double-float sd))
    (dotimes (i 128 (logand #xffffff (+ acc (fdigest11 sd))))
      (let ((d (aref fd i)) (f (aref fs i)) (k (- (logand (+ i s) 7) 3)))
        (declare (type double-float d) (type single-float f) (type (integer -3 4) k))
        (multiple-value-bind (md ed sgnd) (integer-decode-float d)
          (multiple-value-bind (mf ef sgnf) (integer-decode-float f)
            (incf sd (scale-float d k))
            (setq acc (logand #xffffff
                              (+ acc (logand #xffff md) ed sgnd
                                 (logand #xffff mf) ef sgnf
                                 (float-radix d) (float-digits f))))))))))

(row11 "num11/bignum-neg-ash-and-byte-ops" 120
  (let ((ns *n11-neg1024*) (ps *n11-pos1024*) (acc 0))
    (declare (type simple-vector ns ps) (type fixnum acc))
    (dotimes (i 32 acc)
      (let* ((neg (svref ns i))
             (pos (svref ps i))
             (off (+ 32 (* (logand (+ i s) 15) 37)))
             (a1 (ash neg -37))
             (a2 (ash neg -131))
             (a3 (ash pos 73))
             (b1 (if (logbitp off neg) 1 0))
             (b2 (if (ldb-test (byte 32 off) neg) 2 0))
             (b3 (ldb (byte 32 0) neg))
             (d1 (dpb (+ i s) (byte 32 off) neg))
             (d2 (deposit-field (+ i 7) (byte 32 off) neg)))
        (setq acc (logand #xffffff (+ acc (fold11 a1) (fold11 a2) (fold11 a3)
                                      b1 b2 (logand #xffff b3) (fold11 d1) (fold11 d2))))))))

(row11 "num11/bignum-boole-and-lognot" 120
  (let ((ns *n11-neg1024*) (ps *n11-pos1024*)
        (ops (vector boole-andc1 boole-orc1 boole-nand boole-nor))
        (acc 0))
    (declare (type simple-vector ns ps ops) (type fixnum acc))
    (dotimes (i 32 acc)
      (let* ((a (svref ps i))
             (b (svref ns (logand (+ i s) 31)))
             (r1 (logandc1 a b))
             (r2 (logorc1 a b))
             (r3 (lognand a b))
             (r4 (lognor a b))
             (r5 (boole (svref ops (logand i 3)) a b))
             (r6 (lognot b)))
        (setq acc (logand #xffffff (+ acc (fold11 r1) (fold11 r2) (fold11 r3)
                                      (fold11 r4) (fold11 r5) (fold11 r6))))))))

(row11 "num11/c64-sub-and-mixed-c128-real" 250
  (let ((c64 *n11-c64-sv*) (c128 *n11-c128-sv*) (rs *n11-reals-sv*) (acc 0))
    (declare (type simple-vector c64 c128 rs) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((a (svref c64 i))
             (b (svref c64 (logand (+ i s 1) 63)))
             (z (svref c128 i))
             (r (if (evenp i) (svref rs (logand i 60)) (+ 2 (logand i 7))))
             (d (- a b))
             (m1 (+ z r))
             (m2 (- r z))
             (m3 (* z r))
             (m4 (/ z r)))
        (setq acc (logand #xffffff
                          (+ acc (fdigest11 (realpart d)) (fdigest11 (imagpart d))
                             (fdigest11 (realpart m1)) (fdigest11 (imagpart m2))
                             (fdigest11 (realpart m3)) (fdigest11 (imagpart m4)))))))))

(row11 "num11/c64-expt-fixnum-and-c64" 180
  (let ((c64 *n11-c64-sv*) (acc 0))
    (declare (type simple-vector c64) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((z (svref c64 i))
             (w (svref c64 (logand (+ i s 3) 63)))
             (n (- (mod (+ i s) 11) 4))
             (p1 (expt z n))
             (p2 (expt z w)))
        (setq acc (logand #xffffff (+ acc (round (* 64.0 (realpart p1)))
                                      (round (* 64.0 (imagpart p1)))
                                      (round (* 64.0 (realpart p2)))
                                      (round (* 64.0 (imagpart p2))))))))))

(row11 "num11/c64-sqrt-log-atan-atanh-phase" 150
  (let ((c64 *n11-c64-sv*) (acc 0))
    (declare (type simple-vector c64) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((z (svref c64 i))
             (r1 (sqrt z))
             (r2 (log z))
             (r3 (atan z))
             (r4 (atanh z))
             (r5 (phase z)))
        (setq acc (logand #xffffff (+ acc (fdigest11 (realpart r1)) (fdigest11 (imagpart r2))
                                      (fdigest11 (realpart r3)) (fdigest11 (imagpart r4))
                                      (fdigest11 r5))))))))

(row11 "num11/complex-rational-add-sub-div" 150
  (let ((cv *n11-crat*) (acc 0))
    (declare (type simple-vector cv) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((a (svref cv i))
             (b (svref cv (logand (+ i s 1) 63)))
             (r1 (+ a b))
             (r2 (- a b))
             (r3 (/ a b)))
        (setq acc (logand #xffffff
                          (+ acc (fold11 (numerator (realpart r1)))
                             (fold11 (numerator (imagpart r2)))
                             (fold11 (numerator (realpart r3)))
                             (fold11 (denominator (imagpart r3))))))))))

(row11 "num11/real-atan2-acosh-atanh-cis-f32" 200
  (let ((fd *n11-f64*) (fs *n11-f32*) (acc 0))
    (declare (type (simple-array double-float (*)) fd)
             (type (simple-array single-float (*)) fs)
             (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((y (aref fd i))
             (x (+ 1.5d0 (abs (aref fd (logand (+ i s) 255)))))
             (u (* 0.005d0 (- i 32)))
             (sf (aref fs i))
             (r1 (atan y x))
             (r2 (acosh x))
             (r3 (atanh u))
             (r4 (cis sf))
             (r5 (cis (+ i 1))))
        (setq acc (logand #xffffff (+ acc (fdigest11 r1) (fdigest11 r2) (fdigest11 r3)
                                      (fdigest11 (realpart r4)) (fdigest11 (imagpart r5)))))))))

(row11 "num11/expt-neg-int-ratio-and-f64-ratio" 200
  (let ((rs *n11-pos-ratios*) (fd *n11-f64*) (acc 0))
    (declare (type simple-vector rs) (type (simple-array double-float (*)) fd) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((p1 (expt (+ 2 (logand i 7)) (- (1+ (logand (+ i s) 5)))))
             (p2 (expt (svref rs i) (- (mod i 7) 3)))
             (p3 (expt (+ 1.0d0 (abs (aref fd i))) 3/2))
             (p4 (expt (+ 1.0d0 (abs (aref fd i))) 1/3)))
        (setq acc (logand #xffffff (+ acc (fold11 (denominator p1))
                                      (fold11 (numerator p2)) (fold11 (denominator p2))
                                      (fdigest11 p3) (fdigest11 p4))))))))

(row11 "num11/ratio-cmp-fixnum-trunc-rem" 200
  (let ((rs *n11-ratios*) (acc 0))
    (declare (type simple-vector rs) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((r1 (svref rs i))
             (r2 (svref rs (logand (+ i s 1) 63)))
             (k (+ 1 (logand i 15))))
        (when (< r1 k) (incf acc 1))
        (when (<= (- k) r1) (incf acc 2))
        (when (> r1 2) (incf acc 4))
        (multiple-value-bind (q1 rem1) (truncate r1)
          (multiple-value-bind (q2 rem2) (truncate r1 r2)
            (let ((rm (rem r1 r2)))
              (setq acc (logand #xffffff (+ acc q1 (numerator rem1) q2
                                            (numerator rem2) (denominator rm)))))))))))

(row11 "num11/ratio-mixed-float-arith" 250
  (let ((rs *n11-ratios*) (fd *n11-f64*) (fs *n11-f32*) (sd 0d0) (sf 0f0))
    (declare (type simple-vector rs)
             (type (simple-array double-float (*)) fd)
             (type (simple-array single-float (*)) fs)
             (type double-float sd) (type single-float sf))
    (dotimes (i 64 (logand #xffffff (+ (fdigest11 sd) (fdigest11 sf))))
      (let ((r (svref rs i)) (d (aref fd i)) (f (aref fs i)))
        (incf sd (+ (+ d r) (- r d)))
        (incf sf (+ (* f r) (/ r f)))))))

(row11 "num11/real-signum-conj-phase-imagpart" 250
  (let ((vs *n11-reals-sv*) (acc 0))
    (declare (type simple-vector vs) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((x (svref vs (logand (+ i s) 63)))
             (sg (signum x))
             (cj (conjugate x))
             (ph (phase x))
             (im (imagpart x)))
        (setq acc (logand #xffffff (+ acc (fdigest11 sg) (fdigest11 cj)
                                      (fdigest11 ph) (fdigest11 im))))))))

(row11 "num11/log-2arg-ratio-and-dyn-base" 200
  (let ((rs *n11-pos-ratios*) (fs *n11-f32*) (bases #(2 10 2.0f0 10.0f0)) (acc 0))
    (declare (type simple-vector rs bases) (type (simple-array single-float (*)) fs) (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((r (svref rs i))
             (x (+ 1.5f0 (abs (aref fs i))))
             (b (svref bases (logand (+ i s) 3)))
             (l1 (log r 10))
             (l2 (log r 2))
             (l3 (log x b))
             (l4 (log (+ 10 i) (if (evenp i) 2 10))))
        (setq acc (logand #xffffff (+ acc (fdigest11 l1) (fdigest11 l2)
                                      (fdigest11 l3) (fdigest11 l4))))))))

;;; ============================================================================
;;; 6. Sequences (seq11/)
;;; ============================================================================

(defparameter *sq11-bv2k*
  (let ((b (make-array 2048 :element-type 'bit)))
    (dotimes (i 2048 b) (setf (sbit b i) (logand (+ i (ash i -3)) 1)))))
(defparameter *sq11-u2*
  (let ((v (make-array 1024 :element-type '(unsigned-byte 2))))
    (dotimes (i 1024 v) (setf (aref v i) (logand (+ i 1) 3)))))
(defparameter *sq11-u8-root*
  (make-array 1024 :element-type '(unsigned-byte 8) :adjustable t :initial-element 3))
(defparameter *sq11-u8-d1*
  (make-array 768 :element-type '(unsigned-byte 8) :displaced-to *sq11-u8-root* :displaced-index-offset 64))
(defparameter *sq11-u8-d2*
  (make-array 512 :element-type '(unsigned-byte 8) :displaced-to *sq11-u8-d1* :displaced-index-offset 64))
(defparameter *sq11-f64-root*
  (let ((v (make-array 512 :element-type 'double-float :adjustable t)))
    (dotimes (i 512 v) (setf (aref v i) (+ 0.5d0 (* 0.25d0 i))))))
(defparameter *sq11-f64-d1*
  (make-array 384 :element-type 'double-float :displaced-to *sq11-f64-root* :displaced-index-offset 32))
(defparameter *sq11-f64-d2*
  (make-array 256 :element-type 'double-float :displaced-to *sq11-f64-d1* :displaced-index-offset 32))

(defparameter *sq11-f64-a*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v) (setf (aref v i) (+ 1.0d0 (* 0.1d0 i))))))
(defparameter *sq11-f64-b*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v) (setf (aref v i) (+ 2.0d0 (* 0.05d0 i))))))
(defparameter *sq11-sv-a* (coerce (loop for i below 512 collect (+ 1000 i)) 'vector))
(defparameter *sq11-sv-b*
  (let ((v (copy-seq *sq11-sv-a*))) (setf (svref v 500) -1) v))
(defparameter *sq11-u64-a*
  (let ((v (make-array 512 :element-type '(unsigned-byte 64))))
    (dotimes (i 512 v) (setf (aref v i) (+ #x9000000000000000 i)))))
(defparameter *sq11-u64-b*
  (let ((v (copy-seq *sq11-u64-a*))) (setf (aref v 500) #x9000000000009999) v))
(defparameter *sq11-s64-a*
  (let ((v (make-array 256 :element-type '(signed-byte 64))))
    (dotimes (i 256 v) (setf (aref v i) (- #x5000000000000000 (* i 3))))))
(defparameter *sq11-c128-a*
  (let ((v (make-array 256 :element-type '(complex double-float))))
    (dotimes (i 256 v) (setf (aref v i) (complex (float i 1d0) (float (+ i 1) 1d0))))))
(defparameter *sq11-bv-a* (make-array 1024 :element-type 'bit :initial-element 1))
(defparameter *sq11-bv-b*
  (let ((b (copy-seq *sq11-bv-a*))) (setf (sbit b 12) 0) b))
(defparameter *sq11-bv-disp*
  (make-array 512 :element-type 'bit :displaced-to *sq11-bv2k* :displaced-index-offset 19))
(defparameter *sq11-f32-a*
  (let ((v (make-array 256 :element-type 'single-float)))
    (dotimes (i 256 v) (setf (aref v i) (float (mod i 16) 1f0)))))
(defparameter *sq11-pat-sv* (vector 1480 1481 1482 1483))
(defparameter *sq11-pat-u64*
  (make-array 4 :element-type '(unsigned-byte 64)
              :initial-contents '(#x90000000000001e0 #x90000000000001e1 #x90000000000001e2 #x90000000000001e3)))
(defparameter *sq11-list500* (loop for i below 500 collect i))
(defparameter *sq11-char-list* (coerce (concatenate 'string (make-string 200 :initial-element #\x) "needle" "tail") 'list))
(defparameter *sq11-u32-unsorted*
  (let ((v (make-array 256 :element-type '(unsigned-byte 32))))
    (dotimes (i 256 v) (setf (aref v i) (logand #xffff (+ (* i 997) 13))))))
(defparameter *sq11-adj-f64*
  (let ((v (make-array 256 :element-type 'double-float :adjustable t)))
    (dotimes (i 256 v) (setf (aref v i) (float (mod (* i 73) 256) 1d0)))))
(defparameter *sq11-u16-a*
  (let ((v (make-array 128 :element-type '(unsigned-byte 16))))
    (dotimes (i 128 v) (setf (aref v i) (* i 4)))))
(defparameter *sq11-u16-b*
  (let ((v (make-array 128 :element-type '(unsigned-byte 16))))
    (dotimes (i 128 v) (setf (aref v i) (+ 2 (* i 4))))))
(defparameter *sq11-s-a* "AaBbCcDdEeFfGgHhIiJjKkLlMmNnOoPpQqRrSsTtUuVvWwXxYyZz")
(defparameter *sq11-s-b* "aAbBcCdDeEfFgGhHiIjJkKlLmMnNoOpPqQrRsStTuUvVwWxXyYzZ")
(defparameter *sq11-f64-abs-a*
  (let ((v (make-array 128 :element-type 'double-float)))
    (dotimes (i 128 v) (setf (aref v i) (* (if (evenp i) 1d0 -1d0) (* i 2.0d0))))))
(defparameter *sq11-f64-abs-b*
  (let ((v (make-array 128 :element-type 'double-float)))
    (dotimes (i 128 v) (setf (aref v i) (* (if (evenp i) -1d0 1d0) (+ 1.0d0 (* i 2.0d0)))))))
(defparameter *sq11-byte-list* (loop for i below 128 collect (logand i 255)))
(defparameter *sq11-u8-128*
  (let ((v (make-array 128 :element-type '(unsigned-byte 8))))
    (dotimes (i 128 v) (setf (aref v i) (logand (+ i 7) 255)))))
(defparameter *sq11-elt-u32* (copy-seq *sq11-u32-unsorted*))
(defparameter *sq11-elt-list* (loop for i below 32 collect i))
(defparameter *sq11-sub-str* (copy-seq "AbCdEfGhIjKlMnOpQrStUvWxYz_aBcDeFgHiJkLmNoPqRsTuVwXyZ_0123456789"))

(row11 "seq11/nreverse-bit-and-u2-vec" 300
  (let ((b (nreverse *sq11-bv2k*))
        (u (nreverse *sq11-u2*)))
    (+ (sbit b s) (aref u s))))

(row11 "seq11/chained-disp-copy-subseq-rev" 250
  (let ((c1 (copy-seq *sq11-u8-d2*))
        (c2 (subseq *sq11-f64-d2* 16 200))
        (r1 (reverse *sq11-u8-d2*))
        (r2 (nreverse *sq11-f64-d2*)))
    (logand #xffffff (+ (aref c1 s) (fdigest11 (aref c2 s))
                        (aref r1 s) (fdigest11 (aref r2 s))))))

(row11 "seq11/map-typed-out-and-4seq" 180
  (let* ((m1 (map '(simple-array double-float (*))
                  (lambda (x y) (declare (type double-float x y)) (+ x (* 0.5d0 y)))
                  *sq11-f64-a* *sq11-f64-b*))
         (m2 (map 'string #'char-upcase *sq11-s-a*))
         (m3 (map 'vector (lambda (a b c d) (logand #xffff (+ a b c d)))
                  *sq11-u8-128* *sq11-u16-a* *sq11-u16-b* *sq11-u8-128*)))
    (logand #xffffff (+ (fdigest11 (aref m1 s)) (sdigest11 m2) (svref m3 s)))))

(row11 "seq11/mismatch-sv-u64-bit-from-end" 250
  (let ((m1 (mismatch *sq11-sv-a* *sq11-sv-b*))
        (m2 (mismatch *sq11-u64-a* *sq11-u64-b*))
        (m3 (mismatch *sq11-bv-a* *sq11-bv-b* :from-end t))
        (m4 (mismatch *sq11-list500* *sq11-list500* :end1 200 :end2 200)))
    (logand #xffffff (+ (or m1 0) (or m2 0) (or m3 0) (or m4 0)))))

(row11 "seq11/search-sv-u64-list-from-end" 150
  (let ((p1 (search *sq11-pat-sv* *sq11-sv-a*))
        (p2 (search *sq11-pat-u64* *sq11-u64-a*))
        (p3 (search '(400 401 402) *sq11-list500* :from-end t))
        (p4 (search "needle" *sq11-char-list*)))
    (logand #xffffff (+ (or p1 0) (or p2 0) (or p3 0) (or p4 0)))))

(row11 "seq11/pos-find-count-u64-c128-disp-bit" 200
  (let ((c1 (count (+ #x9000000000000000 s) *sq11-u64-a*))
        (p1 (position (complex (float (+ 100 s) 1d0) (float (+ 101 s) 1d0)) *sq11-c128-a*))
        (f1 (find (- #x5000000000000000 (* (+ 50 s) 3)) *sq11-s64-a* :from-end t))
        (c2 (count 1 *sq11-bv-disp*))
        (c3 (count 3.0f0 *sq11-f32-a* :test #'=)))
    (logand #xffffff (+ c1 (or p1 0) (if f1 (logand #xffff f1) 0) c2 c3))))

(row11 "seq11/sort-typed-key-and-adj" 80
  (let* ((u (copy-seq *sq11-u32-unsorted*))
         (a (make-array 256 :element-type 'double-float :adjustable t :initial-contents *sq11-adj-f64*))
         (su (stable-sort u #'< :key (lambda (x) (declare (type fixnum x)) (logand x 255))))
         (sa (sort a #'<)))
    (logand #xffffff (+ (aref su s) (fdigest11 (aref sa s))))))

(row11 "seq11/merge-u16-str-lessp-and-key" 150
  (let ((m1 (merge '(vector (unsigned-byte 16)) (copy-seq *sq11-u16-a*) (copy-seq *sq11-u16-b*) #'<))
        (m2 (merge 'string (copy-seq *sq11-s-a*) (copy-seq *sq11-s-b*) #'char-lessp))
        (m3 (merge '(vector double-float) (copy-seq *sq11-f64-abs-a*) (copy-seq *sq11-f64-abs-b*) #'< :key #'abs)))
    (logand #xffffff (+ (aref m1 s) (sdigest11 m2) (fdigest11 (aref m3 s))))))

(row11 "seq11/make-sequence-and-concat-mixed" 200
  (let ((s1 (make-sequence '(vector (unsigned-byte 8)) 64 :initial-element (logand s 255)))
        (s2 (make-sequence 'bit-vector 128 :initial-element (logand s 1)))
        (c1 (concatenate 'list *sq11-u8-128* *sq11-u8-128*))
        (c2 (concatenate '(vector (unsigned-byte 8)) *sq11-byte-list* *sq11-u8-128*)))
    (logand #xffffff (+ (aref s1 0) (bit s2 0) (car c1) (aref c2 s)))))

(row11 "seq11/elt-setf-elt-vec-and-list" 250
  (let ((v *sq11-elt-u32*) (l *sq11-elt-list*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 128)
      (let ((cur (elt v i)))
        (setf (elt v i) (logand #xffff (+ cur s 1)))
        (incf acc cur)))
    (dotimes (i 32)
      (let ((cur (elt l i)))
        (setf (elt l i) (logand #xffff (+ cur 1)))
        (incf acc cur)))
    (logand #xffffff acc)))

(row11 "seq11/nsubstitute-char-equal-disp-bit-u64" 200
  (let* ((str (copy-seq *sq11-sub-str*))
         (r1 (nsubstitute #\X #\a str :test #'char-equal))
         (r2 (substitute 1 0 *sq11-bv-disp* :end 256))
         (u (copy-seq *sq11-u64-a*))
         (r3 (nsubstitute #x900000000000aaaa (logand s 63) u
                          :key (lambda (x) (logand x 63)) :end 128)))
    (logand #xffffff (+ (sdigest11 r1) (bit r2 s) (logand #xffff (aref r3 s))))))

;;; ============================================================================
;;; 7. Lists & Property Lists (list11/)
;;; ============================================================================

(defparameter *l11-tree*
  (loop for i below 250 collect (cons i (cons (+ i 1) (list (+ i 2))))))
(defparameter *l11-list500-a* (loop for i below 500 collect (+ i 1)))
(defparameter *l11-list500-b* (loop for i below 500 collect (+ i 1)))
(defparameter *l11-adj-u32-a* (make-array 256 :element-type '(unsigned-byte 32) :adjustable t :initial-element 42))
(defparameter *l11-adj-u32-b* (make-array 256 :element-type '(unsigned-byte 32) :adjustable t :initial-element 42))
(defparameter *l11-c128-b* (copy-seq *sq11-c128-a*))
(defparameter *l11-bv-disp-b*
  (make-array 512 :element-type 'bit :displaced-to *sq11-bv2k* :displaced-index-offset 19))
(defparameter *l11-alist16*
  (loop for i below 16 collect (cons (format nil "k~D" i) i)))
(defparameter *l11-alist12-a*
  (loop for i below 12 collect (cons (format nil "item-~D" i) i)))
(defparameter *l11-alist12-b*
  (loop for i from 6 below 18 collect (cons (format nil "item-~D" i) i)))
(defparameter *l11-ks16* (loop for i below 16 collect (intern (format nil "K11-~D" i) :keyword)))
(defparameter *l11-vs16* (loop for i below 16 collect (+ 100 i)))
(defparameter *l11-list64* (loop for i below 64 collect i))
(defparameter *l11-prop-sym* (make-symbol "L11-PROP"))

(row11 "list11/copy-tree-and-equalp-list-vec" 150
  (let ((ct (copy-tree *l11-tree*))
        (e1 (if (equalp *l11-list500-a* *l11-list500-b*) 1 0))
        (e2 (if (equalp *l11-adj-u32-a* *l11-adj-u32-b*) 2 0))
        (e3 (if (equalp *sq11-c128-a* *l11-c128-b*) 4 0))
        (e4 (if (equal *sq11-bv-disp* *l11-bv-disp-b*) 8 0)))
    (logand #xffffff (+ (caar ct) e1 e2 e3 e4))))

(row11 "list11/adjoin-key-and-nset-xor-small" 200
  (let* ((a1 (adjoin (cons "k99" 99) *l11-alist16* :key #'car :test #'string=))
         (a2 (adjoin (cons "k5" 5) *l11-alist16* :key #'car :test #'string=))
         (x1 (nset-exclusive-or (copy-list *l11-alist12-a*) (copy-list *l11-alist12-b*)
                                :key #'car :test #'string=)))
    (logand #xffffff (+ (length a1) (length a2) (length x1) (cdar x1)))))

(row11 "list11/nbutlast-last-n-and-pairlis" 250
  (let* ((nb (nbutlast (copy-list *l11-list64*) 4))
         (bl (butlast *l11-list64* 4))
         (ls (last *l11-list64* 4))
         (pl (pairlis *l11-ks16* *l11-vs16*)))
    (logand #xffffff (+ (length nb) (length bl) (car ls) (cdar pl)))))

(row11 "list11/get-remprop-getf-remf" 250
  (let ((sym *l11-prop-sym*) (ks *l11-ks16*) (pl nil) (acc 0))
    (declare (type fixnum acc))
    (setf (symbol-plist sym) nil)
    (dolist (k ks)
      (setf (get sym k) (+ s 10))
      (setf (getf pl k) (+ s 20)))
    (dolist (k ks)
      (incf acc (the fixnum (get sym k 0)))
      (incf acc (the fixnum (getf pl k 0))))
    (dolist (k ks)
      (when (remprop sym k) (incf acc 1))
      (when (remf pl k) (incf acc 2)))
    (logand #xffffff acc)))

;;; ============================================================================
;;; 8. CLOS, Structs & Types (clos11/)
;;; ============================================================================

(defclass c11-obj ()
  ((a :initarg :a :initform 1 :accessor c11-a)
   (b :initarg :b :initform 2 :accessor c11-b)
   (c :initarg :c :initform 3 :accessor c11-c)
   (d :initarg :d :initform 4 :accessor c11-d)
   (e :initarg :e :initform 5 :accessor c11-e)
   (f :initarg :f :initform 6 :accessor c11-f)
   (g :initarg :g :initform 7 :accessor c11-g)
   (h :initarg :h :initform 8 :accessor c11-h)
   (i :initarg :i :initform 9 :accessor c11-i)
   (j :initarg :j :initform 10 :accessor c11-j)
   (k :initarg :k :initform 11 :accessor c11-k)
   (l :initarg :l :initform 12 :accessor c11-l)))

(defclass c11-sub (c11-obj) ())
(defparameter *c11-inst* (make-instance 'c11-sub))

(defgeneric c11-comb-gf (x y)
  (:method-combination +))
(defmethod c11-comb-gf + ((x c11-obj) y) (+ (c11-a x) y))
(defmethod c11-comb-gf + ((x c11-sub) y) (+ (c11-b x) (* y 2)))
(defmethod c11-comb-gf :around ((x c11-sub) y)
  (if (next-method-p)
      (+ 1 (call-next-method x (+ y 1)))
      0))

(defparameter *c11-seq-id* 0)
(defparameter *c11-base-scale* 7)
(defstruct c11-parent
  (id (incf *c11-seq-id*))
  (scale (+ 1 *c11-base-scale*)))
(defstruct (c11-child (:include c11-parent))
  (x 0))

(defparameter *c11-char-list* (coerce "hello-base-string-coerce-test" 'list))
(defparameter *c11-sv-u32* (coerce (loop for i below 64 collect (+ 100 i)) 'vector))
(defparameter *c11-u32-64*
  (let ((v (make-array 64 :element-type '(unsigned-byte 32))))
    (dotimes (i 64 v) (setf (aref v i) (+ 10 i)))))

(row11 "clos11/coerce-targets-and-base-string" 200
  (let* ((f1 (coerce (+ 1 s) 'single-float))
         (s1 (coerce *c11-char-list* 'base-string))
         (l1 (coerce *c11-u32-64* 'list))
         (v1 (coerce *c11-sv-u32* '(simple-array (unsigned-byte 32) (*))))
         (z1 (coerce (+ 1.5f0 s) '(complex single-float))))
    (logand #xffffff (+ (fdigest11 f1) (sdigest11 s1) (car l1) (aref v1 s)
                        (fdigest11 (realpart z1))))))

(row11 "clos11/upgraded-complex-and-dyn-subtypep" 150
  (let ((ucpt-specs #((integer 0 100) (unsigned-byte 8) (signed-byte 16)
                      (mod 256) (double-float 0d0 1d0) (single-float 0f0 *)))
        (acc 0))
    (declare (type simple-vector ucpt-specs) (type fixnum acc))
    (dotimes (i 16 acc)
      (let* ((u (upgraded-complex-part-type (svref ucpt-specs (mod (+ i s) 6))))
             (t1 (list 'integer 0 (+ 10 i)))
             (t2 (list 'integer -5 (+ 50 i)))
             (t3 (list 'mod (+ 16 i)))
             (t4 (list 'signed-byte (+ 8 (logand i 7))))
             (t5 (list 'or (list 'integer 0 (+ 5 i)) '(member :a :b))))
        (when u (incf acc 1))
        (when (subtypep t1 t2) (incf acc 2))
        (when (subtypep t3 t2) (incf acc 4))
        (when (subtypep t4 'fixnum) (incf acc 8))
        (when (subtypep t5 '(or fixnum symbol)) (incf acc 16))))))

(row11 "clos11/slot-makunbound-boundp-exists" 250
  (let ((o *c11-inst*) (slots #(a b c d e f g h)) (acc 0))
    (declare (type simple-vector slots) (type fixnum acc))
    (dotimes (i 64 acc)
      (let ((sn (svref slots (logand (+ i s) 7))))
        (slot-makunbound o sn)
        (unless (slot-boundp o sn) (incf acc 1))
        (setf (slot-value o sn) (+ i s))
        (when (slot-boundp o sn) (incf acc 2))
        (when (slot-exists-p o sn) (incf acc 4))
        (when (slot-exists-p o 'nonexistent-slot) (incf acc 8))))))

(row11 "clos11/shared-and-reinit-instance" 200
  (let ((o *c11-inst*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 32 acc)
      (shared-initialize o '(a c e) :a (+ i 1) :c (+ i 2))
      (reinitialize-instance o :b (+ i 3) :d (+ i 4) :f (+ i 5) :h (+ i 6))
      (setq acc (logand #xffffff (+ acc (c11-a o) (c11-b o) (c11-c o) (c11-h o)))))))

(row11 "clos11/cnm-args-custom-comb" 250
  (let ((o *c11-inst*) (acc 0))
    (declare (type fixnum acc))
    (setf (c11-a o) 3 (c11-b o) 5)
    (dotimes (i 128 acc)
      (setq acc (logand #xffffff (+ acc (c11-comb-gf o (+ i s))))))))

(row11 "clos11/defstruct-include-dyn-default" 300
  (let ((acc 0))
    (declare (type fixnum acc))
    (setq *c11-seq-id* 0)
    (dotimes (i 128 acc)
      (let ((c (make-c11-child :x (+ i s))))
        (setq acc (logand #xffffff (+ acc (c11-child-id c) (c11-child-scale c) (c11-child-x c))))))))

;;; ============================================================================
;;; 9. Hash Tables, Packages & Pathnames (hash11/)
;;; ============================================================================

(defparameter *h11-eql-f32* (make-hash-table :test 'eql))
(defparameter *h11-eql-keys*
  (let ((v (make-array 128 :element-type 'single-float)))
    (dotimes (i 128 v)
      (let ((k (float (+ 0.5f0 (* 1.25f0 i)) 1f0)))
        (setf (aref v i) k
              (gethash k *h11-eql-f32*) (+ i 10))))))

(defparameter *h11-equalp* (make-hash-table :test 'equalp))
(defparameter *h11-ep-chars* (coerce "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ" 'simple-vector))
(defparameter *h11-ep-f32s*
  (coerce (loop for i below 32 collect (float (+ 1.5f0 (* 0.5f0 i)) 1f0)) 'vector))
(defparameter *h11-ep-u8s*
  (coerce (loop for i below 32 collect
                (make-array 8 :element-type '(unsigned-byte 8)
                            :initial-contents (list i (+ i 1) (+ i 2) (+ i 3) 4 5 6 7)))
          'vector))
(progn
  (dotimes (i 26)
    (setf (gethash (svref *h11-ep-chars* i) *h11-equalp*) (+ i 1)))
  (dotimes (i 32)
    (setf (gethash (svref *h11-ep-f32s* i) *h11-equalp*) (+ i 100))
    (setf (gethash (svref *h11-ep-u8s* i) *h11-equalp*) (+ i 200))))

(defparameter *h11-mixed-equal* (make-hash-table :test 'equal))
(defparameter *h11-mixed-strs* (make-array 2048))
(defparameter *h11-mixed-syms* #(m11-a m11-b m11-c m11-d m11-e m11-f m11-g m11-h))
(progn
  (dotimes (i 2048)
    (let ((s (format nil "key-prefix-~4,'0D-payload" i)))
      (setf (svref *h11-mixed-strs* i) s
            (gethash s *h11-mixed-equal*) i)))
  (dotimes (i 8)
    (setf (gethash (svref *h11-mixed-syms* i) *h11-mixed-equal*) (+ 10000 i))))

(defparameter *h11-pkg*
  (let ((p (or (find-package "ADV11-PKG") (make-package "ADV11-PKG" :use nil))))
    (dotimes (i 128)
      (let ((sym (intern (format nil "SYM11-~D" i) p)))
        (when (evenp i) (export sym p))))
    p))
(defparameter *h11-wide-sym-str*
  (let ((s (make-string 24 :element-type 'character :initial-element #\A)))
    (setf (char s 23) (code-char #x03B1))
    s))
(defparameter *h11-adj-sym-strs*
  (coerce (loop for i below 32 collect
                (let ((base (format nil "SYM11-~D" i)))
                  (make-array (length base) :element-type 'character :adjustable t
                              :initial-contents base)))
          'vector))
(defparameter *h11-path-full* #P"/tmp/col11/alpha/beta/gamma/report.lisp")
(defparameter *h11-path-base* #P"/tmp/col11/alpha/")
(defparameter *h11-path-rel* (make-pathname :directory '(:relative "sub" "nested") :name "out" :type "dat"))

(row11 "hash11/eql-f32-and-equalp-char-f32-u8" 200
  (let ((ht1 *h11-eql-f32*) (ks1 *h11-eql-keys*)
        (ht2 *h11-equalp*) (cs *h11-ep-chars*) (fs *h11-ep-f32s*) (us *h11-ep-u8s*)
        (acc 0))
    (declare (type (simple-array single-float (*)) ks1)
             (type simple-vector cs fs us) (type fixnum acc))
    (dotimes (i 64 acc)
      (let ((v1 (gethash (aref ks1 (logand (+ i s) 127)) ht1 0))
            (v2 (gethash (svref cs (mod (+ i 26) 52)) ht2 0))
            (v3 (gethash (svref fs (logand i 31)) ht2 0))
            (v4 (gethash (svref us (logand i 31)) ht2 0)))
        (setq acc (logand #xffffff (+ acc v1 v2 v3 v4)))))))

(row11 "hash11/equal-ht-mixed-gc-churn" 30
  (let ((ht *h11-mixed-equal*) (strs *h11-mixed-strs*) (syms *h11-mixed-syms*) (acc 0))
    (declare (type simple-vector strs syms) (type fixnum acc))
    (dotimes (r 8 acc)
      ;; Light allocation churn to trigger minor GC interleaved with lookups
      (let ((g nil))
        (dotimes (j 4000) (push j g))
        (incf acc (the fixnum (car g))))
      (dotimes (i 64)
        (incf acc (the fixnum (gethash (svref strs (logand (+ (* r 64) i s) 2047)) ht 0)))
        (incf acc (the fixnum (gethash (svref syms (logand i 7)) ht 0))))
      (setq acc (logand #xffffff acc)))))

(row11 "hash11/make-sym-wide-and-intern-adj" 250
  (let ((ws *h11-wide-sym-str*) (as *h11-adj-sym-strs*) (pkg *h11-pkg*) (acc 0))
    (declare (type simple-vector as) (type fixnum acc))
    (dotimes (i 32 acc)
      (let* ((ms (make-symbol ws))
             (str (svref as (logand (+ i s) 31)))
             (fs (find-symbol str pkg))
             (is (intern str pkg)))
        (setq acc (logand #xffffff (+ acc (length (symbol-name ms))
                                      (if fs 1 0) (if is 2 0))))))))

(row11 "hash11/pathnames-dir-file-enough-merge" 200
  (let ((pf *h11-path-full*) (pb *h11-path-base*) (pr *h11-path-rel*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 32 acc)
      (let ((d (directory-namestring pf))
            (f (file-namestring pf))
            (e (enough-namestring pf pb))
            (m (merge-pathnames pr pb)))
        (setq acc (logand #xffffff (+ acc (sdigest11 d) (sdigest11 f)
                                      (sdigest11 e) (length (pathname-name m)))))))))

;;; ============================================================================
;;; 10. Reader, Printer, Pprint, Format, Streams & Loop (io11/)
;;; ============================================================================

(defstruct pt11 (x 0) (y 0) (z 0) (w 0))

(defparameter *io11-vec-str*
  (with-output-to-string (out)
    (write-string "#(" out)
    (dotimes (i 64) (format out "~D " i))
    (write-char #\) out)))
(defparameter *io11-struct-str* "#S(PT11 :X 11 :Y 22 :Z 33 :W 44)")
(defparameter *io11-bq-str* "`(let ((,a ,b) (,c (+ ,d 1))) (list ,a ,@e ,c))")
(defparameter *io11-u32-64* *c11-u32-64*)
(defparameter *io11-mat8*
  (let ((a (make-array '(8 8))))
    (dotimes (i 8 a) (dotimes (j 8) (setf (aref a i j) (+ (* i 8) j))))))
(defparameter *io11-adj-bv*
  (make-array 128 :element-type 'bit :adjustable t :initial-element 1))
(defparameter *io11-circle-data*
  (let ((p (make-pt11 :x 1 :y 2 :z 3 :w 4)))
    (list p p (vector 1 2 3 4 5 6 7 8 9 10 11 12) (make-pt11 :x 5 :y 6 :z 7 :w 8))))
(defparameter *io11-pp-table*
  (let ((tbl (copy-pprint-dispatch nil)))
    (dotimes (i 20)
      (let ((tag (intern (format nil "PP11-TAG-~D" i) :keyword)))
        (set-pprint-dispatch `(cons (eql ,tag)) (lambda (s o) (write o :stream s)) 0 tbl)))
    (set-pprint-dispatch 'pt11 (lambda (s o) (write (pt11-x o) :stream s)) 0 tbl)
    (set-pprint-dispatch '(vector (unsigned-byte 8)) (lambda (s o) (write (length o) :stream s)) 0 tbl)
    (set-pprint-dispatch 'ratio (lambda (s o) (write o :stream s)) 0 tbl)
    (set-pprint-dispatch 'complex (lambda (s o) (write o :stream s)) 0 tbl)
    tbl))
(defparameter *io11-pp-objs*
  (vector '(:pp11-tag-0 1) '(:pp11-tag-19 2) (make-pt11 :x 9) (list 'other 3) 42 7/3))
(defparameter *io11-fp-buf*
  (make-array 512 :element-type 'character :adjustable t :fill-pointer 0))
(defparameter *io11-loop-f64* *cp11-f64-a*)
(defparameter *io11-loop-u32* *sq11-u32-unsorted*)

(defun io11-loop-typed-and-pkg (fd vu pkg)
  (declare (type (simple-array double-float (*)) fd)
           (type (simple-array (unsigned-byte 32) (*)) vu))
  (let ((s1 (loop for x across fd sum x of-type double-float))
        (s2 (loop for x across vu sum x of-type fixnum))
        (s3 (loop for x = 1.0d0 then (+ x 0.25d0) repeat 256 sum x of-type double-float))
        (s4 (loop for i below 256 maximize (aref fd i) of-type double-float))
        (s5 (loop for sym being the external-symbols of pkg count (symbolp sym)))
        (s6 (loop for sym being the symbols of pkg when (string= (symbol-name sym) "SYM11-10") return 1)))
    (logand #xffffff (+ (fdigest11 s1) (logand #xffff s2) (fdigest11 s3)
                        (fdigest11 s4) s5 (or s6 0)))))

(row11 "io11/read-vec-struct-and-backquote" 120
  (let ((v (read-from-string *io11-vec-str*))
        (st (read-from-string *io11-struct-str*))
        (bq (read-from-string *io11-bq-str*)))
    (logand #xffffff (+ (length v) (svref v s) (pt11-x st) (pt11-w st) (if (consp bq) 1 0)))))

(row11 "io11/print-typed-vec-2d-bit-circle" 100
  (let ((s1 (prin1-to-string *io11-u32-64*))
        (s2 (prin1-to-string *io11-mat8*))
        (s3 (prin1-to-string *io11-adj-bv*))
        (s4 (write-to-string *io11-circle-data* :circle t :length 8)))
    (logand #xffffff (+ (sdigest11 s1) (sdigest11 s2) (sdigest11 s3) (length s4)))))

(row11 "io11/pprint-dispatch-24-rules" 200
  (let ((tbl *io11-pp-table*) (objs *io11-pp-objs*) (acc 0))
    (declare (type simple-vector objs) (type fixnum acc))
    (dotimes (i 64 acc)
      (multiple-value-bind (fn found) (pprint-dispatch (svref objs (mod (+ i s) 6)) tbl)
        (when (and fn found) (incf acc 1))))))

(row11 "io11/format-uncompiled-and-fp-string" 150
  (let ((buf *io11-fp-buf*) (acc 0))
    (declare (type fixnum acc))
    (setf (fill-pointer buf) 0)
    (dotimes (i 16)
      (let ((s1 (format nil "~D item~:P, ~D entr~:@P (~@D)" (1+ (logand i 3)) (logand i 3) (- i 8)))
            (s2 (format nil "~$" (+ 1.25d0 (* 0.37d0 i))))
            (s3 (format nil "~12<~A~;~D~>" "key" (+ i s))))
        (format buf "~A:~D," "k" (+ i s))
        (setq acc (logand #xffffff (+ acc (sdigest11 s1) (sdigest11 s2) (sdigest11 s3))))))
    (logand #xffffff (+ acc (length buf)))))

(row11 "io11/write-byte-io-u32-s16-and-bcast" 15
  (let ((p1 (adv11-tmp "u32-io.bin"))
        (p2 (adv11-tmp "s16-io.bin"))
        (p3 (adv11-tmp "bc1.bin"))
        (p4 (adv11-tmp "bc2.bin"))
        (acc 0))
    (declare (type fixnum acc))
    (with-open-file (st p1 :direction :io :element-type '(unsigned-byte 32)
                           :if-exists :supersede :if-does-not-exist :create)
      (dotimes (i 512) (write-byte (+ #x10000 i s) st))
      (file-position st 0)
      (dotimes (i 512) (setq acc (logand #xffffff (+ acc (read-byte st))))))
    (with-open-file (st p2 :direction :io :element-type '(signed-byte 16)
                           :if-exists :supersede :if-does-not-exist :create)
      (dotimes (i 512) (write-byte (- i 256) st))
      (file-position st 0)
      (dotimes (i 512) (setq acc (logand #xffffff (+ acc (read-byte st))))))
    (with-open-file (o1 p3 :direction :output :element-type '(unsigned-byte 8)
                           :if-exists :supersede)
      (with-open-file (o2 p4 :direction :output :element-type '(unsigned-byte 8)
                             :if-exists :supersede)
        (let ((bc (make-broadcast-stream o1 o2)))
          (dotimes (i 512) (write-byte (logand (+ i s) 255) bc)))))
    (logand #xffffff (+ acc 1))))

(row11 "io11/loop-across-then-max-pkg-syms" 200
  (io11-loop-typed-and-pkg *io11-loop-f64* *io11-loop-u32* *h11-pkg*))

;;; ============================================================================
;;; 11. Eval (eval11/)
;;; ============================================================================

(row11 "eval11/eval-handler-restart-do" 80
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 8 acc)
      (let* ((v1 (eval `(handler-case (+ ,i ,s 1) (error () 0))))
             (v2 (eval `(restart-case (+ ,i ,s 2) (skip () 0))))
             (v3 (eval `(do ((j 0 (1+ j)) (sum ,i (+ sum j))) ((= j 8) sum)))))
        (setq acc (logand #xffffff (+ acc v1 v2 v3)))))))

(row11 "eval11/eval-macrolet-and-sym-macrolet" 80
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 8 acc)
      (let* ((v1 (eval `(macrolet ((inc2 (x) (list '+ x 2))) (inc2 (+ ,i ,s)))))
             (v2 (eval `(symbol-macrolet ((base (+ ,i 5))) (+ base ,s)))))
        (setq acc (logand #xffffff (+ acc v1 v2)))))))

;;; ============================================================================
;;; Runner
;;; ============================================================================

(dolist (entry (nreverse *adv-benches*))
  (adv-run (car entry) (cdr entry)))
