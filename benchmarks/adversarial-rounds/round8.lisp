;;;; Adversarial micro-benchmarks, round 8: COL, SBCL and compiled CLISP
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

(defun adv8-tmp (file)
  (let ((impl (string-upcase (lisp-implementation-type))))
    (format nil "/tmp/adv8-~A-~A"
            (cond ((search "SBCL" impl) "sbcl") ((search "CLISP" impl) "clisp") (t "col"))
            file)))

(defmacro repeat8 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row8 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat8 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun lcg8 (x) (logand #xffff (+ (* 25173 x) 13849)))
(defun dense8 (bits seed)
  (loop with x = seed with n = 1 repeat (floor bits 16)
        do (setf x (lcg8 x) n (logior (ash n 16) x)) finally (return n)))
(defun pool8 (fn) (coerce (loop for s below 64 collect (funcall fn s)) 'vector))
(defun fold8 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (+ (if (< n 0) 7 0) (ldb (byte 20 0) a)
       (* 33 (ldb (byte 20 (max 0 (- len 20))) a)))))
(defun fdigest8 (x)
  (let ((ax (abs (float x 1d0))))
    (if (zerop ax) 0
        (multiple-value-bind (m e) (decode-float ax)
          (logand #xffffff (+ (if (< x 0) 1 0) (* 17 (+ e 2000)) (round (* m 100000d0))))))))
(defun sdigest8 (str)
  (let ((n (length str)))
    (if (zerop n) 0
        (+ n (* 13 (char-code (char str 0)))
           (* 31 (char-code (char str (ash n -1))))
           (* 67 (char-code (char str (1- n))))))))

;;; ============================================================================
;;; 1. GC & Allocation (gc8/)
;;; ============================================================================

(defparameter *gc8-ub8* (make-array (* 4 1024 1024) :element-type '(unsigned-byte 8) :initial-element 3))
(defparameter *gc8-f64* (make-array (* 512 1024) :element-type 'double-float :initial-element 1.0d0))
(defparameter *gc8-sv-fix* (make-array (* 256 1024) :initial-element 7))
(defparameter *gc8-sv-ptr* (make-array (* 128 1024) :initial-element nil))
(defparameter *gc8-static*
  (let ((v (make-array 65536)))
    (dotimes (i 65536 v) (setf (svref v i) (cons i (cons (+ i 1) (+ i 2)))))))

(declaim (notinline gc8-churn-nursery))
(defun gc8-churn-nursery (n seed)
  (let ((acc seed))
    (dotimes (i n acc)
      (let ((c (cons i (cons (+ i seed) nil))))
        (setq acc (logand #xffffff (+ acc (car c) (cadr c))))))))

(row8 "gc8/old-unboxed-ub8-write-storm" 12
  (let ((a *gc8-ub8*) (acc 0))
    (declare (type (simple-array (unsigned-byte 8) (*)) a))
    (dotimes (round 12)
      (setq acc (logand #xffffff (+ acc (gc8-churn-nursery 6000 (+ s round)))))
      (dotimes (p 256)
        (let ((idx (the fixnum (+ (the fixnum (ash p 14)) s round))))
          (setf (aref a idx) (logand #xff (+ s p round)))
          (setq acc (logand #xffffff (+ acc (aref a idx)))))))
    acc))

(row8 "gc8/old-unboxed-f64-write-storm" 12
  (let ((a *gc8-f64*) (acc 0))
    (declare (type (simple-array double-float (*)) a))
    (dotimes (round 12)
      (setq acc (logand #xffffff (+ acc (gc8-churn-nursery 6000 (+ s round)))))
      (dotimes (p 256)
        (let ((idx (the fixnum (+ (the fixnum (ash p 11)) s round))))
          (setf (aref a idx) (float (+ s p round) 1d0))
          (setq acc (logand #xffffff (+ acc (truncate (aref a idx))))))))
    acc))

(row8 "gc8/old-fixnum-sv-write-storm" 12
  (let ((a *gc8-sv-fix*) (acc 0))
    (declare (type simple-vector a))
    (dotimes (round 12)
      (setq acc (logand #xffffff (+ acc (gc8-churn-nursery 6000 (+ s round)))))
      (dotimes (p 128)
        (let ((idx (the fixnum (+ (the fixnum (ash p 11)) s round))))
          (setf (svref a idx) (+ s p round))
          (setq acc (logand #xffffff (+ acc (the fixnum (svref a idx))))))))
    acc))

(row8 "gc8/old-to-young-pointer-storm" 10
  (let ((a *gc8-sv-ptr*) (acc 0))
    (declare (type simple-vector a))
    (dotimes (round 12)
      (dotimes (p 64)
        (let ((idx (the fixnum (+ (the fixnum (ash p 11)) s round))))
          (setf (svref a idx) (cons p (+ s round)))))
      (setq acc (logand #xffffff (+ acc (gc8-churn-nursery 6000 (+ s round)))))
      (let ((cell (svref a (+ (ash (logand round 63) 11) s round))))
        (setq acc (logand #xffffff (+ acc (car cell) (cdr cell))))))
    acc))

(row8 "gc8/medium-lived-retention-churn" 8
  (let ((ring (make-array 512)) (acc 0) (st *gc8-static*))
    (dotimes (i 2500)
      (let ((node (cons (svref st (logand i 65535)) (list i (+ i s) (* i 3)))))
        (setf (svref ring (logand i 511)) node)
        (setq acc (logand #xffffff (+ acc (caar node) (cadr node))))))
    acc))

(declaim (notinline gc8-apply-sum))
(defun gc8-apply-sum (fn vec)
  (declare (type simple-vector vec))
  (let ((acc 0))
    (dotimes (i (length vec) acc)
      (setq acc (logand #xffffff (+ acc (funcall fn (svref vec i))))))))

(defparameter *gc8-small-sv* (coerce (loop for i below 64 collect i) 'vector))

(row8 "gc8/dynamic-extent-closure-and-buf" 8000
  (let ((bias (+ s 7))
        (buf (make-array 32 :element-type 'double-float :initial-element 0d0)))
    (declare (dynamic-extent buf))
    (flet ((f (x) (+ (the fixnum x) bias)))
      (declare (dynamic-extent #'f))
      (dotimes (i 32) (setf (aref buf i) (float (+ i bias) 1d0)))
      (+ (gc8-apply-sum #'f *gc8-small-sv*)
         (truncate (aref buf (logand s 31)))))))

;;; ============================================================================
;;; 2. CLOS (clos8/)
;;; ============================================================================

(defclass c8-base () ((x :initarg :x :initform 0 :accessor c8-x)
                      (y :initarg :y :initform 0 :accessor c8-y)))
(defclass c8-sub (c8-base) ((z :initarg :z :initform 1 :accessor c8-z)))
(defclass c8-sub2 (c8-sub) ((w :initarg :w :initform 2 :accessor c8-w)))
(defclass c8-alt (c8-base) ((a :initarg :a :initform 3)))

(defgeneric c8-step2 (obj n))
(defmethod c8-step2 ((obj c8-base) (n integer)) (+ (c8-x obj) n))
(defmethod c8-step2 ((obj c8-sub) (n integer)) (+ (call-next-method obj (+ n 3)) (c8-z obj)))

(defgeneric c8-step3 (obj a b))
(defmethod c8-step3 ((obj c8-base) (a integer) (b integer)) (+ (c8-x obj) a (* 2 b)))
(defmethod c8-step3 ((obj c8-sub) (a integer) (b integer)) (call-next-method obj (+ a 1) (+ b 2)))

(defparameter *c8-sub* (make-instance 'c8-sub :x 11 :y 22 :z 33))
(defparameter *c8-objs4*
  (vector (make-instance 'c8-base :x 1 :y 2)
          (make-instance 'c8-sub :x 3 :y 4 :z 5)
          (make-instance 'c8-sub2 :x 6 :y 7 :z 8 :w 9)
          (make-instance 'c8-alt :x 10 :y 11 :a 12)))

(row8 "clos8/cnm-2arg-explicit-args" 20000
  (c8-step2 *c8-sub* s))

(row8 "clos8/cnm-3arg-explicit-args" 20000
  (c8-step3 *c8-sub* s (+ s 5)))

(defvar *c8-stamp* 0)
(defclass c8-wide20 ()
  ((s0 :initarg :s0 :initform 0) (s1 :initarg :s1 :initform 1)
   (s2 :initarg :s2 :initform 2) (s3 :initarg :s3 :initform 3)
   (s4 :initarg :s4 :initform 4) (s5 :initarg :s5 :initform 5)
   (s6 :initarg :s6 :initform 6) (s7 :initarg :s7 :initform 7)
   (s8 :initarg :s8 :initform 8) (s9 :initarg :s9 :initform 9)
   (s10 :initarg :s10 :initform 10) (s11 :initarg :s11 :initform 11)
   (s12 :initarg :s12 :initform 12) (s13 :initarg :s13 :initform 13)
   (s14 :initarg :s14 :initform 14) (s15 :initarg :s15 :initform 15)
   (s16 :initarg :s16 :initform 16) (s17 :initarg :s17 :initform 17)
   (s18 :initarg :s18 :initform 18) (s19 :initarg :s19 :initform 19))
  (:default-initargs :s19 (setq *c8-stamp* (logand #xffff (1+ *c8-stamp*)))))

(defclass c8-wide20-before ()
  ((s0 :initarg :s0 :initform 0) (s1 :initarg :s1 :initform 1)
   (s2 :initarg :s2 :initform 2) (s3 :initarg :s3 :initform 3)
   (s4 :initarg :s4 :initform 4) (s5 :initarg :s5 :initform 5)
   (s6 :initarg :s6 :initform 6) (s7 :initarg :s7 :initform 7)
   (s8 :initarg :s8 :initform 8) (s9 :initarg :s9 :initform 9)
   (s10 :initarg :s10 :initform 10) (s11 :initarg :s11 :initform 11)
   (s12 :initarg :s12 :initform 12) (s13 :initarg :s13 :initform 13)
   (s14 :initarg :s14 :initform 14) (s15 :initarg :s15 :initform 15)
   (s16 :initarg :s16 :initform 16) (s17 :initarg :s17 :initform 17)
   (s18 :initarg :s18 :initform 18) (s19 :initarg :s19 :initform 19)))
(defmethod initialize-instance :before ((o c8-wide20-before) &key)
  (setq *c8-stamp* (logand #xffff (1+ *c8-stamp*))))

(row8 "clos8/make-instance-20slots-default-initarg" 5000
  (let ((o (make-instance 'c8-wide20 :s0 s :s1 (+ s 2))))
    (+ (slot-value o 's0) (slot-value o 's19))))

(row8 "clos8/make-instance-20slots-init-before" 5000
  (let ((o (make-instance 'c8-wide20-before :s0 s :s1 (+ s 2))))
    (+ (slot-value o 's0) (slot-value o 's1))))

(defparameter *c8-classes* (vector 'c8-base 'c8-sub 'c8-sub2 'c8-alt))
(row8 "clos8/make-instance-dynamic-class" 15000
  (let* ((cls (svref *c8-classes* (logand s 3)))
         (o (make-instance cls :x s :y (+ s 1))))
    (+ (c8-x o) (c8-y o))))

(defclass c8-shared ()
  ((local :initarg :local :initform 0)
   (shared :allocation :class :initform 10)))
(defparameter *c8-shared-obj* (make-instance 'c8-shared :local 5))

(row8 "clos8/slot-value-class-allocation" 40000
  (let ((o *c8-shared-obj*))
    (setf (slot-value o 'shared) (+ s 10))
    (+ (slot-value o 'shared) (slot-value o 'local))))

(defparameter *c8-slot-names* (vector 'x 'y))
(row8 "clos8/setf-slot-value-dynamic-name" 40000
  (let ((o (svref *c8-objs4* (logand s 3)))
        (nm (svref *c8-slot-names* (logand s 1))))
    (setf (slot-value o nm) (+ s 1))
    (slot-value o nm)))

(row8 "clos8/slot-boundp-polymorphic-4" 40000
  (let ((o (svref *c8-objs4* (logand s 3))))
    (slot-makunbound o 'y)
    (let ((b0 (if (slot-boundp o 'y) 1 0)))
      (setf (slot-value o 'y) s)
      (+ b0 (if (slot-boundp o 'y) 2 0) (slot-value o 'y)))))

(defgeneric c8-four (a b c d))
(defmethod c8-four ((a c8-base) (b c8-base) (c integer) (d integer)) (+ (c8-x a) (c8-x b) c d))
(defmethod c8-four ((a c8-sub) (b c8-sub) (c integer) (d integer)) (+ (c8-z a) (c8-z b) (* 2 c) d))

(row8 "clos8/gf-4arg-dispatch" 30000
  (let ((a (svref *c8-objs4* (logand s 3)))
        (b (svref *c8-objs4* (logand (1+ s) 3))))
    (c8-four a b s (+ s 3))))

(defgeneric c8-eql2 (a b))
(defmethod c8-eql2 ((a c8-base) (b c8-base)) (+ (c8-x a) (c8-y b)))
(defmethod c8-eql2 ((a (eql :sentinel)) (b c8-base)) (+ 99 (c8-x b)))

(row8 "clos8/gf-2arg-with-eql-specializer" 40000
  (let ((a (svref *c8-objs4* (logand s 3)))
        (b (svref *c8-objs4* (logand (+ s 2) 3))))
    (c8-eql2 a b)))

(defgeneric c8-comb-plus (obj &optional scale) (:method-combination +))
(defmethod c8-comb-plus + ((o c8-base) &optional (scale 1)) (* scale (c8-x o)))
(defmethod c8-comb-plus + ((o c8-sub) &optional (scale 1)) (* scale (c8-z o)))
(defmethod c8-comb-plus + ((o c8-sub2) &optional (scale 1)) (* scale (c8-w o)))

(row8 "clos8/gf-optional-plus-combination" 25000
  (c8-comb-plus (svref *c8-objs4* 2) (1+ (logand s 3))))

(defgeneric c8-opt-ba (obj &optional inc))
(defmethod c8-opt-ba ((o c8-base) &optional (inc 1)) (+ (c8-x o) inc))
(defmethod c8-opt-ba :before ((o c8-sub) &optional (inc 1)) (setf (c8-y o) (+ (c8-x o) inc)))
(defmethod c8-opt-ba :after ((o c8-sub) &optional (inc 1)) (setf (c8-z o) (+ (c8-y o) inc)))

(row8 "clos8/gf-optional-before-after" 25000
  (c8-opt-ba *c8-sub* (1+ (logand s 7))))

(defclass c8-m1 () ((v :initarg :v :initform 1)))
(defclass c8-m2 () ((v :initarg :v :initform 2) (u :initarg :u :initform 3)))
(defclass c8-m3 () ((v :initarg :v :initform 4) (u :initarg :u :initform 5) (t1 :initarg :t1 :initform 6)))
(defparameter *c8-morph* (make-instance 'c8-m1 :v 7))
(defparameter *c8-morph-classes* (vector 'c8-m1 'c8-m2 'c8-m3))

(row8 "clos8/change-class-ping-pong" 3000
  (let ((target (svref *c8-morph-classes* (mod s 3))))
    (change-class *c8-morph* target :v s)
    (slot-value *c8-morph* 'v)))

(row8 "clos8/reinitialize-instance-poly" 6000
  (let ((o (svref *c8-objs4* (logand s 3))))
    (reinitialize-instance o :x s :y (+ s 3))
    (+ (c8-x o) (c8-y o))))

;;; ============================================================================
;;; 3. Structs & Types (struct8/)
;;; ============================================================================

(defstruct s8-body
  (x 0.0d0 :type double-float)
  (y 0.0d0 :type double-float)
  (vx 0.1d0 :type double-float)
  (vy -0.05d0 :type double-float))

(defparameter *s8-bodies*
  (coerce (loop for i below 64 collect
                (make-s8-body :x (float i 1d0) :y (float (* i 2) 1d0)
                              :vx (* 0.01d0 (1+ (mod i 7))) :vy (* -0.01d0 (1+ (mod i 5)))))
          'vector))

(row8 "struct8/raw-f64-slot-update" 1000
  (let ((dt 0.015625d0) (acc 0.0d0) (v *s8-bodies*))
    (declare (type simple-vector v) (type double-float dt acc))
    (dotimes (i 64)
      (let ((b (svref v i)))
        (declare (type s8-body b))
        (setf (s8-body-x b) (+ (s8-body-x b) (* dt (s8-body-vx b)))
              (s8-body-y b) (+ (s8-body-y b) (* dt (s8-body-vy b))))
        (incf acc (+ (s8-body-x b) (s8-body-y b)))))
    (fdigest8 acc)))

(defstruct s8-u64
  (a 0 :type (unsigned-byte 64))
  (b 0 :type (unsigned-byte 64)))

(defparameter *s8-u64-vec*
  (coerce (loop for i below 64 collect
                (make-s8-u64 :a (+ #x1000000000000001 (* i #x9e3779b9))
                             :b (+ #x2000000000000003 (* i #x85ebca6b))))
          'vector))

(row8 "struct8/raw-u64-slot-update" 1000
  (let ((acc 0) (v *s8-u64-vec*))
    (declare (type simple-vector v) (type (unsigned-byte 64) acc))
    (dotimes (i 64)
      (let* ((o (svref v i))
             (a (s8-u64-a o))
             (b (s8-u64-b o))
             (na (logand #xffffffffffffffff (+ a (ash b -3) s)))
             (nb (logand #xffffffffffffffff (logxor b (ash na 5)))))
        (declare (type s8-u64 o) (type (unsigned-byte 64) a b na nb))
        (setf (s8-u64-a o) na (s8-u64-b o) nb)
        (setq acc (logand #xffffffffffffffff (logxor acc na nb)))))
    (logand #xffffff acc)))

(defstruct s8-d0 (a 1 :type fixnum) (b 2 :type fixnum))
(defstruct (s8-d1 (:include s8-d0)) (c 3 :type fixnum))
(defstruct (s8-d2 (:include s8-d1)) (d 4 :type fixnum))
(defstruct (s8-d3 (:include s8-d2)) (e 5 :type fixnum))
(defstruct (s8-d4 (:include s8-d3)) (f 6 :type fixnum))
(defstruct (s8-d5 (:include s8-d4)) (g 7 :type fixnum))
(defstruct (s8-d6 (:include s8-d5)) (h 8 :type fixnum))
(defstruct (s8-leaf1 (:include s8-d6)) (k1 10 :type fixnum))
(defstruct (s8-leaf2 (:include s8-d6)) (k2 20 :type fixnum))
(defstruct (s8-leaf3 (:include s8-d6)) (k3 30 :type fixnum))
(defstruct (s8-leaf4 (:include s8-d6)) (k4 40 :type fixnum))

(defparameter *s8-leaves*
  (vector (make-s8-leaf1 :a 1 :b 2) (make-s8-leaf2 :a 3 :b 4)
          (make-s8-leaf3 :a 5 :b 6) (make-s8-leaf4 :a 7 :b 8)))

(row8 "struct8/deep-include-predicate-poly" 80000
  (let ((o (svref *s8-leaves* (logand s 3))))
    (+ (if (s8-d0-p o) 1 0) (if (s8-d3-p o) 2 0) (if (typep o 's8-d1) 4 0))))

(row8 "struct8/deep-include-parent-accessor" 100000
  (let ((o (svref *s8-leaves* (logand s 3))))
    (setf (s8-d0-a o) (+ s 1))
    (+ (s8-d0-a o) (s8-d0-b o) (s8-d3-e o))))

(defstruct (s8-ub8 (:type (vector (unsigned-byte 8)))) (r 0) (g 0) (b 0) (a 255))
(row8 "struct8/typed-vector-ub8-struct" 20000
  (let ((p (make-s8-ub8 :r s :g (logand #xff (* s 3)) :b (logand #xff (+ s 9)))))
    (setf (s8-ub8-r p) (logand #xff (+ (s8-ub8-r p) 1)))
    (+ (s8-ub8-r p) (s8-ub8-g p) (s8-ub8-b p) (s8-ub8-a p))))

(defstruct (s8-f64v (:type (vector double-float))) (x 0d0) (y 0d0) (z 0d0))
(row8 "struct8/typed-vector-f64-struct" 20000
  (let ((p (make-s8-f64v :x (float s 1d0) :y (float (+ s 1) 1d0) :z (float (+ s 2) 1d0))))
    (setf (s8-f64v-x p) (+ (s8-f64v-x p) (s8-f64v-y p)))
    (truncate (+ (s8-f64v-x p) (s8-f64v-z p)))))

(defstruct (s8-lst (:type list)) (x 0) (y 0) (z 0))
(row8 "struct8/list-type-struct-ops" 40000
  (let ((p (make-s8-lst :x s :y (+ s 1) :z (+ s 2))))
    (setf (s8-lst-y p) (+ (s8-lst-x p) (s8-lst-z p)))
    (+ (s8-lst-x p) (s8-lst-y p) (s8-lst-z p))))

(defstruct s8-boa-base (a 10) (b (+ 20 3)) (c 30) (d 40))
(defstruct (s8-boa-child (:include s8-boa-base) (:constructor make-s8-boa-child (e))) (e 0))
(row8 "struct8/boa-include-defaults" 30000
  (let ((p (make-s8-boa-child s)))
    (+ (s8-boa-child-a p) (s8-boa-child-b p) (s8-boa-child-c p) (s8-boa-child-e p))))

(row8 "struct8/subtypep-compound-arrays" 4000
  (+ (if (subtypep '(simple-array double-float (*)) '(array double-float 1)) 1 0)
     (if (subtypep '(unsigned-byte 8) '(integer 0 255)) 2 0)
     (if (subtypep '(member 1 2 3) '(unsigned-byte 8)) 4 0)
     (if (subtypep '(cons fixnum string) '(cons integer sequence)) 8 0)))

(defparameter *s8-mat2d* (make-array '(8 8) :element-type 'double-float :initial-element 1.5d0))
(defparameter *s8-specs* (vector '(array double-float (* *)) '(simple-array double-float (8 8))
                                 '(array bit (* *)) '(simple-array double-float (*))))
(defparameter *s8-ivec* (coerce (loop for i below 64 collect (float i 1d0)) 'vector))

(row8 "struct8/dynamic-typep-array-coerce" 3000
  (let* ((spec (svref *s8-specs* (logand s 3)))
         (hit (if (typep *s8-mat2d* spec) 1 0))
         (v (coerce *s8-ivec* '(simple-array double-float (*)))))
    (+ hit (truncate (aref v (logand s 63))))))

;;; ============================================================================
;;; 4. Control, Dispatch, Conditions, Calling, Eval (ctl8/)
;;; ============================================================================

(defparameter *ctl8-mixed*
  (coerce (loop for i below 64 collect
                (ecase (mod i 4)
                  (0 (+ i 10))
                  (1 (float (+ i 1) 1d0))
                  (2 (cons i (+ i 1)))
                  (3 (make-string (1+ (mod i 7)) :initial-element #\a))))
          'vector))

(row8 "ctl8/non-tail-typecase-loop" 4000
  (let ((acc 0) (v *ctl8-mixed*))
    (declare (type simple-vector v))
    (dotimes (i 64 acc)
      (let ((x (svref v i)))
        (incf acc (typecase x
                    (fixnum (+ x 1))
                    (double-float (truncate x))
                    (cons (+ (car x) (cdr x)))
                    (string (length x))
                    (t 0)))))))

(row8 "ctl8/non-tail-etypecase-loop" 4000
  (let ((acc 0) (v *ctl8-mixed*))
    (declare (type simple-vector v))
    (dotimes (i 64 acc)
      (let ((x (svref v i)))
        (incf acc (etypecase x
                    (fixnum (+ x 1))
                    (double-float (truncate x))
                    (cons (+ (car x) (cdr x)))
                    (string (length x))))))))

(row8 "ctl8/shiftf-4vars-loop" 50000
  (let ((a s) (b (+ s 1)) (c (+ s 2)) (d (+ s 3)))
    (dotimes (i 4) (shiftf a b c d (+ i s)))
    (+ a (* 3 b) (* 5 c) (* 7 d))))

(defparameter *ctl8-ops* (make-array 256 :element-type '(unsigned-byte 8)))
(dotimes (i 256) (setf (aref *ctl8-ops* i) (mod (* (+ i 7) 13) 48)))

(defun ctl8-run-int-case (ops seed)
  (declare (type (simple-array (unsigned-byte 8) (*)) ops) (type fixnum seed))
  (let ((acc seed))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((op (aref ops i)))
        (setq acc (logand #xffffff
                    (case op
                      (0 (+ acc 1)) (1 (+ acc 3)) (2 (- acc 2)) (3 (logxor acc 5))
                      (4 (+ acc 7)) (5 (- acc 4)) (6 (logxor acc 11)) (7 (+ acc 13))
                      (8 (+ acc 17)) (9 (- acc 6)) (10 (logxor acc 19)) (11 (+ acc 23))
                      (12 (+ acc 29)) (13 (- acc 8)) (14 (logxor acc 31)) (15 (+ acc 37))
                      (16 (+ acc 41)) (17 (- acc 10)) (18 (logxor acc 43)) (19 (+ acc 47))
                      (20 (+ acc 53)) (21 (- acc 12)) (22 (logxor acc 59)) (23 (+ acc 61))
                      (24 (+ acc 67)) (25 (- acc 14)) (26 (logxor acc 71)) (27 (+ acc 73))
                      (28 (+ acc 79)) (29 (- acc 16)) (30 (logxor acc 83)) (31 (+ acc 89))
                      (32 (+ acc 97)) (33 (- acc 18)) (34 (logxor acc 101)) (35 (+ acc 103))
                      (36 (+ acc 107)) (37 (- acc 20)) (38 (logxor acc 109)) (39 (+ acc 113))
                      (40 (+ acc 127)) (41 (- acc 22)) (42 (logxor acc 131)) (43 (+ acc 137))
                      (44 (+ acc 139)) (45 (- acc 24)) (46 (logxor acc 149)) (47 (+ acc 151))
                      (otherwise acc))))))))

(defun ctl8-run-int-ecase (ops seed)
  (declare (type (simple-array (unsigned-byte 8) (*)) ops) (type fixnum seed))
  (let ((acc seed))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((op (aref ops i)))
        (setq acc (logand #xffffff
                    (ecase op
                      (0 (+ acc 1)) (1 (+ acc 3)) (2 (- acc 2)) (3 (logxor acc 5))
                      (4 (+ acc 7)) (5 (- acc 4)) (6 (logxor acc 11)) (7 (+ acc 13))
                      (8 (+ acc 17)) (9 (- acc 6)) (10 (logxor acc 19)) (11 (+ acc 23))
                      (12 (+ acc 29)) (13 (- acc 8)) (14 (logxor acc 31)) (15 (+ acc 37))
                      (16 (+ acc 41)) (17 (- acc 10)) (18 (logxor acc 43)) (19 (+ acc 47))
                      (20 (+ acc 53)) (21 (- acc 12)) (22 (logxor acc 59)) (23 (+ acc 61))
                      (24 (+ acc 67)) (25 (- acc 14)) (26 (logxor acc 71)) (27 (+ acc 73))
                      (28 (+ acc 79)) (29 (- acc 16)) (30 (logxor acc 83)) (31 (+ acc 89))
                      (32 (+ acc 97)) (33 (- acc 18)) (34 (logxor acc 101)) (35 (+ acc 103))
                      (36 (+ acc 107)) (37 (- acc 20)) (38 (logxor acc 109)) (39 (+ acc 113))
                      (40 (+ acc 127)) (41 (- acc 22)) (42 (logxor acc 131)) (43 (+ acc 137))
                      (44 (+ acc 139)) (45 (- acc 24)) (46 (logxor acc 149)) (47 (+ acc 151)))))))))

(row8 "ctl8/dense-int-case-48" 5000 (ctl8-run-int-case *ctl8-ops* s))
(row8 "ctl8/dense-int-ecase-48" 5000 (ctl8-run-int-ecase *ctl8-ops* s))

(defparameter *ctl8-lex-str*
  (coerce (loop for i below 256 collect (char "abcdefghijklmnopqrstuvwxyz012345" (mod (* (+ i 3) 7) 32)))
          'simple-base-string))

(defun ctl8-lex-case (str seed)
  (declare (type simple-base-string str) (type fixnum seed))
  (let ((acc seed))
    (declare (type fixnum acc))
    (dotimes (i (length str) acc)
      (setq acc (logand #xffffff
                  (+ acc (case (char str i)
                           (#\a 1) (#\b 2) (#\c 3) (#\d 4) (#\e 5) (#\f 6) (#\g 7) (#\h 8)
                           (#\i 9) (#\j 10) (#\k 11) (#\l 12) (#\m 13) (#\n 14) (#\o 15) (#\p 16)
                           (#\q 17) (#\r 18) (#\s 19) (#\t 20) (#\u 21) (#\v 22) (#\w 23) (#\x 24)
                           (#\y 25) (#\z 26) (#\0 27) (#\1 28) (#\2 29) (#\3 30) (#\4 31) (#\5 32)
                           (otherwise 0))))))))

(row8 "ctl8/char-case-32-lexer" 5000 (ctl8-lex-case *ctl8-lex-str* s))

(defparameter *ctl8-syms*
  (vector :k0 :k1 :k2 :k3 :k4 :k5 :k6 :k7 :k8 :k9 :k10 :k11 :k12 :k13 :k14 :k15
          :k16 :k17 :k18 :k19 :k20 :k21 :k22 :k23 :k24 :k25 :k26 :k27 :k28 :k29 :k30 :k31))

(defun ctl8-sym-ecase (syms seed)
  (declare (type simple-vector syms) (type fixnum seed))
  (let ((acc seed))
    (declare (type fixnum acc))
    (dotimes (i 128 acc)
      (setq acc (logand #xffffff
                  (+ acc (ecase (svref syms (logand (* (+ i 5) 7) 31))
                           (:k0 1) (:k1 2) (:k2 3) (:k3 4) (:k4 5) (:k5 6) (:k6 7) (:k7 8)
                           (:k8 9) (:k9 10) (:k10 11) (:k11 12) (:k12 13) (:k13 14) (:k14 15) (:k15 16)
                           (:k16 17) (:k17 18) (:k18 19) (:k19 20) (:k20 21) (:k21 22) (:k22 23) (:k23 24)
                           (:k24 25) (:k25 26) (:k26 27) (:k27 28) (:k28 29) (:k29 30) (:k30 31) (:k31 32))))))))

(row8 "ctl8/symbol-ecase-32" 6000 (ctl8-sym-ecase *ctl8-syms* s))

(declaim (notinline ctl8-step))
(defun ctl8-step (x) (+ (the fixnum x) 3))

(row8 "ctl8/unwind-protect-no-unwind" 60000
  (let ((c 0))
    (prog1 (unwind-protect (ctl8-step s) (incf c))
      (setq c (+ c 1)))))

(row8 "ctl8/multiple-value-prog1-loop" 60000
  (let ((c 0))
    (multiple-value-prog1 (ctl8-step s) (incf c))))

(row8 "ctl8/ignore-errors-no-error" 60000
  (ignore-errors (ctl8-step s)))

(row8 "ctl8/handler-bind-closure-no-error" 40000
  (let ((tag s))
    (handler-bind ((error (lambda (c) (declare (ignore c)) (return-from nil tag))))
      (ctl8-step s))))

(row8 "ctl8/restart-case-no-invoke" 20000
  (restart-case (ctl8-step s)
    (use-value (v) v)
    (skip () 0)))

(declaim (inline ctl8-mix-f64)
         (ftype (function (double-float double-float) double-float) ctl8-mix-f64))
(defun ctl8-mix-f64 (a b)
  (+ (* a 0.75d0) (* b 0.25d0) 0.125d0))

(row8 "ctl8/inline-f64-defun-loop" 4000
  (let ((x (float (1+ s) 1d0)) (y 1.5d0))
    (declare (type double-float x y))
    (dotimes (i 256)
      (setq x (ctl8-mix-f64 x y)
            y (ctl8-mix-f64 y x)))
    (fdigest8 (+ x y))))

(declaim (notinline ctl8-six-vals))
(defun ctl8-six-vals (x)
  (declare (type fixnum x))
  (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5)))

(row8 "ctl8/mv-6values-bind-and-nth" 50000
  (multiple-value-bind (a b c d e f) (ctl8-six-vals s)
    (let ((idx (mod s 6)))
      (+ a b c d e f (nth-value idx (ctl8-six-vals (+ s 1)))))))

(defun ctl8-mutual8 (n a b c d e f g)
  (declare (type fixnum n a b c d e f g))
  (labels ((even-step (n a b c d e f g)
             (declare (type fixnum n a b c d e f g))
             (if (<= n 0) (logand #xffffff (+ a b c d e f g))
                 (odd-step (1- n) (+ a 1) (+ b 2) (- c 1) (logxor d 3) (+ e 1) (+ f 2) (+ g 1))))
           (odd-step (n a b c d e f g)
             (declare (type fixnum n a b c d e f g))
             (if (<= n 0) (logand #xffffff (+ a b c d e f g))
                 (even-step (1- n) (+ a 2) (- b 1) (+ c 2) (+ d 1) (logxor e 5) (- f 1) (+ g 2)))))
    (even-step n a b c d e f g)))

(row8 "ctl8/tail-call-8args-labels" 4000
  (ctl8-mutual8 200 s 1 2 3 4 5 6))

(declaim (notinline ctl8-key6))
(defun ctl8-key6 (&key (a 1) (b 2) (c 3) (d 4) (e 5) (f 6))
  (+ a (* 2 b) (* 3 c) (* 4 d) (* 5 e) (* 6 f)))

(row8 "ctl8/key-6params-call-loop" 40000
  (ctl8-key6 :f s :d (+ s 1) :b (+ s 2) :e (+ s 3) :a (+ s 4) :c (+ s 5)))

(row8 "ctl8/eval-if-arith-form" 500
  (let ((x (- s 32)) (y (+ s 17)))
    (eval `(if (> ,x 0) (+ ,x ,y) (- ,y ,x)))))

(row8 "ctl8/eval-cond-dispatch" 500
  (eval `(cond ((< ,s 16) (+ ,s 10))
               ((< ,s 32) (* ,s 2))
               ((< ,s 48) (- ,s 5))
               (t (+ ,s 100)))))

;;; ============================================================================
;;; 5. Bit-fields, U64/S64, Modular & Regalloc (bits8/)
;;; ============================================================================

(row8 "bits8/setf-ldb-pack-unpack" 2000
  (let ((w (+ #x123456 s)))
    (declare (type (unsigned-byte 32) w))
    (dotimes (i 128 w)
      (setf (ldb (byte 8 16) w) (logand #xff (+ i s)))
      (incf (ldb (byte 6 10) w))
      (setf (ldb (byte 8 0) w) (logxor (ldb (byte 8 0) w) (ldb (byte 8 16) w))))))

(row8 "bits8/mask-field-fixnum-loop" 2000
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 (logand #xffffff acc))
      (let ((w (+ (ash i 6) s)))
        (declare (type fixnum w))
        (setq acc (logand #xffffff (+ acc (mask-field (byte 12 4) w))))))))

(row8 "bits8/deposit-field-fixnum-loop" 2000
  (let ((acc (+ #x1000 s)))
    (declare (type fixnum acc))
    (dotimes (i 256 (logand #xffffff acc))
      (setq acc (logand #xffffff (deposit-field (ash (+ i s) 8) (byte 8 8) acc))))))

(row8 "bits8/ldb-test-fixnum-loop" 2000
  (let ((cnt 0))
    (declare (type fixnum cnt))
    (dotimes (i 256 cnt)
      (let ((w (+ (* i 7) s)))
        (declare (type fixnum w))
        (when (ldb-test (byte 4 4) w) (incf cnt))))))

(defparameter *bits8-u64*
  (let ((a (make-array 256 :element-type '(unsigned-byte 64))))
    (dotimes (i 256 a)
      (setf (aref a i) (logand #xffffffffffffffff (+ #x9e3779b97f4a7c15 (* i #xbf58476d1ce4e5b9)))))))

(row8 "bits8/u64-vec-xorshift-cmp" 1500
  (let ((a *bits8-u64*) (cnt 0) (acc 0))
    (declare (type (simple-array (unsigned-byte 64) (*)) a)
             (type fixnum cnt) (type (unsigned-byte 64) acc))
    (dotimes (i 256 (logand #xffffff (+ cnt acc)))
      (let* ((x (aref a i))
             (y (logand #xffffffffffffffff (logxor x (ash x -13))))
             (z (logand #xffffffffffffffff (logand y (aref a (logand (1+ i) 255))))))
        (declare (type (unsigned-byte 64) x y z))
        (when (< z x) (incf cnt))
        (setf (aref a i) (logand #xffffffffffffffff (+ x 1 s)))
        (setq acc (logand #xffffffffffffffff (logxor acc z)))))))

(defparameter *bits8-i8a*
  (let ((a (make-array 512 :element-type '(signed-byte 8))))
    (dotimes (i 512 a) (setf (aref a i) (- (mod (* i 17) 251) 125)))))
(defparameter *bits8-i8b*
  (let ((a (make-array 512 :element-type '(signed-byte 8))))
    (dotimes (i 512 a) (setf (aref a i) (- (mod (* i 29) 251) 125)))))

(row8 "bits8/i8-vec-quantized-dot" 1500
  (let ((a *bits8-i8a*) (b *bits8-i8b*) (acc 0))
    (declare (type (simple-array (signed-byte 8) (*)) a b) (type fixnum acc))
    (dotimes (i 512 (logand #xffffff acc))
      (let ((x (aref a i)) (y (aref b i)))
        (declare (type (signed-byte 8) x y))
        (incf acc (* x y))
        (setf (aref a i) (if (> x 120) -120 (+ x 1)))))))

(row8 "bits8/u64-integer-length-lognot" 1000
  (let ((a *bits8-u64*) (acc 0))
    (declare (type (simple-array (unsigned-byte 64) (*)) a) (type fixnum acc))
    (dotimes (i 256 (logand #xffffff acc))
      (let* ((x (aref a i))
             (nx (logand #xffffffffffffffff (lognot x))))
        (declare (type (unsigned-byte 64) x nx))
        (incf acc (+ (integer-length x) (integer-length nx)))))))

(defparameter *bits8-s64*
  (let ((a (make-array 256 :element-type '(signed-byte 64))))
    (dotimes (i 256 a) (setf (aref a i) (- (* i 1000000000003) 128000000000000)))))

(row8 "bits8/s64-accumulate-loop" 1500
  (let ((a *bits8-s64*) (acc 0))
    (declare (type (simple-array (signed-byte 64) (*)) a)
             (type (signed-byte 64) acc))
    (dotimes (i 256 (logand #xffffff acc))
      (let ((x (aref a i)))
        (declare (type (signed-byte 64) x))
        (setq acc (+ (ash acc -1) x s))))))

(row8 "bits8/multi-use-modular-prng" 2000
  (let ((x (logand #xffffffff (+ #x12345678 s))) (acc 0))
    (declare (type (unsigned-byte 32) x acc))
    (dotimes (i 256 (logand #xffffff acc))
      (let* ((t1 (logand #xffffffff (* x 2654435761)))
             (t2 (logand #xffffffff (logxor t1 (ash t1 -16))))
             (t3 (logand #xffffffff (+ t2 (ash t2 5)))))
        (declare (type (unsigned-byte 32) t1 t2 t3))
        (setq x (logand #xffffffff (+ t3 i))
              acc (logand #xffffffff (logxor acc x)))))))

(defparameter *bits8-divs* (coerce (loop for i from 1 to 64 collect (+ (* i 7) 3)) 'vector))

(row8 "bits8/fixnum-dynamic-floor-div" 2000
  (let ((divs *bits8-divs*) (acc 0))
    (declare (type simple-vector divs) (type fixnum acc))
    (dotimes (i 64 (logand #xffffff acc))
      (let ((a (the fixnum (- (* (+ i s) 10007) 500000)))
            (d (the fixnum (svref divs i))))
        (multiple-value-bind (q1 r1) (floor a d)
          (multiple-value-bind (q2 r2) (ceiling a d)
            (multiple-value-bind (q3 r3) (truncate a d)
              (multiple-value-bind (q4 r4) (round a d)
                (setq acc (logand #xffffff (+ acc q1 r1 q2 r2 q3 r3 q4 r4)))))))))))

(defun bits8-chacha (seed)
  (declare (type (unsigned-byte 32) seed) (optimize (speed 3) (safety 0)))
  (let ((x0 #x61707865) (x1 #x3320646e) (x2 #x79622d32) (x3 #x6b206574)
        (x4 (+ seed 1)) (x5 (+ seed 2)) (x6 (+ seed 3)) (x7 (+ seed 4))
        (x8 (+ seed 5)) (x9 (+ seed 6)) (x10 (+ seed 7)) (x11 (+ seed 8))
        (x12 (+ seed 9)) (x13 (+ seed 10)) (x14 (+ seed 11)) (x15 (+ seed 12)))
    (declare (type (unsigned-byte 32) x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15))
    (macrolet ((rotl32 (v n)
                 `(logand #xffffffff (logior (ash ,v ,n) (ash ,v ,(- n 32)))))
               (qr (a b c d)
                 `(progn
                    (setf ,a (logand #xffffffff (+ ,a ,b)) ,d (rotl32 (logxor ,d ,a) 16))
                    (setf ,c (logand #xffffffff (+ ,c ,d)) ,b (rotl32 (logxor ,b ,c) 12))
                    (setf ,a (logand #xffffffff (+ ,a ,b)) ,d (rotl32 (logxor ,d ,a) 8))
                    (setf ,c (logand #xffffffff (+ ,c ,d)) ,b (rotl32 (logxor ,b ,c) 7)))))
      (dotimes (r 20)
        (qr x0 x4 x8 x12) (qr x1 x5 x9 x13) (qr x2 x6 x10 x14) (qr x3 x7 x11 x15)
        (qr x0 x5 x10 x15) (qr x1 x6 x11 x12) (qr x2 x7 x8 x13) (qr x3 x4 x9 x14)))
    (logand #xffffff (logxor x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15))))

(row8 "bits8/regalloc-chacha-16vars" 6000 (bits8-chacha s))

(declaim (notinline bits8-mix-fn))
(defun bits8-mix-fn (a b) (declare (type fixnum a b)) (logand #xffffff (+ (* a 3) b 7)))

(defparameter *bits8-v1* (coerce (loop for i below 64 collect (+ i 1)) 'vector))
(defparameter *bits8-v2* (coerce (loop for i below 64 collect (+ i 2)) 'vector))
(defparameter *bits8-v3* (coerce (loop for i below 64 collect (+ i 3)) 'vector))
(defparameter *bits8-v4* (coerce (loop for i below 64 collect (+ i 4)) 'vector))
(defparameter *bits8-v5* (coerce (loop for i below 64 collect (+ i 5)) 'vector))

(defun bits8-across-calls (v1 v2 v3 v4 v5 seed)
  (declare (type simple-vector v1 v2 v3 v4 v5) (type fixnum seed))
  (let ((a1 seed) (a2 (+ seed 1)) (a3 (+ seed 2)) (a4 (+ seed 3)) (a5 (+ seed 4)))
    (declare (type fixnum a1 a2 a3 a4 a5))
    (dotimes (i 64 (logand #xffffff (+ a1 a2 a3 a4 a5)))
      (let ((m (the fixnum (bits8-mix-fn i a1))))
        (setq a1 (logand #xffffff (+ a1 m (the fixnum (svref v1 i))))
              a2 (logand #xffffff (+ a2 m (the fixnum (svref v2 i))))
              a3 (logand #xffffff (+ a3 m (the fixnum (svref v3 i))))
              a4 (logand #xffffff (+ a4 m (the fixnum (svref v4 i))))
              a5 (logand #xffffff (+ a5 m (the fixnum (svref v5 i)))))))))

(row8 "bits8/regalloc-across-call-vars" 4000
  (bits8-across-calls *bits8-v1* *bits8-v2* *bits8-v3* *bits8-v4* *bits8-v5* s))

;;; ============================================================================
;;; 6. Floats, Transcendentals, Float-Parts, Random (float8/)
;;; ============================================================================

(defparameter *f8-d-unit*
  (let ((v (make-array 128 :element-type 'double-float)))
    (dotimes (i 128 v) (setf (aref v i) (- (* 0.014d0 i) 0.89d0)))))
(defparameter *f8-d-pos*
  (let ((v (make-array 128 :element-type 'double-float)))
    (dotimes (i 128 v) (setf (aref v i) (+ 1.25d0 (* 0.05d0 i))))))
(defparameter *f8-d-huge*
  (let ((v (make-array 128 :element-type 'double-float)))
    (dotimes (i 128 v) (setf (aref v i) (* (if (evenp i) 1d0 -1d0) (+ 1.5d25 (* 1.3d23 i)))))))
(defparameter *f8-s-unit*
  (let ((v (make-array 128 :element-type 'single-float)))
    (dotimes (i 128 v) (setf (aref v i) (- (* 0.014f0 i) 0.89f0)))))
(defparameter *f8-s-pos*
  (let ((v (make-array 128 :element-type 'single-float)))
    (dotimes (i 128 v) (setf (aref v i) (+ 1.25f0 (* 0.05f0 i))))))

(row8 "float8/f64-ffloor-fround-1arg" 1500
  (let ((v *f8-d-pos*) (acc 0d0))
    (declare (type (simple-array double-float (*)) v) (type double-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((x (+ (aref v i) (* 0.01d0 s))))
        (incf acc (+ (ffloor x) (fround x) (ftruncate x) (fceiling x)))))))

(row8 "float8/f64-ffloor-huge" 1500
  (let ((v *f8-d-huge*) (acc 0d0))
    (declare (type (simple-array double-float (*)) v) (type double-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((x (aref v i)))
        (incf acc (* 1d-25 (+ (ffloor x) (fround x) (ftruncate x) (fceiling x))))))))

(row8 "float8/f64-ceiling-and-2arg-floor" 1500
  (let ((v *f8-d-pos*) (acc 0))
    (declare (type (simple-array double-float (*)) v) (type fixnum acc))
    (dotimes (i 128 (logand #xffffff acc))
      (let ((x (+ (aref v i) 0.015625d0 (* 0.03125d0 (logand s 7)))))
        (incf acc (+ (ceiling x) (floor x 3.0d0)))))))

(row8 "float8/f64-tan-acos-asin" 1000
  (let ((v *f8-d-unit*) (acc 0d0))
    (declare (type (simple-array double-float (*)) v) (type double-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((x (aref v i)))
        (incf acc (+ (tan x) (asin x) (acos x)))))))

(row8 "float8/f64-sinh-cosh-tanh" 1000
  (let ((v *f8-d-unit*) (acc 0d0))
    (declare (type (simple-array double-float (*)) v) (type double-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((x (aref v i)))
        (incf acc (+ (sinh x) (cosh x) (tanh x)))))))

(row8 "float8/f64-acosh-atanh" 1000
  (let ((vp *f8-d-pos*) (vu *f8-d-unit*) (acc 0d0))
    (declare (type (simple-array double-float (*)) vp vu) (type double-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (incf acc (+ (acosh (aref vp i)) (atanh (aref vu i)))))))

(row8 "float8/f64-unbounded-exp-log" 1500
  (let ((v *f8-d-pos*) (acc 0d0))
    (declare (type (simple-array double-float (*)) v) (type double-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((x (aref v i)))
        (incf acc (+ (exp x) (log x)))))))

(defparameter *f8-bases* (vector 2.0d0 10.0d0 3.0d0 5.0d0))
(row8 "float8/f64-log-runtime-base" 1500
  (let ((v *f8-d-pos*) (b (the double-float (svref *f8-bases* (logand s 3)))) (acc 0d0))
    (declare (type (simple-array double-float (*)) v) (type double-float b acc))
    (dotimes (i 128 (fdigest8 acc))
      (incf acc (log (aref v i) b)))))

(row8 "float8/f32-abs-atan2-ftrunc" 1500
  (let ((v *f8-s-unit*) (vp *f8-s-pos*) (acc 0f0))
    (declare (type (simple-array single-float (*)) v vp) (type single-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((x (aref v i)) (y (aref vp i)))
        (incf acc (+ (abs x) (atan y x) (ftruncate y)))))))

(row8 "float8/f32-transcendentals" 1000
  (let ((vp *f8-s-pos*) (vu *f8-s-unit*) (acc 0f0))
    (declare (type (simple-array single-float (*)) vp vu) (type single-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((x (aref vp i)) (u (aref vu i)))
        (incf acc (+ (exp u) (log x) (tan u) (tanh u)))))))

(row8 "float8/f32-scale-and-decode" 2000
  (let ((v *f8-s-pos*) (acc 0d0))
    (declare (type (simple-array single-float (*)) v) (type double-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((x (scale-float (aref v i) (- (logand s 7) 3))))
        (multiple-value-bind (m e sign) (decode-float x)
          (incf acc (+ (float m 1d0) (float e 1d0) (float sign 1d0))))))))

(row8 "float8/f64-scale-large-k" 40000
  (let* ((a (scale-float (+ 1.25d250 (* 1d248 s)) -1050))
         (b (scale-float a 1050)))
    (fdigest8 (* b 1d-250))))

(row8 "float8/f32-rationalize-precision" 4000
  (let ((v *f8-s-pos*) (acc 0))
    (declare (type (simple-array single-float (*)) v))
    (dotimes (i 32 (logand #xffffff acc))
      (let* ((x (aref v (logand (+ i s) 127)))
             (r (rationalize x)))
        (incf acc (+ (float-precision x) (logand #xffff (numerator r)) (logand #xffff (denominator r))))))))

(defparameter *f8-sub-n* (pool8 (lambda (i) (dense8 2048 (+ 101 i)))))
(defparameter *f8-sub-d* (pool8 (lambda (i) (ash (dense8 2048 (+ 307 i)) 1045))))

(row8 "float8/ratio-subnormal-to-float" 400
  (let ((f (float (/ (aref *f8-sub-n* s) (aref *f8-sub-d* s)) 1d0)))
    (logand #xffffff (round (scale-float f 1074)))))

(defparameter *f8-rng* (make-random-state t))

(row8 "float8/random-single-float-loop" 2000
  (let ((st *f8-rng*) (ok 0) (acc 0f0))
    (declare (type single-float acc))
    (dotimes (i 128 (+ ok (if (>= acc 0f0) 1 0)))
      (let ((r (random 1.0f0 st)))
        (declare (type single-float r))
        (incf acc r)
        (when (and (<= 0.0f0 r) (< r 1.0f0)) (incf ok))))))

(row8 "float8/random-dynamic-fixnum" 2000
  (let ((st *f8-rng*) (ok 0) (acc 0))
    (declare (type fixnum ok acc))
    (dotimes (i 128 (+ ok (if (>= acc 0) 1 0)))
      (let* ((lim (+ 100 i s))
             (r (random lim st)))
        (declare (type fixnum lim r))
        (setq acc (logand #xffffff (+ acc r)))
        (when (and (<= 0 r) (< r lim)) (incf ok))))))

;;; ============================================================================
;;; 7. Complex Numbers (complex8/)
;;; ============================================================================

(defparameter *c8-c128*
  (let ((v (make-array 128 :element-type '(complex double-float))))
    (dotimes (i 128 v)
      (setf (aref v i) (complex (+ 1.1d0 (* 0.01d0 i)) (+ 0.0001d0 (* 0.007d0 i)))))))
(defparameter *c8-c64-a*
  (let ((v (make-array 128 :element-type '(complex single-float))))
    (dotimes (i 128 v)
      (setf (aref v i) (complex (+ 0.5f0 (* 0.005f0 i)) (- (* 0.007f0 i) 0.4f0))))))
(defparameter *c8-c64-b*
  (let ((v (make-array 128 :element-type '(complex single-float))))
    (dotimes (i 128 v)
      (setf (aref v i) (complex (- 1.2f0 (* 0.004f0 i)) (+ 0.2f0 (* 0.003f0 i)))))))

(row8 "complex8/real-div-complex-f64" 1500
  (let ((v *c8-c128*) (acc 0d0))
    (declare (type (simple-array (complex double-float) (*)) v) (type double-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((q (/ 1.0d0 (aref v i))))
        (incf acc (+ (realpart q) (imagpart q)))))))

(row8 "complex8/c64-vec-butterfly" 1500
  (let ((a *c8-c64-a*) (b *c8-c64-b*) (acc (complex 0f0 0f0)))
    (declare (type (simple-array (complex single-float) (*)) a b)
             (type (complex single-float) acc))
    (dotimes (i 128 (fdigest8 (+ (realpart acc) (imagpart acc))))
      (let* ((u (aref a i)) (w (aref b i)) (p (* u w)))
        (setq acc (+ acc (- u p) (+ w p)))))))

(row8 "complex8/c64-vec-div-abs" 1500
  (let ((a *c8-c64-a*) (b *c8-c64-b*) (acc 0f0))
    (declare (type (simple-array (complex single-float) (*)) a b) (type single-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let ((q (/ (aref a i) (aref b i))))
        (incf acc (+ (abs q) (realpart (conjugate q))))))))

(row8 "complex8/c64-transcendentals" 250
  (let ((a *c8-c64-a*) (acc 0f0))
    (declare (type (simple-array (complex single-float) (*)) a) (type single-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let* ((z (aref a i))
             (r (+ (sqrt z) (exp z) (sin z))))
        (incf acc (+ (realpart r) (imagpart r)))))))

(row8 "complex8/c128-tan-tanh-sinh" 200
  (let ((v *c8-c128*) (acc 0d0))
    (declare (type (simple-array (complex double-float) (*)) v) (type double-float acc))
    (dotimes (i 64 (fdigest8 acc))
      (let* ((z (aref v i))
             (r (+ (tan z) (tanh z) (sinh z) (cosh z))))
        (incf acc (+ (realpart r) (imagpart r)))))))

(row8 "complex8/c128-asin-acos-acosh" 150
  (let ((v *c8-c128*) (acc 0d0))
    (declare (type (simple-array (complex double-float) (*)) v) (type double-float acc))
    (dotimes (i 64 (fdigest8 acc))
      (let* ((z (aref v i))
             (r (+ (asin z) (acos z) (acosh z) (atanh (/ z 3.0d0)))))
        (incf acc (+ (realpart r) (imagpart r)))))))

(row8 "complex8/c128-signum-phase" 1500
  (let ((v *c8-c128*) (acc 0d0))
    (declare (type (simple-array (complex double-float) (*)) v) (type double-float acc))
    (dotimes (i 128 (fdigest8 acc))
      (let* ((z (aref v i))
             (sg (signum z)))
        (incf acc (+ (realpart sg) (imagpart sg) (phase z)))))))

(defparameter *c8-crat-a*
  (pool8 (lambda (i) (complex (/ (+ 11 (* i 7)) (+ 17 (* i 3))) (/ (+ 13 (* i 5)) (+ 19 (* i 2)))))))
(defparameter *c8-crat-b*
  (pool8 (lambda (i) (complex (/ (+ 23 (* i 3)) (+ 29 (* i 5))) (/ (+ 31 (* i 2)) (+ 37 (* i 7)))))))

(row8 "complex8/complex-rational-mul" 4000
  (let ((p (* (aref *c8-crat-a* s) (aref *c8-crat-b* (logxor s 17)))))
    (logxor (fold8 (numerator (realpart p))) (fold8 (denominator (imagpart p))))))

(row8 "complex8/complex-rational-expt-25" 500
  (let ((p (expt (aref *c8-crat-a* (logand s 7)) 25)))
    (logxor (fold8 (numerator (realpart p))) (fold8 (denominator (realpart p))))))

(defparameter *c8-cbig-a* (pool8 (lambda (i) (complex (dense8 4096 (+ 11 i)) (dense8 4096 (+ 77 i))))))
(defparameter *c8-cbig-b* (pool8 (lambda (i) (complex (dense8 4096 (+ 133 i)) (dense8 4096 (+ 211 i))))))

(row8 "complex8/complex-bignum-mul" 200
  (let ((p (* (aref *c8-cbig-a* s) (aref *c8-cbig-b* (logxor s 9)))))
    (logxor (fold8 (realpart p)) (fold8 (imagpart p)))))

;;; ============================================================================
;;; 8. Bignums, Ratios, Giant Ops, Bignum Bit-Ops, Bignum Random (big8/)
;;; ============================================================================

(defparameter *b8-4k* (pool8 (lambda (i) (dense8 4096 (+ 41 i)))))
(defparameter *b8-8k* (pool8 (lambda (i) (dense8 8192 (+ 83 i)))))
(defparameter *b8-16k* (pool8 (lambda (i) (dense8 16384 (+ 127 i)))))
(defvar *b8-60k-cache* nil)
(defun b8-60k () (or *b8-60k-cache* (setq *b8-60k-cache* (pool8 (lambda (i) (dense8 60000 (+ 251 i)))))))
(defvar *b8-100k-cache* nil)
(defun b8-100k () (or *b8-100k-cache* (setq *b8-100k-cache* (pool8 (lambda (i) (dense8 100000 (+ 311 i)))))))
(defvar *b8-200k-cache* nil)
(defun b8-200k () (or *b8-200k-cache* (setq *b8-200k-cache* (pool8 (lambda (i) (dense8 200000 (+ 401 i)))))))
(defvar *b8-250k-cache* nil)
(defun b8-250k () (or *b8-250k-cache* (setq *b8-250k-cache* (pool8 (lambda (i) (dense8 250000 (+ 503 i)))))))
(defparameter *b8-small* (pool8 (lambda (i) (dense8 128 (+ 613 i)))))
(defparameter *b8-rat4k*
  (pool8 (lambda (i) (/ (aref *b8-4k* i) (1+ (aref *b8-4k* (logxor i 13)))))))

(row8 "big8/expt-2-50k" 400
  (let ((n (+ 40000 s)))
    (logxor (fold8 (expt 2 n)) (fold8 (expt -2 n)))))

(row8 "big8/expt-10-16k" 15
  (fold8 (expt 10 (+ 12000 (* 32 s)))))

(row8 "big8/logand-huge-dynamic-mask" 20000
  (let ((mask (+ 255 (* 17 s))))
    (logand (aref (b8-100k) s) mask)))

(row8 "big8/logtest-huge-bignums" 4000
  (+ (if (logtest (aref (b8-100k) s) (aref (b8-100k) (logxor s 7))) 1 0)
     (if (logtest (- (aref (b8-100k) s)) (+ 1023 s)) 2 0)))

(defparameter *b8-lim2k* (dense8 2048 999))
(row8 "big8/random-bignum-2048b" 600
  (let ((r (random *b8-lim2k* *f8-rng*)))
    (if (and (<= 0 r) (< r *b8-lim2k*)) 1 0)))

(row8 "big8/dpb-4k-bignum" 2000
  (fold8 (dpb (aref *b8-4k* s) (byte 3000 (+ 200 s)) (aref *b8-8k* s))))

(row8 "big8/deposit-field-4k-bignum" 2000
  (fold8 (deposit-field (aref *b8-8k* (logxor s 5)) (byte 3000 (+ 200 s)) (aref *b8-8k* s))))

(row8 "big8/mask-field-4k-bignum" 2000
  (fold8 (mask-field (byte 3000 (+ 200 s)) (aref *b8-8k* s))))

(row8 "big8/ldb-negative-4k-bignum" 2000
  (fold8 (ldb (byte 3000 0) (- (aref *b8-8k* s)))))

(row8 "big8/mul-unbalanced-250k-100k" 4
  (fold8 (* (aref (b8-250k) s) (aref (b8-100k) (logxor s 11)))))

(row8 "big8/square-250k-bignum" 4
  (let ((a (aref (b8-250k) s))) (fold8 (* a a))))

(row8 "big8/div-200k-by-100k" 4
  (multiple-value-bind (q r) (truncate (aref (b8-200k) s) (aref (b8-100k) (logxor s 9)))
    (logxor (fold8 q) (fold8 r))))

(row8 "big8/isqrt-16k-cliff" 60
  (fold8 (isqrt (aref *b8-16k* s))))

(row8 "big8/isqrt-250k-giant" 4
  (fold8 (isqrt (aref (b8-250k) s))))

(row8 "big8/gcd-8k-lehmer-cliff" 60
  (fold8 (gcd (aref *b8-8k* s) (aref *b8-8k* (logxor s 19)))))

(row8 "big8/gcd-100k-giant" 2
  (fold8 (gcd (aref (b8-100k) s) (aref (b8-100k) (logxor s 19)))))

(row8 "big8/ratio-eq-and-float-cmp" 5000
  (let ((r1 (aref *b8-rat4k* s))
        (r2 (aref *b8-rat4k* (logxor s 1))))
    (+ (if (= r1 r1) 1 0)
       (if (= r1 r2) 2 0)
       (if (< 1.0d-200 r1) 4 0)
       (if (< 1.0d200 (aref *b8-4k* s)) 8 0))))

(row8 "big8/bignum-rem-ceiling-logxor" 400
  (let ((a60 (aref (b8-60k) s)) (b60 (aref (b8-60k) (logxor s 5)))
        (a4 (aref *b8-4k* s)) (b4 (aref *b8-4k* (logxor s 3))))
    (logxor (fold8 (rem a60 (aref *b8-small* s)))
            (fold8 (ceiling (- a4) b4))
            (fold8 (logxor a60 b60))
            (if (logbitp (+ 4000 s) (- (ash a4 4000))) 1 0))))

;;; ============================================================================
;;; 9. Hash Tables & SXHASH (hash8/)
;;; ============================================================================

(defstruct h8-pt (x 0 :type fixnum) (y 0 :type fixnum))
(defparameter *h8-pts* (coerce (loop for i below 600 collect (make-h8-pt :x i :y (* i 3))) 'vector))
(defparameter *h8-ufloats* (coerce (loop for i from 1 to 600 collect (/ (float i 1d0) 1000d0)) 'vector))
(defparameter *h8-uratios* (coerce (loop for i from 1 to 600 collect (/ i 1009)) 'vector))
(defparameter *h8-bvs*
  (coerce (loop for i below 600 collect
                (let ((bv (make-array 128 :element-type 'bit :initial-element 0)))
                  (dotimes (b 12) (setf (sbit bv (+ 40 b)) (ldb (byte 1 b) i)))
                  bv))
          'vector))
(defparameter *h8-vecs*
  (coerce (loop for i below 600 collect
                (let ((v (make-array 16 :initial-element 0)))
                  (setf (svref v 10) i (svref v 15) (* i 7))
                  v))
          'vector))
(defparameter *h8-wstrs*
  (coerce (loop for i below 512 collect
                (let ((str (make-string 16 :element-type 'character :initial-element (code-char #x03B1))))
                  (setf (char str 0) (code-char (+ #x03B1 (mod i 24)))
                        (char str 1) (code-char (+ 65 (mod (ash i -4) 26)))
                        (char str 2) (code-char (+ 48 (mod i 10))))
                  str))
          'vector))

(row8 "hash8/equalp-defstruct-keys" 20
  (let ((ht (make-hash-table :test 'equalp)) (pts *h8-pts*) (acc 0))
    (dotimes (i 600) (setf (gethash (svref pts i) ht) i))
    (dotimes (i 600 acc) (incf acc (the fixnum (gethash (svref pts i) ht 0))))))

(row8 "hash8/equalp-unit-floats" 20
  (let ((ht (make-hash-table :test 'equalp)) (fs *h8-ufloats*) (acc 0))
    (dotimes (i 600) (setf (gethash (svref fs i) ht) i))
    (dotimes (i 600 acc) (incf acc (the fixnum (gethash (svref fs i) ht 0))))))

(row8 "hash8/equalp-unit-ratios" 20
  (let ((ht (make-hash-table :test 'equalp)) (rs *h8-uratios*) (acc 0))
    (dotimes (i 600) (setf (gethash (svref rs i) ht) i))
    (dotimes (i 600 acc) (incf acc (the fixnum (gethash (svref rs i) ht 0))))))

(row8 "hash8/equal-bitvec-shared-prefix" 20
  (let ((ht (make-hash-table :test 'equal)) (bvs *h8-bvs*) (acc 0))
    (dotimes (i 600) (setf (gethash (svref bvs i) ht) i))
    (dotimes (i 600 acc) (incf acc (the fixnum (gethash (svref bvs i) ht 0))))))

(row8 "hash8/equalp-vec-shared-head" 20
  (let ((ht (make-hash-table :test 'equalp)) (vs *h8-vecs*) (acc 0))
    (dotimes (i 600) (setf (gethash (svref vs i) ht) i))
    (dotimes (i 600 acc) (incf acc (the fixnum (gethash (svref vs i) ht 0))))))

(row8 "hash8/tombstone-sliding-window" 30
  (let ((ht (make-hash-table :test 'eql :size 512)) (acc 0))
    (dotimes (i 512) (setf (gethash i ht) i))
    (dotimes (i 4000 acc)
      (remhash i ht)
      (setf (gethash (+ i 512) ht) i)
      (incf acc (the fixnum (gethash (+ i 100000) ht 1))))))

(row8 "hash8/eql-double-and-ratio-keys" 40
  (let ((ht (make-hash-table :test 'eql)) (fs *h8-ufloats*) (rs *h8-uratios*) (acc 0))
    (dotimes (i 300)
      (setf (gethash (svref fs i) ht) i
            (gethash (svref rs i) ht) (+ i 1)))
    (dotimes (i 300 acc)
      (incf acc (+ (the fixnum (gethash (svref fs i) ht 0))
                   (the fixnum (gethash (svref rs i) ht 0)))))))

(row8 "hash8/equalp-wide-string-keys" 40
  (let ((ht (make-hash-table :test 'equalp)) (ws *h8-wstrs*) (acc 0))
    (dotimes (i 512) (setf (gethash (svref ws i) ht) i))
    (dotimes (i 512 acc) (incf acc (the fixnum (gethash (svref ws i) ht 0))))))

(row8 "hash8/sparse-iterator-and-clrhash" 80
  (let ((ht (make-hash-table :test 'eql :size 4096)) (acc 0))
    (dotimes (i 2048) (setf (gethash i ht) i))
    (dotimes (i 2000) (remhash i ht))
    (with-hash-table-iterator (next ht)
      (loop (multiple-value-bind (more k v) (next)
              (declare (ignore k))
              (unless more (return))
              (incf acc (the fixnum v)))))
    (clrhash ht)
    (+ acc (hash-table-count ht))))

;;; ============================================================================
;;; 10. Sequences, Sorting, Lists, Sets (seq8/)
;;; ============================================================================

(defparameter *q8-nums* (coerce (loop for i below 600 collect (mod (* i 17) 300)) 'vector))
(defparameter *q8-strs* (coerce (loop for i below 400 collect (format nil "Item_~A" (mod (* i 13) 200))) 'vector))
(defparameter *q8-alist1* (loop for i below 400 collect (cons (mod (* i 7) 500) i)))
(defparameter *q8-alist2* (loop for i below 500 collect (cons i (* i 2))))
(defparameter *q8-lvec1* (loop for i below 400 collect (vector (mod (* i 3) 450) (mod i 5))))
(defparameter *q8-lvec2* (loop for i below 400 collect (vector (mod (* i 5) 450) (mod i 5))))
(defparameter *q8-slist1* (loop for i below 400 collect (format nil "k~D" (mod (* i 7) 500))))
(defparameter *q8-slist2* (loop for i below 400 collect (format nil "k~D" (mod (* i 11) 500))))

(row8 "seq8/remove-dup-numeric-eq" 40
  (length (remove-duplicates *q8-nums* :test #'=)))

(row8 "seq8/delete-dup-string-equal" 40
  (length (delete-duplicates (copy-seq *q8-strs*) :test #'string-equal)))

(row8 "seq8/subsetp-with-key" 40
  (if (subsetp *q8-alist1* *q8-alist2* :key #'car) 1 0))

(row8 "seq8/set-xor-equalp" 25
  (length (set-exclusive-or *q8-lvec1* *q8-lvec2* :test #'equalp)))

(row8 "seq8/intersection-string-eq" 40
  (length (intersection *q8-slist1* *q8-slist2* :test #'string=)))

(defparameter *q8-u32*
  (let ((v (make-array 1024 :element-type '(unsigned-byte 32))) (x 12345))
    (dotimes (i 1024 v) (setq x (lcg8 x)) (setf (aref v i) x))))
(defparameter *q8-f32*
  (let ((v (make-array 1024 :element-type 'single-float)) (x 23456))
    (dotimes (i 1024 v) (setq x (lcg8 x)) (setf (aref v i) (float x 1f0)))))
(defparameter *q8-f64*
  (let ((v (make-array 1024 :element-type 'double-float)) (x 34567))
    (dotimes (i 1024 v) (setq x (lcg8 x)) (setf (aref v i) (float x 1d0)))))
(defparameter *q8-str1k*
  (let ((v (make-string 1024 :element-type 'base-char)) (x 45678))
    (dotimes (i 1024 v) (setq x (lcg8 x)) (setf (char v i) (code-char (+ 33 (mod x 90)))))))

(row8 "seq8/sort-u32-and-f32-vec" 60
  (let ((a (sort (copy-seq *q8-u32*) #'<))
        (b (sort (copy-seq *q8-f32*) #'<)))
    (+ (aref a (logand s 63)) (truncate (aref b (logand s 63))))))

(row8 "seq8/sort-long-string-and-f64-gt" 60
  (let ((a (sort (copy-seq *q8-str1k*) #'char<))
        (b (sort (copy-seq *q8-f64*) #'>)))
    (+ (char-code (char a (logand s 63))) (truncate (aref b (logand s 63))))))

(defparameter *q8-list1k* (loop for i below 1000 collect i))
(defparameter *q8-vec1k* (coerce (loop for i below 1000 collect (mod i 5)) 'vector))

(row8 "seq8/delete-if-list-and-vec" 400
  (let ((l (delete-if #'evenp (copy-list *q8-list1k*)))
        (v (delete 0 (copy-seq *q8-vec1k*))))
    (+ (length l) (length v))))

(defparameter *q8-l500a* (loop for i below 500 collect i))
(defparameter *q8-l500b* (loop for i below 500 collect (* i 2)))

(row8 "seq8/mapl-maplist-mapcan" 200
  (let ((acc 0))
    (mapl (lambda (tail) (incf acc (the fixnum (car tail)))) *q8-l500a*)
    (let ((ml (maplist (lambda (a b) (+ (the fixnum (car a)) (the fixnum (car b))))
                       *q8-l500a* *q8-l500b*))
          (mc (mapcan (lambda (x) (list x (1+ x))) *q8-l500a*)))
      (logand #xffffff (+ acc (car ml) (length mc))))))

(defparameter *q8-v256a* (coerce (loop for i below 256 collect i) 'vector))
(defparameter *q8-v256b* (coerce (loop for i below 256 collect (+ i 1)) 'vector))
(defparameter *q8-v256c* (coerce (loop for i below 256 collect (+ i 2)) 'vector))
(defparameter *q8-d256a* (make-array 256 :element-type 'double-float :initial-element 1.5d0))
(defparameter *q8-d256b* (make-array 256 :element-type 'double-float :initial-element 2.5d0))

(row8 "seq8/map-3seq-and-typed-f64" 500
  (let ((r1 (map 'vector #'+ *q8-v256a* *q8-v256b* *q8-v256c*))
        (r2 (map '(simple-array double-float (*)) #'+ *q8-d256a* *q8-d256b*)))
    (+ (aref r1 (logand s 63)) (truncate (aref r2 (logand s 63))))))

(defparameter *q8-long5k* (loop for i below 5000 collect i))

(row8 "seq8/find-early-long-list" 4000
  (+ (or (find (logand s 7) *q8-long5k*) 0)
     (or (position-if #'evenp *q8-long5k*) 0)))

(row8 "seq8/reduce-f64-and-from-end" 1000
  (+ (truncate (reduce #'+ *q8-d256a*))
     (logand #xffffff (reduce #'- *q8-v256a* :from-end t :initial-value s))))

(defparameter *q8-sv4k* (make-array 4096 :initial-element 0))
(defparameter *q8-u32-4k* (make-array 4096 :element-type '(unsigned-byte 32) :initial-element 0))
(defparameter *q8-f32-4k* (make-array 4096 :element-type 'single-float :initial-element 0f0))

(row8 "seq8/fill-sv-u32-f32" 600
  (fill *q8-sv4k* s)
  (fill *q8-u32-4k* (+ s 42))
  (fill *q8-f32-4k* (float s 1f0))
  (+ (svref *q8-sv4k* 10) (aref *q8-u32-4k* 10) (truncate (aref *q8-f32-4k* 10))))

(defparameter *q8-bstr4k*
  (let ((str (make-string 4096 :element-type 'base-char :initial-element #\a)))
    (dotimes (i 4096 str) (when (zerop (mod i 7)) (setf (char str i) #\Space)))))

(row8 "seq8/substitute-base-string" 400
  (sdigest8 (substitute #\_ #\Space *q8-bstr4k*)))

(defun q8-make-tree (depth seed)
  (if (<= depth 0) seed
      (cons (q8-make-tree (1- depth) (+ seed 1))
            (q8-make-tree (1- depth) (+ seed 2)))))
(defparameter *q8-tree1* (q8-make-tree 9 1))
(defparameter *q8-tree2* (q8-make-tree 9 1))
(defparameter *q8-salist* '((2 . 20) (4 . 40) (6 . 60) (8 . 80) (10 . 100)))

(row8 "seq8/tree-equal-test-and-nsublis" 400
  (let ((eqp (if (tree-equal *q8-tree1* *q8-tree2* :test #'=) 1 0))
        (tr (nsublis *q8-salist* (copy-tree *q8-tree1*))))
    (+ eqp (do ((x tr (car x))) ((atom x) x)))))

;;; ============================================================================
;;; 11. Arrays, Strings, Characters, Packages (arr8/)
;;; ============================================================================

(defparameter *a8-3d* (make-array '(16 16 16) :element-type 'double-float :initial-element 1.0d0))

(defun a8-3d-stencil (g seed)
  (declare (type (simple-array double-float (* * *)) g) (type fixnum seed))
  (let ((acc 0d0) (bias (* 0.001d0 seed)))
    (declare (type double-float acc bias))
    (dotimes (i 14 (fdigest8 acc))
      (dotimes (j 14)
        (dotimes (k 14)
          (let ((v (* 0.25d0 (+ (aref g (1+ i) (1+ j) (1+ k))
                                (aref g i (1+ j) (1+ k))
                                (aref g (1+ i) j (1+ k))
                                (aref g (1+ i) (1+ j) k)
                                bias))))
            (setf (aref g (1+ i) (1+ j) (1+ k)) v)
            (incf acc v)))))))

(row8 "arr8/aref-3d-f64-stencil" 200 (a8-3d-stencil *a8-3d* s))

(defparameter *a8-base-f64* (make-array 512 :element-type 'double-float :initial-element 1.25d0))
(defparameter *a8-disp-f64* (make-array 256 :element-type 'double-float :displaced-to *a8-base-f64* :displaced-index-offset 64))

(defun a8-sum-nonsimple (a)
  (declare (type (array double-float (*)) a))
  (let ((acc 0d0))
    (declare (type double-float acc))
    (dotimes (i (length a) (fdigest8 acc))
      (incf acc (aref a i)))))

(row8 "arr8/aref-non-simple-f64" 4000 (a8-sum-nonsimple *a8-disp-f64*))

(row8 "arr8/vpe-f32-and-s16" 400
  (let ((vf (make-array 16 :element-type 'single-float :adjustable t :fill-pointer 0))
        (vs (make-array 16 :element-type '(signed-byte 16) :adjustable t :fill-pointer 0)))
    (dotimes (i 512)
      (vector-push-extend (float (+ i s) 1f0) vf)
      (vector-push-extend (- i 256) vs))
    (+ (truncate (aref vf 511)) (aref vs 511))))

(defparameter *a8-u8a* (make-array 2048 :element-type '(unsigned-byte 8) :initial-element 7))
(defparameter *a8-u8b* (make-array 2048 :element-type '(unsigned-byte 8) :initial-element 7))
(defparameter *a8-f32a* (make-array 1024 :element-type 'single-float :initial-element 3.5f0))
(defparameter *a8-f32b* (make-array 1024 :element-type 'single-float :initial-element 3.5f0))
(defparameter *a8-m2a* (make-array '(16 16) :initial-element 9))
(defparameter *a8-m2b* (make-array '(16 16) :initial-element 9))
(defparameter *a8-ht1* (let ((h (make-hash-table))) (dotimes (i 200 h) (setf (gethash i h) i))))
(defparameter *a8-ht2* (let ((h (make-hash-table))) (dotimes (i 200 h) (setf (gethash i h) (if (zerop i) 999 i)))))

(row8 "arr8/equalp-typed-vectors-and-ht" 600
  (+ (if (equalp *a8-u8a* *a8-u8b*) 1 0)
     (if (equalp *a8-f32a* *a8-f32b*) 2 0)
     (if (equalp *a8-m2a* *a8-m2b*) 4 0)
     (if (equalp *a8-ht1* *a8-ht2*) 8 0)))

(defparameter *a8-bbase1* (make-array 4096 :element-type 'bit :initial-element 1))
(defparameter *a8-bbase2* (make-array 4096 :element-type 'bit :initial-element 0))
(defparameter *a8-bbase3* (make-array 4096 :element-type 'bit :initial-element 0))
(dotimes (i 4096) (setf (sbit *a8-bbase2* i) (logand i 1)))
(defparameter *a8-bdisp1* (make-array 2048 :element-type 'bit :displaced-to *a8-bbase1* :displaced-index-offset 19))
(defparameter *a8-bdisp2* (make-array 2048 :element-type 'bit :displaced-to *a8-bbase2* :displaced-index-offset 37))
(defparameter *a8-bdisp3* (make-array 2048 :element-type 'bit :displaced-to *a8-bbase3* :displaced-index-offset 53))
(defparameter *a8-b2d* (make-array '(32 32) :element-type 'bit :initial-element 0))

(row8 "arr8/bitop-displaced-and-2d-bit" 400
  (bit-xor *a8-bdisp1* *a8-bdisp2* *a8-bdisp3*)
  (let ((acc (bit *a8-bdisp3* (logand s 63))))
    (dotimes (i 16 acc)
      (dotimes (j 16)
        (setf (bit *a8-b2d* i j) (logand (+ i j s) 1))
        (incf acc (bit *a8-b2d* i j))))))

(defparameter *a8-hay*
  (let ((str (make-string 2048 :element-type 'base-char :initial-element #\a)))
    (replace str "needle" :start1 1900)
    str))
(defparameter *a8-s1* (make-string 2048 :element-type 'base-char :initial-element #\x))
(defparameter *a8-s2* (let ((c (copy-seq *a8-s1*))) (setf (char c 1950) #\y) c))
(defparameter *a8-bv1* (make-array 2048 :element-type 'bit :initial-element 0))
(defparameter *a8-bv2* (let ((c (copy-seq *a8-bv1*))) (setf (sbit c 1950) 1) c))

(row8 "arr8/search-char-eq-and-mismatch" 1500
  (+ (or (search "needle" *a8-hay* :test #'char=) 0)
     (or (mismatch *a8-s1* *a8-s2*) 0)
     (or (mismatch *a8-bv1* *a8-bv2*) 0)))

(defparameter *a8-wtrim*
  (concatenate 'string
               (make-string 120 :element-type 'character :initial-element #\Space)
               (make-string 64 :element-type 'character :initial-element (code-char #x03B1))
               (make-string 120 :element-type 'character :initial-element #\Tab)))

(row8 "arr8/string-trim-wide-and-list-bag" 3000
  (length (string-trim '(#\Space #\Tab #\Newline) *a8-wtrim*)))

(row8 "arr8/string-lt-long-prefix" 4000
  (or (string< *a8-s1* *a8-s2*) 0))

(defparameter *a8-cyr*
  (let ((str (make-string 512 :element-type 'character)))
    (dotimes (i 512 str) (setf (char str i) (code-char (+ #x0430 (mod i 32)))))))
(defparameter *a8-cap*
  (let ((str (make-string 512 :element-type 'base-char :initial-element #\a)))
    (dotimes (i 512 str) (when (zerop (mod i 8)) (setf (char str i) #\Space)))))

(row8 "arr8/unicode-upcase-and-capitalize" 400
  (+ (sdigest8 (string-upcase *a8-cyr*))
     (sdigest8 (string-capitalize *a8-cap*))))

(defparameter *a8-chars*
  (let ((str (make-string 256 :element-type 'base-char)))
    (dotimes (i 256 str) (setf (char str i) (code-char (+ 65 (mod (* i 7) 58)))))))

(row8 "arr8/char-pred-downcase-not-equal" 1500
  (let ((str *a8-chars*) (acc 0))
    (declare (type simple-base-string str) (type fixnum acc))
    (dotimes (i 255 acc)
      (let ((c1 (char str i)) (c2 (char str (1+ i))))
        (when (lower-case-p c1) (incf acc))
        (when (upper-case-p c1) (incf acc 2))
        (when (char-not-equal c1 c2) (incf acc 4))
        (incf acc (logand 15 (char-code (char-downcase c1))))))))

(defparameter *a8-pkg-base*
  (or (find-package "ADV8-BASE-PKG")
      (let ((p (make-package "ADV8-BASE-PKG" :use nil)))
        (dotimes (i 400 p)
          (let ((sym (intern (format nil "SYM-MAP-~D" i) p)))
            (export sym p))))))
(defparameter *a8-pkg-child*
  (or (find-package "ADV8-CHILD-PKG")
      (let ((p (make-package "ADV8-CHILD-PKG" :use (list *a8-pkg-base*))))
        (dotimes (i 100 p) (intern (format nil "LOCAL-~D" i) p)))))

(row8 "arr8/do-symbols-and-apropos" 200
  (let ((cnt 0))
    (do-symbols (sym *a8-pkg-child*) (declare (ignore sym)) (incf cnt))
    (+ cnt (length (apropos-list "MAP" *a8-pkg-child*)))))

(defparameter *a8-plist30*
  (loop for i below 30 nconc (list (intern (format nil "P~D" i) :keyword) i)))
(defparameter *a8-wide-symname*
  (make-array 12 :element-type 'character :initial-contents "SYM-MAP-123 "))

(row8 "arr8/get-properties-and-intern-wide" 4000
  (let ((v (nth-value 1 (get-properties *a8-plist30* '(:p27 :p28 :p29)))))
    (multiple-value-bind (sym status) (find-symbol (subseq *a8-wide-symname* 0 11) *a8-pkg-child*)
      (+ (or v 0) (if sym 1 0) (if status 2 0)))))

;;; ============================================================================
;;; 12. Format, Formatter, Printer, Reader (fmt8/)
;;; ============================================================================

(row8 "fmt8/format-f-high-prec-and-f32" 2000
  (+ (sdigest8 (format nil "~16,8F" (+ 123.45678901d0 (* 0.01d0 s))))
     (sdigest8 (format nil "~10,4F" (+ 12.3456f0 (* 0.01f0 s))))))

(row8 "fmt8/format-e-width-exp-small" 1500
  (+ (sdigest8 (format nil "~16,6,2E" (* (+ 1.234567d0 (* 0.01d0 s)) 1d-80)))
     (sdigest8 (format nil "~12,4,2E" (+ 1.2345f-20 (* 1f-22 s))))))

(row8 "fmt8/format-g-general-float" 2000
  (sdigest8 (format nil "~14,6G" (+ 12.34567d0 (* 0.1d0 s)))))

(row8 "fmt8/format-dollars-float" 2000
  (sdigest8 (format nil "~2,1,12$" (+ 1234.56d0 (* 0.25d0 s)))))

(defparameter *fmt8-fn* (formatter "~10A ~10:D ~2,1,8$ ~C~%"))
(row8 "fmt8/formatter-padded-commas" 1500
  (sdigest8
   (with-output-to-string (out)
     (funcall *fmt8-fn* out "widget" (+ 1234567 s) (+ 99.5d0 s) #\X))))

(row8 "fmt8/format-comma-bignum" 300
  (sdigest8 (format nil "~:D" (aref *b8-4k* s))))

(row8 "fmt8/write-bignum-base36-and-7" 30
  (+ (sdigest8 (write-to-string (aref *b8-4k* s) :base 36 :radix nil))
     (sdigest8 (write-to-string (aref *b8-16k* s) :base 7 :radix nil))))

(defvar *fmt8-dec50k-cache* nil)
(defun fmt8-dec50k () (or *fmt8-dec50k-cache* (setq *fmt8-dec50k-cache* (write-to-string (dense8 166000 71) :base 10 :radix nil))))
(defvar *fmt8-b7-30k-cache* nil)
(defun fmt8-b7-30k () (or *fmt8-b7-30k-cache* (setq *fmt8-b7-30k-cache* (write-to-string (dense8 84000 73) :base 7 :radix nil))))
(defparameter *fmt8-wide-hex*
  (make-array 40 :element-type 'character :initial-contents "1a2b3c4d5e6f708192a3b4c5d6e7f8091a2b;end"))
(defparameter *fmt8-padded-int* "   123456789012345678901234567890   ")

(row8 "fmt8/parse-int-base10-base7-50k" 4
  (logxor (fold8 (parse-integer (fmt8-dec50k) :radix 10))
          (fold8 (parse-integer (fmt8-b7-30k) :radix 7))))

(row8 "fmt8/parse-int-junk-and-spaces" 4000
  (logxor (fold8 (parse-integer *fmt8-wide-hex* :radix 16 :junk-allowed t))
          (fold8 (parse-integer *fmt8-padded-int*))))

(defstruct p8-node (id 0) (left nil) (right nil))
(defparameter *p8-dag*
  (let* ((a (make-p8-node :id 1))
         (b (make-p8-node :id 2 :left a))
         (c (make-p8-node :id 3 :left b :right a))
         (d (make-p8-node :id 4 :left c :right b)))
    (setf (p8-node-right a) d)
    (list a b c d (vector a b c d))))

(row8 "fmt8/print-circle-struct-dag" 400
  (length (write-to-string *p8-dag* :circle t :pretty nil)))

(defparameter *p8-expr*
  '(defun sample-fn (alpha beta gamma delta)
     (let ((x (+ alpha (* beta gamma)))
           (y (list alpha beta gamma delta '(1 2 3 4 5 6))))
       (if (> x 10) (values x y) (values (- x) (reverse y))))))
(defparameter *p8-pdt*
  (let ((dt (copy-pprint-dispatch nil)))
    (set-pprint-dispatch 'integer (lambda (s o) (let ((*print-pretty* nil)) (format s "#x~X" o))) 1 dt)
    dt))

(row8 "fmt8/pprint-expr-and-custom-table" 400
  (let ((*print-pprint-dispatch* *p8-pdt*))
    (count #\# (write-to-string *p8-expr* :pretty t :right-margin 50))))

(defparameter *r8-floats-str*
  "(3.1415926535897932d0 1.602176634d-19 6.02214076d23 6.62607015d-34 2.7182818284590452d0 1.380649d-23)")

(row8 "fmt8/read-sci-floats-17digits" 1500
  (let ((xs (read-from-string *r8-floats-str*)))
    (fdigest8 (+ (first xs) (fifth xs)))))

(defparameter *r8-tokbuf* "alpha 12345 beta 67890 gamma 24680 delta 13579 epsilon 99999")
(row8 "fmt8/read-from-string-start-end" 2500
  (let ((pos 0) (len (length *r8-tokbuf*)) (cnt 0))
    (loop (multiple-value-bind (obj next) (read-from-string *r8-tokbuf* nil :eof :start pos :end len)
            (when (eq obj :eof) (return cnt))
            (setq pos next)
            (incf cnt (if (integerp obj) obj 1))))))

(defparameter *r8-circ-str*
  "(#1=(a #2=(b #3=(c #4=(d #1# #2#) #3#) #4#) #1# #2# #3# #4#) #1# #2# #3# #4#)")

(row8 "fmt8/read-circular-multi-label" 1500
  (let ((x (read-from-string *r8-circ-str*)))
    (if (and (eq (first x) (second x)) (eq (cadar x) (third x))) 1 0)))

;;; ============================================================================
;;; 13. Streams & Pathnames (io8/)
;;; ============================================================================

(defparameter *io8-u16* (make-array 512 :element-type '(unsigned-byte 16) :initial-element #x1234))
(defparameter *io8-s32* (make-array 512 :element-type '(signed-byte 32) :initial-element -123456))
(defparameter *io8-u16-in* (make-array 512 :element-type '(unsigned-byte 16) :initial-element 0))
(defparameter *io8-s32-in* (make-array 512 :element-type '(signed-byte 32) :initial-element 0))

(row8 "io8/binary-seq-u16-s32-roundtrip" 40
  (let ((f1 (adv8-tmp "u16.bin")) (f2 (adv8-tmp "s32.bin")))
    (with-open-file (out f1 :direction :output :if-exists :supersede :element-type '(unsigned-byte 16))
      (write-sequence *io8-u16* out))
    (with-open-file (in f1 :direction :input :element-type '(unsigned-byte 16))
      (read-sequence *io8-u16-in* in))
    (with-open-file (out f2 :direction :output :if-exists :supersede :element-type '(signed-byte 32))
      (write-sequence *io8-s32* out))
    (with-open-file (in f2 :direction :input :element-type '(signed-byte 32))
      (read-sequence *io8-s32-in* in))
    (+ (aref *io8-u16-in* 10) (logand #xffff (aref *io8-s32-in* 10)))))

(row8 "io8/binary-byte-s16-u64-roundtrip" 30
  (let ((f1 (adv8-tmp "s16.bin")) (f2 (adv8-tmp "u64.bin")) (acc 0))
    (with-open-file (out f1 :direction :output :if-exists :supersede :element-type '(signed-byte 16))
      (dotimes (i 256) (write-byte (- i 128) out)))
    (with-open-file (in f1 :direction :input :element-type '(signed-byte 16))
      (dotimes (i 256) (incf acc (read-byte in))))
    (with-open-file (out f2 :direction :output :if-exists :supersede :element-type '(unsigned-byte 64))
      (dotimes (i 256) (write-byte (+ #x1000000000000000 i) out)))
    (with-open-file (in f2 :direction :input :element-type '(unsigned-byte 64))
      (dotimes (i 256) (incf acc (logand #xffff (read-byte in)))))
    (logand #xffffff acc)))

(defparameter *io8-utf8-line*
  (let ((str (make-string 400 :element-type 'character)))
    (dotimes (i 400 str) (setf (char str i) (code-char (+ #x03B1 (mod i 24)))))))

(row8 "io8/utf8-file-char-and-long-line" 30
  (let ((f (adv8-tmp "utf8.txt")) (acc 0))
    (with-open-file (out f :direction :output :if-exists :supersede)
      (dotimes (r 8)
        (dotimes (i 400) (write-char (char *io8-utf8-line* i) out))
        (terpri out)))
    (with-open-file (in f :direction :input)
      (dotimes (r 8) (incf acc (length (read-line in)))))
    acc))

(defparameter *io8-lines-str*
  (with-output-to-string (s)
    (dotimes (i 40) (format s "line-~D-payload-abcdef0123456789~%" i))))

(row8 "io8/two-way-and-echo-read-line" 300
  (let* ((in (make-string-input-stream *io8-lines-str*))
         (out (make-string-output-stream))
         (tw (make-two-way-stream in out))
         (acc 0))
    (loop for line = (read-line tw nil nil) while line do (incf acc (length line)))
    acc))

(defparameter *io8-ws-file* (adv8-tmp "ws.txt"))
(with-open-file (out *io8-ws-file* :direction :output :if-exists :supersede)
  (dotimes (i 80)
    (write-string "          x" out)))

(row8 "io8/peek-char-skip-ws-file" 60
  (let ((acc 0))
    (with-open-file (in *io8-ws-file* :direction :input)
      (loop for c = (peek-char t in nil nil) while c do
            (incf acc (char-code (read-char in)))))
    acc))

(row8 "io8/with-output-to-string-close" 20000
  (length (with-output-to-string (s) (write-string "hello-world" s))))

(setf (logical-pathname-translations "ADV8")
      '(("**;*.*.*" "/tmp/adv8/**/*.*")))
(defparameter *io8-lsrc* (logical-pathname "ADV8:SRC;CORE;UTILS;FILE.LISP.NEWEST"))
(defparameter *io8-lwild* (logical-pathname "ADV8:SRC;*;*;*.*.NEWEST"))
(defparameter *io8-pwild* (pathname "/tmp/out/*/*/*.*"))

(row8 "io8/logical-pathname-parse-translate" 4000
  (let ((p1 (parse-namestring "ADV8:SRC;CORE;UTILS;FILE.LISP.NEWEST"))
        (p2 (translate-pathname *io8-lsrc* *io8-lwild* *io8-pwild*)))
    (+ (length (pathname-name p1)) (length (namestring p2)))))

(setq *adv-benches* (nreverse *adv-benches*))
(format t "~&IMPL ~A~%" (lisp-implementation-type))
(dolist (b *adv-benches*) (adv-run (car b) (cdr b)))
(format t "~&DONE~%")
