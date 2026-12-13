;;;; Adversarial micro-benchmarks, round 9: COL, SBCL and compiled CLISP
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

(defun adv9-tmp (file)
  (let ((impl (string-upcase (lisp-implementation-type))))
    (format nil "/tmp/adv9-~A-~A"
            (cond ((search "SBCL" impl) "sbcl") ((search "CLISP" impl) "clisp") (t "col"))
            file)))

(defmacro repeat9 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row9 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat9 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun lcg9 (x) (logand #xffff (+ (* 25173 x) 13849)))
(defun dense9 (bits seed)
  (loop with x = seed with n = 1 repeat (floor bits 16)
        do (setf x (lcg9 x) n (logior (ash n 16) x)) finally (return n)))
(defun fold9 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (+ (if (< n 0) 7 0) (ldb (byte 20 0) a)
       (* 33 (ldb (byte 20 (max 0 (- len 20))) a)))))
(defun fdigest9 (x)
  (let ((ax (abs (float x 1d0))))
    (if (zerop ax) 0
        (multiple-value-bind (m e) (decode-float ax)
          (logand #xffffff (+ (if (< x 0) 1 0) (* 17 (+ e 2000)) (round (* m 10000d0))))))))
(defun sdigest9 (str)
  (let ((n (length str)))
    (if (zerop n) 0
        (+ n (* 13 (char-code (char str 0)))
           (* 31 (char-code (char str (ash n -1))))
           (* 67 (char-code (char str (1- n))))))))

;;; ============================================================================
;;; 1. Hash Tables & SXHASH (hash9/)
;;; ============================================================================

(defclass h9-node () ((id :initarg :id :reader h9-id)))
(defparameter *h9-syms*
  (let ((v (make-array 16384)))
    (dotimes (i 16384 v) (setf (svref v i) (make-symbol (format nil "H9-~D" i))))))
(defparameter *h9-objs*
  (let ((v (make-array 2048)))
    (dotimes (i 2048 v) (setf (svref v i) (make-instance 'h9-node :id i)))))
(defparameter *h9-eq-big*
  (let ((ht (make-hash-table :test 'eq :size 20000)))
    (dotimes (i 16384 ht) (setf (gethash (svref *h9-syms* i) ht) i))))
(defparameter *h9-eql-big*
  (let ((ht (make-hash-table :test 'eql :size 20000)))
    (dotimes (i 16384 ht) (setf (gethash (svref *h9-syms* i) ht) i))))
(defparameter *h9-eql-inst*
  (let ((ht (make-hash-table :test 'eql :size 4096)))
    (dotimes (i 2048 ht) (setf (gethash (svref *h9-objs* i) ht) (* i 3)))))
(defparameter *h9-sparse*
  (let ((ht (make-hash-table :test 'eql :size 32768)))
    (dotimes (i 32768) (setf (gethash i ht) i))
    (clrhash ht)
    (dotimes (i 32 ht) (setf (gethash (* i 97) ht) i))))
(defparameter *h9-refill*
  (let ((ht (make-hash-table :test 'eql :size 32768)))
    (dotimes (i 32768) (setf (gethash i ht) i))
    (clrhash ht)
    ht))
(defparameter *h9-conses*
  (coerce (loop for i below 64 collect (list i (cons (+ i 1) (+ i 2)) (list "k" i))) 'vector))
(defparameter *h9-doubles*
  (coerce (loop for i below 64 collect (* 1.375d0 (1+ i))) 'vector))
(defparameter *h9-ratios*
  (coerce (loop for i below 64 collect (/ (+ 100 (* 7 i)) (+ 13 (* 3 i)))) 'vector))

(declaim (notinline h9-churn))
(defun h9-churn (n seed)
  (let ((acc seed))
    (dotimes (i n acc)
      (let ((c (cons i (cons (+ i seed) nil))))
        (setq acc (logand #xffffff (+ acc (car c) (cadr c))))))))

(row9 "hash9/eq-lookup-interleaved-gc" 16
  (let ((ht *h9-eq-big*) (syms *h9-syms*) (acc 0))
    (dotimes (r 8 acc)
      (setq acc (logand #xffffff (+ acc (h9-churn 12000 (+ s r)))))
      (dotimes (i 128)
        (let ((v (gethash (svref syms (logand (+ (* r 131) (* i 17) s) 16383)) ht 0)))
          (setq acc (logand #xffffff (+ acc v))))))))

(row9 "hash9/eql-symbol-lookup-interleaved-gc" 16
  (let ((ht *h9-eql-big*) (syms *h9-syms*) (acc 0))
    (dotimes (r 8 acc)
      (setq acc (logand #xffffff (+ acc (h9-churn 12000 (+ s r)))))
      (dotimes (i 128)
        (let ((v (gethash (svref syms (logand (+ (* r 131) (* i 17) s) 16383)) ht 0)))
          (setq acc (logand #xffffff (+ acc v))))))))

(row9 "hash9/eql-instance-lookup-interleaved-gc" 16
  (let ((ht *h9-eql-inst*) (objs *h9-objs*) (acc 0))
    (dotimes (r 8 acc)
      (setq acc (logand #xffffff (+ acc (h9-churn 12000 (+ s r)))))
      (dotimes (i 128)
        (let ((v (gethash (svref objs (logand (+ (* r 37) (* i 13) s) 2047)) ht 0)))
          (setq acc (logand #xffffff (+ acc v))))))))

(row9 "hash9/sxhash-clos-instances" 200
  (let ((objs *h9-objs*) (acc 0))
    (dotimes (i 256 acc)
      (let ((h (sxhash (svref objs (logand (+ i (* s 19)) 2047)))))
        (when (and (integerp h) (>= h 0))
          (incf acc (if (= h (sxhash (svref objs (logand (+ i (* s 19)) 2047)))) 1 0)))))))

(row9 "hash9/sxhash-clos-instances-after-gc" 20
  (let ((objs *h9-objs*) (acc 0))
    (setq acc (logand #xffffff (+ acc (h9-churn 16000 s))))
    (dotimes (i 256 acc)
      (let ((h (sxhash (svref objs (logand (+ i (* s 19)) 2047)))))
        (when (and (integerp h) (>= h 0)) (incf acc))))))

(row9 "hash9/sxhash-nested-conses" 2000
  (let ((c (svref *h9-conses* s)))
    (if (and (integerp (sxhash c)) (= (sxhash c) (sxhash c))) 1 0)))

(row9 "hash9/sxhash-doubles-and-ratios" 4000
  (let ((hd (sxhash (svref *h9-doubles* s)))
        (hr (sxhash (svref *h9-ratios* s))))
    (setq *adv-sink* (logxor hd hr))
    (if (and (integerp hd) (integerp hr) (>= hd 0) (>= hr 0)) (+ 1 s) 0)))

(row9 "hash9/sxhash-fixnum-loop" 10000
  (let ((h (sxhash (+ (* s 1009) 17))))
    (setq *adv-sink* h)
    (if (and (integerp h) (>= h 0)) s 0)))

(row9 "hash9/maphash-sparse-post-clrhash" 60
  (let ((acc 0))
    (maphash (lambda (k v) (setq acc (logand #xffffff (+ acc k v)))) *h9-sparse*)
    acc))

(row9 "hash9/clrhash-refill-maphash-cycle" 40
  (let ((ht *h9-refill*) (acc 0))
    (clrhash ht)
    (dotimes (i 32) (setf (gethash (+ s (* i 17)) ht) i))
    (maphash (lambda (k v) (setq acc (logand #xffffff (+ acc k v)))) ht)
    acc))

;;; ============================================================================
;;; 2. CLOS Method Combinations, Make-Instance, ETYPECASE & Slot Queries (clos9/)
;;; ============================================================================

(defclass c9-node ()
  ((x :initarg :x :initform 0 :accessor c9-x)
   (y :initarg :y :initform 0 :accessor c9-y)
   (z :initform 0 :accessor c9-z)))

(defmethod initialize-instance :after ((o c9-node) &key (scale 1))
  (setf (c9-z o) (* scale (+ (c9-x o) (c9-y o)))))

(defclass c9-shared ()
  ((a :initarg :a :initform 1 :accessor c9-a)
   (b :initarg :b :initform 2 :accessor c9-b)
   (sum :initform 0 :accessor c9-sum)))

(defmethod shared-initialize :after ((o c9-shared) slot-names &key (bias 0))
  (declare (ignore slot-names))
  (setf (c9-sum o) (+ (c9-a o) (c9-b o) bias)))

(defclass c9-around-after ()
  ((v :initarg :v :initform 0 :accessor c9-v)
   (tag :initform 0 :accessor c9-tag)))

(defmethod initialize-instance :around ((o c9-around-after) &rest args &key (bump 1))
  (declare (ignore args))
  (let ((res (call-next-method)))
    (setf (c9-tag res) (+ (c9-v res) bump))
    res))

(defmethod initialize-instance :after ((o c9-around-after) &key (bump 1))
  (setf (c9-v o) (+ (c9-v o) bump)))

(defclass c9-b0 () ((p :initarg :p :initform 1 :accessor c9-p)))
(defclass c9-b1 (c9-b0) ((q :initarg :q :initform 2 :accessor c9-q)))
(defclass c9-b2 (c9-b1) ((r :initarg :r :initform 3 :accessor c9-r)))
(defclass c9-b3 (c9-b0) ((u :initarg :u :initform 4 :accessor c9-u)))

(defparameter *c9-b0* (make-instance 'c9-b0 :p 3))
(defparameter *c9-b1* (make-instance 'c9-b1 :p 4 :q 5))
(defparameter *c9-b2* (make-instance 'c9-b2 :p 6 :q 7 :r 8))
(defparameter *c9-b3* (make-instance 'c9-b3 :p 9 :u 10))
(defparameter *c9-bvec* (vector *c9-b0* *c9-b1* *c9-b2* *c9-b3*))

(defgeneric c9-comb-list (o &key scale) (:method-combination list))
(defmethod c9-comb-list list ((o c9-b0) &key (scale 1)) (* scale (c9-p o)))
(defmethod c9-comb-list list ((o c9-b1) &key (scale 1)) (* scale (c9-q o)))
(defmethod c9-comb-list list ((o c9-b2) &key (scale 1)) (* scale (c9-r o)))

(defgeneric c9-comb-append (o &key scale) (:method-combination append))
(defmethod c9-comb-append append ((o c9-b0) &key (scale 1)) (list (* scale (c9-p o))))
(defmethod c9-comb-append append ((o c9-b1) &key (scale 1)) (list (* scale (c9-q o))))
(defmethod c9-comb-append append ((o c9-b2) &key (scale 1)) (list (* scale (c9-r o))))

(defgeneric c9-comb-progn (o &key inc) (:method-combination progn))
(defmethod c9-comb-progn progn ((o c9-b0) &key (inc 1)) (+ (c9-p o) inc))
(defmethod c9-comb-progn progn ((o c9-b1) &key (inc 1)) (+ (c9-q o) inc))
(defmethod c9-comb-progn progn ((o c9-b2) &key (inc 1)) (+ (c9-r o) inc))

(defgeneric c9-comb-plus (o &key scale) (:method-combination +))
(defmethod c9-comb-plus + ((o c9-b0) &key (scale 1)) (* scale (c9-p o)))
(defmethod c9-comb-plus + ((o c9-b1) &key (scale 1)) (* scale (c9-q o)))
(defmethod c9-comb-plus + ((o c9-b2) &key (scale 1)) (* scale (c9-r o)))

(defgeneric c9-key-full (o &key inc))
(defmethod c9-key-full ((o c9-b0) &key (inc 1)) (+ (c9-p o) inc))
(defmethod c9-key-full ((o c9-b2) &key (inc 1)) (+ (c9-r o) (call-next-method)))
(defmethod c9-key-full :before ((o c9-b1) &key (inc 1)) (setf (c9-q o) (+ (c9-p o) inc)))
(defmethod c9-key-full :after ((o c9-b2) &key (inc 1)) (setf (c9-r o) (+ (c9-p o) inc)))
(defmethod c9-key-full :around ((o c9-b2) &key (inc 1)) (+ 10 (call-next-method o :inc (+ inc 1))))

(defgeneric c9-cnm-eql (o n))
(defmethod c9-cnm-eql ((o c9-b0) n) (+ (c9-p o) n))
(defmethod c9-cnm-eql ((o c9-b1) n) (+ (c9-q o) (call-next-method o (+ n 1))))
(defmethod c9-cnm-eql ((o c9-b2) n) (+ (c9-r o) (call-next-method o (+ n 2))))
(defmethod c9-cnm-eql ((o (eql :special)) n) (+ 999 n))

(macrolet ((def-c9-ast ()
             `(progn
                ,@(loop for i below 25 collect
                        `(defclass ,(intern (format nil "C9-AST-~2,'0D" i)) ()
                           ((val :initarg :val :initform ,i :accessor c9-ast-val)))))))
  (def-c9-ast))

(defparameter *c9-ast-objs*
  (coerce (loop for i below 25 collect
                (make-instance (intern (format nil "C9-AST-~2,'0D" i)) :val (+ i 10)))
          'vector))

(macrolet ((def-c9-etypecase ()
             `(defun c9-dispatch-ast (x)
                (etypecase x
                  ,@(loop for i below 25 collect
                          `(,(intern (format nil "C9-AST-~2,'0D" i)) ,(+ (* i 7) 3)))))))
  (def-c9-etypecase))

(row9 "clos9/make-instance-method-only-initarg" 5000
  (let ((o (make-instance 'c9-node :x s :y (+ s 1) :scale (1+ (logand s 3)))))
    (c9-z o)))

(row9 "clos9/make-instance-shared-init-after" 5000
  (let ((o (make-instance 'c9-shared :a s :b (+ s 2) :bias (logand s 7))))
    (c9-sum o)))

(row9 "clos9/make-instance-around-and-after" 5000
  (let ((o (make-instance 'c9-around-after :v s :bump (1+ (logand s 3)))))
    (c9-tag o)))

(row9 "clos9/gf-key-list-combination" 8000
  (let ((r (c9-comb-list *c9-b2* :scale (1+ (logand s 3)))))
    (+ (first r) (second r) (third r))))

(row9 "clos9/gf-key-append-combination" 8000
  (let ((r (c9-comb-append *c9-b2* :scale (1+ (logand s 3)))))
    (+ (first r) (second r) (third r))))

(row9 "clos9/gf-key-progn-combination" 10000
  (c9-comb-progn *c9-b2* :inc (1+ (logand s 7))))

(row9 "clos9/gf-key-plus-combination" 10000
  (c9-comb-plus *c9-b2* :scale (1+ (logand s 3))))

(row9 "clos9/gf-key-around-before-after" 8000
  (c9-key-full *c9-b2* :inc (1+ (logand s 7))))

(row9 "clos9/cnm-explicit-args-with-eql" 10000
  (c9-cnm-eql *c9-b2* s))

(row9 "clos9/slot-exists-p-negative" 15000
  (let ((o (svref *c9-bvec* (logand s 3))))
    (if (slot-exists-p o 'nonexistent-slot-9) 1 0)))

(row9 "clos9/slot-exists-p-mixed" 15000
  (let ((o (svref *c9-bvec* (logand s 3))))
    (+ (if (slot-exists-p o 'p) 1 0)
       (if (slot-exists-p o 'r) 2 0)
       (if (slot-exists-p o 'missing-9) 4 0))))

(row9 "clos9/etypecase-25-clos-classes" 8000
  (c9-dispatch-ast (svref *c9-ast-objs* (mod s 25))))

;;; ============================================================================
;;; 3. 64-Bit Integer Arithmetic, Shifts & Regalloc Pressure (u64arith9/)
;;; ============================================================================

(defparameter *u9-a*
  (let ((v (make-array 512 :element-type '(unsigned-byte 64))))
    (dotimes (i 512 v)
      (setf (aref v i) (logand #xffffffffffffffff
                               (+ (* (+ i 17) #x9e3779b97f4a7c15) #x123456789abcdef))))))
(defparameter *u9-b*
  (let ((v (make-array 512 :element-type '(unsigned-byte 64))))
    (dotimes (i 512 v)
      (setf (aref v i) (+ 13 (* (+ i 1) #x100000003))))))
(defparameter *s9-a*
  (let ((v (make-array 512 :element-type '(signed-byte 64))))
    (dotimes (i 512 v)
      (let ((m (+ (* (+ i 11) #x123456789ab) 77)))
        (setf (aref v i) (if (evenp i) m (- m)))))))
(defparameter *s9-b*
  (let ((v (make-array 512 :element-type '(signed-byte 64))))
    (dotimes (i 512 v)
      (let ((m (+ 19 (* (+ i 1) 1000003))))
        (setf (aref v i) (if (zerop (logand i 3)) (- m) m))))))
(defparameter *u9-sh*
  (let ((v (make-array 512 :element-type '(unsigned-byte 8))))
    (dotimes (i 512 v) (setf (aref v i) (1+ (mod (* i 7) 47))))))

(declaim (notinline u9-helper))
(defun u9-helper (x)
  (declare (type (unsigned-byte 64) x))
  (logand #xffffffffffffffff (+ x #x517cc1b727220a95)))

(row9 "u64arith9/u64-truncate-rem-loop" 200
  (let ((a *u9-a*) (b *u9-b*) (acc 0))
    (declare (type (simple-array (unsigned-byte 64) (512)) a b)
             (type (unsigned-byte 64) acc))
    (dotimes (i 512 (logand #xffffff acc))
      (multiple-value-bind (q r) (truncate (aref a i) (aref b (logand (+ i s) 511)))
        (declare (type (unsigned-byte 64) q r))
        (setq acc (logand #xffffffffffffffff (+ acc (logxor q r))))))))

(row9 "u64arith9/u64-mod-loop" 200
  (let ((a *u9-a*) (b *u9-b*) (acc 0))
    (declare (type (simple-array (unsigned-byte 64) (512)) a b)
             (type (unsigned-byte 64) acc))
    (dotimes (i 512 (logand #xffffff acc))
      (setq acc (logand #xffffffffffffffff (+ acc (mod (aref a i) (aref b (logand (+ i s) 511)))))))))

(row9 "u64arith9/s64-truncate-rem-loop" 200
  (let ((a *s9-a*) (b *s9-b*) (acc 0))
    (declare (type (simple-array (signed-byte 64) (512)) a b)
             (type fixnum acc))
    (dotimes (i 512 (logand #xffffff acc))
      (multiple-value-bind (q r) (truncate (aref a i) (aref b (logand (+ i s) 511)))
        (declare (type (signed-byte 64) q r))
        (setq acc (logand #xffffff (+ acc (logand #xffff q) (logand #xffff r))))))))

(row9 "u64arith9/u64-variable-right-shift" 400
  (let ((a *u9-a*) (sh *u9-sh*) (acc 0))
    (declare (type (simple-array (unsigned-byte 64) (512)) a)
             (type (simple-array (unsigned-byte 8) (512)) sh)
             (type (unsigned-byte 64) acc))
    (dotimes (i 512 (logand #xffffff acc))
      (let ((k (aref sh (logand (+ i s) 511))))
        (declare (type (integer 1 63) k))
        (setq acc (logand #xffffffffffffffff (logxor acc (ash (aref a i) (- k)))))))))

(row9 "u64arith9/u64-variable-left-shift" 400
  (let ((a *u9-a*) (sh *u9-sh*) (acc 0))
    (declare (type (simple-array (unsigned-byte 64) (512)) a)
             (type (simple-array (unsigned-byte 8) (512)) sh)
             (type (unsigned-byte 64) acc))
    (dotimes (i 512 (logand #xffffff acc))
      (let ((k (logand (aref sh (logand (+ i s) 511)) 31)))
        (declare (type (integer 0 31) k))
        (setq acc (logand #xffffffffffffffff
                          (logxor acc (ldb (byte 64 0) (ash (ldb (byte 32 0) (aref a i)) k)))))))))

(row9 "u64arith9/s64-unmasked-add-sub-mul" 400
  (let ((a *s9-a*) (b *s9-b*) (acc 0))
    (declare (type (simple-array (signed-byte 64) (512)) a b)
             (type (signed-byte 64) acc))
    (dotimes (i 512 (logand #xffffff acc))
      (let* ((x (ash (aref a i) -20))
             (y (aref b (logand (+ i s) 511)))
             (p (the (signed-byte 64) (+ (the (signed-byte 64) (* x 3)) y))))
        (declare (type (signed-byte 64) x y p))
        (setq acc (the (signed-byte 64) (+ (ash acc -1) p)))))))

(row9 "u64arith9/s64-bitwise-ops" 400
  (let ((a *s9-a*) (b *s9-b*) (acc 0))
    (declare (type (simple-array (signed-byte 64) (512)) a b)
             (type (signed-byte 64) acc))
    (dotimes (i 512 (logand #xffffff acc))
      (let ((x (aref a i))
            (y (aref b (logand (+ i s) 511))))
        (declare (type (signed-byte 64) x y))
        (setq acc (logxor acc (logand x (logior y #x55555555))))))))

(row9 "u64arith9/six-live-u64-across-call" 250
  (let ((a *u9-a*)
        (r0 1) (r1 3) (r2 5) (r3 7) (r4 11) (r5 13))
    (declare (type (simple-array (unsigned-byte 64) (512)) a)
             (type (unsigned-byte 64) r0 r1 r2 r3 r4 r5))
    (dotimes (i 128 (logand #xffffff (logxor r0 r1 r2 r3 r4 r5)))
      (let* ((x (aref a (logand (+ i s) 511)))
             (h (u9-helper (logand #xffffffffffffffff (logxor x r0)))))
        (declare (type (unsigned-byte 64) x h))
        (setq r0 (logand #xffffffffffffffff (+ r1 h))
              r1 (logand #xffffffffffffffff (logxor r2 (ash h -7)))
              r2 (logand #xffffffffffffffff (+ r3 x))
              r3 (logand #xffffffffffffffff (logxor r4 h))
              r4 (logand #xffffffffffffffff (+ r5 (ash x -3)))
              r5 (logand #xffffffffffffffff (logxor r0 r2)))))))

(row9 "u64arith9/six-live-u64-across-sin" 150
  (let ((a *u9-a*)
        (r0 1) (r1 3) (r2 5) (r3 7) (r4 11) (r5 13) (fsum 0d0))
    (declare (type (simple-array (unsigned-byte 64) (512)) a)
             (type (unsigned-byte 64) r0 r1 r2 r3 r4 r5)
             (type double-float fsum))
    (dotimes (i 64 (logand #xffffff (+ (fdigest9 fsum) (logand #xffff (logxor r0 r1 r2 r3 r4 r5)))))
      (let* ((x (aref a (logand (+ i s) 511)))
             (fv (sin (* 0.01d0 (float (+ i s) 1d0)))))
        (declare (type (unsigned-byte 64) x) (type double-float fv))
        (incf fsum fv)
        (setq r0 (logand #xffffffffffffffff (+ r1 x))
              r1 (logand #xffffffffffffffff (logxor r2 (ash x -5)))
              r2 (logand #xffffffffffffffff (+ r3 r0))
              r3 (logand #xffffffffffffffff (logxor r4 r1))
              r4 (logand #xffffffffffffffff (+ r5 r2))
              r5 (logand #xffffffffffffffff (logxor r0 r3)))))))

;;; ============================================================================
;;; 4. Multiple Values, APPLY & Keyword Destructuring (mvcall9/)
;;; ============================================================================

(declaim (notinline mv9-prod3 mv9-prod6 mv9-prod10 mv9-sum6 mv9-sum8 mv9-sum10))
(defun mv9-prod3 (x) (values x (+ x 1) (+ x 2)))
(defun mv9-prod6 (x) (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5)))
(defun mv9-prod10 (x) (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7) (+ x 8) (+ x 9)))
(defun mv9-sum6 (a b c d e f) (+ a b c d e f))
(defun mv9-sum8 (a b c d e f g h) (+ a b c d e f g h))
(defun mv9-sum10 (a b c d e f g h i j) (+ a b c d e f g h i j))

(defparameter *mv9-fn6* #'mv9-sum6)
(defparameter *mv9-fn8* #'mv9-sum8)
(defparameter *mv9-fn10* #'mv9-sum10)
(defparameter *mv9-list5* (coerce (loop for i below 64 collect (list i (+ i 1) (+ i 2) (+ i 3) (+ i 4))) 'vector))
(defparameter *mv9-list10* (coerce (loop for i below 64 collect (loop for j below 10 collect (+ i j))) 'vector))
(defparameter *mv9-list16* (coerce (loop for i below 64 collect (loop for j below 16 collect (+ i j))) 'vector))
(defparameter *mv9-forms*
  (coerce (loop for i below 64 collect
                (case (logand i 3)
                  (0 (list 'op i (+ i 1) :k1 10 :k3 30 :k5 50))
                  (1 (list 'op i (+ i 1) :k2 20 :k4 40))
                  (2 (list 'op i (+ i 1) :k5 55 :k1 11 :k2 22 :k3 33 :k4 44))
                  (t (list 'op i (+ i 1)))))
          'vector))

(row9 "mvcall9/mv-call-2-producers" 15000
  (multiple-value-call *mv9-fn6* (mv9-prod3 s) (mv9-prod3 (+ s 5))))

(row9 "mvcall9/mv-call-3-producers" 10000
  (multiple-value-call (lambda (a b c d e f g h i) (+ a b c d e f g h i))
    (mv9-prod3 s) (mv9-prod3 (+ s 3)) (mv9-prod3 (+ s 6))))

(row9 "mvcall9/mv-prog1-6-values" 15000
  (let ((side 0))
    (multiple-value-bind (a b c d e f)
        (multiple-value-prog1 (mv9-prod6 s) (incf side s))
      (+ a b c d e f side))))

(row9 "mvcall9/unwind-protect-6-values" 10000
  (let ((side 0))
    (multiple-value-bind (a b c d e f)
        (unwind-protect (mv9-prod6 s) (incf side s))
      (+ a b c d e f side))))

(row9 "mvcall9/values-list-10" 15000
  (multiple-value-bind (a b c d e f g h i j) (values-list (svref *mv9-list10* s))
    (+ a b c d e f g h i j)))

(row9 "mvcall9/values-list-16" 10000
  (multiple-value-bind (a b c d e f g h i j k l m n o p) (values-list (svref *mv9-list16* s))
    (+ a b c d e f g h i j k l m n o p)))

(row9 "mvcall9/nth-value-variable-10" 15000
  (nth-value (mod s 10) (mv9-prod10 s)))

(row9 "mvcall9/apply-3-prefix-plus-5-list" 15000
  (apply *mv9-fn8* s (+ s 1) (+ s 2) (svref *mv9-list5* s)))

(row9 "mvcall9/apply-10-arg-list" 15000
  (apply *mv9-fn10* (svref *mv9-list10* s)))

(row9 "mvcall9/destructuring-bind-5-keys-supplied-p" 10000
  (destructuring-bind (op a b &key (k1 1 p1) (k2 2 p2) (k3 3 p3) (k4 4 p4) (k5 5 p5))
      (svref *mv9-forms* s)
    (declare (ignore op))
    (+ a b k1 k2 k3 k4 k5
       (if p1 1 0) (if p2 2 0) (if p3 4 0) (if p4 8 0) (if p5 16 0))))

;;; ============================================================================
;;; 5. Arrays: Bit/String/Adjustable/2D/3D/Complex-F32/Adjust/Init (array9/)
;;; ============================================================================

(defparameter *a9-bits* (make-array 2048 :element-type 'bit :initial-element 1))
(defparameter *a9-wstr* (make-string 1024 :element-type 'character :initial-element #\a))
(defparameter *a9-bstr* (make-string 1024 :element-type 'base-char :initial-element #\a))
(defparameter *a9-adj-f64* (make-array 1024 :element-type 'double-float :adjustable t :initial-element 1.25d0))
(defparameter *a9-adj-u32* (make-array 1024 :element-type '(unsigned-byte 32) :adjustable t :initial-element 7))
(defparameter *a9-2d-f64* (make-array '(64 64) :element-type 'double-float :initial-element 1.5d0))
(defparameter *a9-2d-u8* (make-array '(64 64) :element-type '(unsigned-byte 8) :initial-element 3))
(defparameter *a9-2d-adj-f64* (make-array '(64 64) :element-type 'double-float :adjustable t :initial-element 1.5d0))
(defparameter *a9-3d-f64* (make-array '(16 16 16) :element-type 'double-float :initial-element 1.25d0))
(defparameter *a9-3d-u8* (make-array '(16 16 16) :element-type '(unsigned-byte 8) :initial-element 5))
(defparameter *a9-c64*
  (let ((v (make-array 1024 :element-type '(complex single-float))))
    (dotimes (i 1024 v)
      (setf (aref v i) (complex (float (1+ (mod i 17)) 1f0) (float (- (mod i 13) 6) 1f0))))))
(defparameter *a9-2d-init-f64*
  (loop for i below 32 collect (loop for j below 32 collect (float (+ i j 1) 1d0))))
(defparameter *a9-2d-init-u8*
  (loop for i below 32 collect (loop for j below 32 collect (logand (+ i j) 255))))

(defun a9-untyped-2d-f64-sum (grid seed)
  (let ((sum 0d0))
    (declare (type double-float sum))
    (dotimes (i 64 (fdigest9 sum))
      (dotimes (j 64)
        (let ((v (aref grid i j)))
          (declare (type double-float v))
          (setf (aref grid i j) (+ (* 0.5d0 v) (float (logand (+ i j seed) 7) 1d0)))
          (incf sum (the double-float (aref grid i j))))))))

(defun a9-untyped-2d-u8-sum (grid seed)
  (let ((sum 0))
    (declare (type fixnum sum))
    (dotimes (i 64 (logand #xffffff sum))
      (dotimes (j 64)
        (let ((v (aref grid i j)))
          (declare (type fixnum v))
          (setf (aref grid i j) (logand (+ v i j seed) 255))
          (incf sum (the fixnum (aref grid i j))))))))

(row9 "array9/simple-bit-vector-aref-sieve" 200
  (let ((bv *a9-bits*) (cnt 0))
    (declare (type (simple-array bit (2048)) bv) (type fixnum cnt))
    (dotimes (i 2048) (setf (aref bv i) 1))
    (setf (aref bv 0) 0 (aref bv 1) 0)
    (loop for p of-type fixnum from 2 to 45 do
      (when (= (aref bv p) 1)
        (loop for m of-type fixnum from (* p p) below 2048 by p do
          (setf (aref bv m) 0))))
    (dotimes (i 2048 (+ cnt s))
      (when (= (aref bv i) 1) (incf cnt)))))

(row9 "array9/simple-string-aref-and-setf" 300
  (let ((str *a9-wstr*) (acc 0))
    (declare (type simple-string str) (type fixnum acc))
    (dotimes (i 1024 (logand #xffffff acc))
      (let ((c (code-char (+ 65 (logand (+ i s) 31)))))
        (setf (aref str i) c)
        (incf acc (char-code (aref str i)))))))

(row9 "array9/simple-base-string-setf-aref" 300
  (let ((str *a9-bstr*) (acc 0))
    (declare (type simple-base-string str) (type fixnum acc))
    (dotimes (i 1024 (logand #xffffff acc))
      (let ((c (code-char (+ 65 (logand (+ i s) 31)))))
        (setf (aref str i) c)
        (incf acc (char-code (aref str i)))))))

(row9 "array9/adjustable-f64-setf-aref" 300
  (let ((a *a9-adj-f64*) (sum 0d0))
    (declare (type (array double-float (*)) a) (type double-float sum))
    (dotimes (i 1024 (fdigest9 sum))
      (let ((v (+ (* 0.5d0 (aref a i)) (float (logand (+ i s) 15) 1d0))))
        (declare (type double-float v))
        (setf (aref a i) v)
        (incf sum v)))))

(row9 "array9/adjustable-u32-setf-aref" 300
  (let ((a *a9-adj-u32*) (acc 0))
    (declare (type (array (unsigned-byte 32) (*)) a) (type fixnum acc))
    (dotimes (i 1024 (logand #xffffff acc))
      (let ((v (logand #xffffffff (+ (aref a i) i s 1))))
        (setf (aref a i) v)
        (setq acc (logand #xffffff (+ acc v)))))))

(row9 "array9/2d-f64-untyped-aref-setf" 100
  (a9-untyped-2d-f64-sum *a9-2d-f64* s))

(row9 "array9/2d-u8-untyped-aref-setf" 100
  (a9-untyped-2d-u8-sum *a9-2d-u8* s))

(row9 "array9/2d-adjustable-f64-aref-setf" 100
  (a9-untyped-2d-f64-sum *a9-2d-adj-f64* s))

(row9 "array9/3d-f64-aref-setf" 80
  (let ((g *a9-3d-f64*) (sum 0d0))
    (declare (type (simple-array double-float (16 16 16)) g) (type double-float sum))
    (dotimes (i 16 (fdigest9 sum))
      (dotimes (j 16)
        (dotimes (k 16)
          (let ((v (+ (* 0.5d0 (aref g i j k)) (float (logand (+ i j k s) 7) 1d0))))
            (declare (type double-float v))
            (setf (aref g i j k) v)
            (incf sum v)))))))

(row9 "array9/3d-u8-aref-setf" 80
  (let ((g *a9-3d-u8*) (sum 0))
    (declare (type (simple-array (unsigned-byte 8) (16 16 16)) g) (type fixnum sum))
    (dotimes (i 16 (logand #xffffff sum))
      (dotimes (j 16)
        (dotimes (k 16)
          (let ((v (logand (+ (aref g i j k) i j k s) 255)))
            (setf (aref g i j k) v)
            (incf sum v)))))))

(row9 "array9/c64-inplace-butterfly-writes" 200
  (let ((v *a9-c64*) (w (complex 0.70710677f0 -0.70710677f0)))
    (declare (type (simple-array (complex single-float) (1024)) v)
             (type (complex single-float) w))
    (dotimes (i 512)
      (let* ((u (aref v i))
             (tval (* w (aref v (+ i 512)))))
        (setf (aref v i) (* 0.70710677f0 (+ u tval))
              (aref v (+ i 512)) (* 0.70710677f0 (- u tval)))))
    (let ((z (aref v (logand s 1023))))
      (logand #xffffff (+ (fdigest9 (realpart z)) (* 31 (fdigest9 (imagpart z))))))))

(row9 "array9/adjust-array-3d-f64" 25
  (let ((a (make-array '(16 16 16) :element-type 'double-float :adjustable t :initial-element (float (1+ s) 1d0))))
    (let ((b (adjust-array a '(20 20 20) :initial-element 0d0)))
      (fdigest9 (+ (aref b 0 0 0) (aref b 15 15 15) (aref b 19 19 19))))))

(row9 "array9/adjust-array-3d-u8" 25
  (let ((a (make-array '(16 16 16) :element-type '(unsigned-byte 8) :adjustable t :initial-element (logand s 255))))
    (let ((b (adjust-array a '(20 20 20) :initial-element 0)))
      (+ (aref b 0 0 0) (aref b 15 15 15) (aref b 19 19 19)))))

(row9 "array9/make-array-2d-initial-contents" 200
  (let ((a (make-array '(32 32) :element-type 'double-float :initial-contents *a9-2d-init-f64*))
        (b (make-array '(32 32) :element-type '(unsigned-byte 8) :initial-contents *a9-2d-init-u8*)))
    (+ (fdigest9 (aref a (logand s 31) 15)) (aref b 15 (logand s 31)))))

;;; ============================================================================
;;; 6. Specialized FILL & MAKE-ARRAY :INITIAL-ELEMENT (fill9/)
;;; ============================================================================

(defparameter *f9-u64* (make-array 4096 :element-type '(unsigned-byte 64) :initial-element 0))
(defparameter *f9-s64* (make-array 4096 :element-type '(signed-byte 64) :initial-element 0))
(defparameter *f9-c128* (make-array 2048 :element-type '(complex double-float) :initial-element #c(0d0 0d0)))
(defparameter *f9-adj-u8* (make-array 4096 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 4096 :initial-element 0))
(defparameter *f9-adj-f64* (make-array 4096 :element-type 'double-float :adjustable t :fill-pointer 4096 :initial-element 0d0))
(defparameter *f9-adj-u32* (make-array 4096 :element-type '(unsigned-byte 32) :adjustable t :fill-pointer 4096 :initial-element 0))

(row9 "fill9/fill-u64-vector" 400
  (let ((val (+ #x1000000000000001 s)))
    (fill *f9-u64* val)
    (logand #xffffff (+ (aref *f9-u64* 0) (aref *f9-u64* 4095)))))

(row9 "fill9/fill-s64-vector" 400
  (let ((val (- (- #x1000000000000001) s)))
    (fill *f9-s64* val)
    (logand #xffffff (+ (aref *f9-s64* 0) (aref *f9-s64* 4095)))))

(row9 "fill9/fill-c128-vector" 400
  (let ((val (complex (float (1+ s) 1d0) (float (- s) 1d0))))
    (fill *f9-c128* val)
    (fdigest9 (+ (realpart (aref *f9-c128* 0)) (imagpart (aref *f9-c128* 2047))))))

(row9 "fill9/fill-adjustable-u8-vector" 400
  (fill *f9-adj-u8* (logand s 255))
  (+ (aref *f9-adj-u8* 0) (aref *f9-adj-u8* 4095)))

(row9 "fill9/fill-adjustable-f64-vector" 400
  (fill *f9-adj-f64* (float (+ s 0.5d0) 1d0))
  (fdigest9 (+ (aref *f9-adj-f64* 0) (aref *f9-adj-f64* 4095))))

(row9 "fill9/fill-adjustable-u32-vector" 400
  (fill *f9-adj-u32* (+ #x100000 s))
  (logand #xffffff (+ (aref *f9-adj-u32* 0) (aref *f9-adj-u32* 4095))))

(row9 "fill9/make-array-init-u64" 250
  (let ((v (make-array 2048 :element-type '(unsigned-byte 64) :initial-element (+ #x2000000000000000 s))))
    (logand #xffffff (+ (aref v 0) (aref v 2047)))))

(row9 "fill9/make-array-init-u32-f32" 250
  (let ((u (make-array 2048 :element-type '(unsigned-byte 32) :initial-element (+ 1000 s)))
        (f (make-array 2048 :element-type 'single-float :initial-element (float (1+ s) 1f0))))
    (logand #xffffff (+ (aref u 2047) (fdigest9 (aref f 2047))))))

(row9 "fill9/make-array-init-c128" 250
  (let ((c (make-array 1024 :element-type '(complex double-float) :initial-element (complex (float s 1d0) 1.5d0))))
    (fdigest9 (+ (realpart (aref c 1023)) (imagpart (aref c 0))))))

;;; ============================================================================
;;; 7. Sequences: COMPLEMENT, *-IF-NOT, Keywords, Duplicates & Multi-Seq (seq9/)
;;; ============================================================================

(defparameter *sq9-list1k* (loop for i below 1000 collect i))
(defparameter *sq9-u8*
  (let ((v (make-array 1024 :element-type '(unsigned-byte 8))))
    (dotimes (i 1024 v) (setf (aref v i) (mod (* i 37) 64)))))
(defparameter *sq9-s32*
  (let ((v (make-array 1024 :element-type '(signed-byte 32))))
    (dotimes (i 1024 v) (setf (aref v i) (- (mod (* i 53) 200) 100)))))
(defparameter *sq9-f64*
  (let ((v (make-array 512 :element-type 'double-float)))
    (dotimes (i 512 v) (setf (aref v i) (float (- (mod (* i 29) 80) 40) 1d0)))))
(defparameter *sq9-bstr*
  (let ((s (make-string 512 :element-type 'base-char)))
    (dotimes (i 512 s) (setf (char s i) (code-char (+ 65 (mod (* i 17) 26)))))))
(defparameter *sq9-wstr*
  (let ((s (make-string 512 :element-type 'character)))
    (dotimes (i 512 s) (setf (char s i) (code-char (+ 65 (mod (* i 17) 26)))))))
(defparameter *sq9-bstr2*
  (let ((s (copy-seq *sq9-bstr*)))
    (setf (char s 490) #\!)
    s))
(defparameter *sq9-alist*
  (loop for i below 256 collect (cons (mod (* i 19) 64) i)))
(defparameter *sq9-l1* (loop for i below 4000 collect i))
(defparameter *sq9-l2* (loop for i below 4000 collect (if (= i 3) 0 (+ i 1))))
(defparameter *sq9-l3* (loop for i below 4000 collect (+ i 2)))
(defparameter *sq9-v1* (coerce (loop for i below 512 collect i) 'vector))
(defparameter *sq9-v2* (coerce (loop for i below 512 collect (* i 2)) 'vector))
(defparameter *sq9-v3* (coerce (loop for i below 512 collect (if (= i 500) (* i 3) (1+ (* i 3)))) 'vector))

(defun sq9-make-tree (depth val)
  (if (zerop depth)
      val
      (cons (sq9-make-tree (1- depth) (+ val 1))
            (sq9-make-tree (1- depth) (+ val 2)))))

(row9 "seq9/mapcar-complement" 400
  (let ((r (mapcar (complement #'evenp) *sq9-list1k*)))
    (count t r)))

(row9 "seq9/remove-if-not-list" 400
  (length (remove-if-not #'oddp *sq9-list1k*)))

(row9 "seq9/delete-if-not-u8-vec" 400
  (let ((v (copy-seq *sq9-u8*)))
    (length (delete-if-not #'plusp v))))

(row9 "seq9/position-if-not-vec" 1000
  (or (position-if-not #'zerop *sq9-u8* :start (logand s 31)) 0))

(row9 "seq9/mismatch-test-not" 1000
  (or (mismatch *sq9-bstr* *sq9-bstr2* :test-not #'char/=) 0))

(row9 "seq9/search-test-not" 400
  (or (search "XYZ" *sq9-bstr* :test-not #'char/=) 0))

(row9 "seq9/nsubst-if-not-tree" 300
  (let ((tr (nsubst-if-not 0 (lambda (x) (or (consp x) (oddp x))) (sq9-make-tree 7 s))))
    (+ (if (integerp (caar tr)) (caar tr) 1)
       (if (integerp (cddr tr)) (cddr tr) 2))))

(row9 "seq9/remove-u8-count-from-end" 500
  (let ((r (remove (logand s 63) *sq9-u8* :count 10 :from-end t)))
    (+ (length r) (aref r 0) (aref r (1- (length r))))))

(row9 "seq9/delete-if-s32-start-end" 500
  (let ((r (delete-if #'evenp (copy-seq *sq9-s32*) :start 64 :end 960)))
    (+ (length r) (logand #xffff (aref r 100)))))

(row9 "seq9/remove-f64-key-count" 400
  (let ((r (remove 0d0 *sq9-f64* :key #'abs :count 8 :test #'=)))
    (+ (length r) (fdigest9 (aref r 0)))))

(row9 "seq9/remove-duplicates-base-string" 400
  (let ((r (remove-duplicates *sq9-bstr*)))
    (sdigest9 r)))

(row9 "seq9/remove-duplicates-wide-string" 400
  (let ((r (remove-duplicates *sq9-wstr*)))
    (sdigest9 r)))

(row9 "seq9/delete-duplicates-u8-vec" 400
  (let ((r (delete-duplicates (copy-seq *sq9-u8*))))
    (+ (length r) (aref r 0) (aref r (1- (length r))))))

(row9 "seq9/remove-duplicates-alist-key" 300
  (let ((r (remove-duplicates *sq9-alist* :key #'car)))
    (+ (length r) (caar r))))

(row9 "seq9/every-3-lists-early-exit" 3000
  (if (every #'< *sq9-l1* *sq9-l2* *sq9-l3*) 1 (+ 2 s)))

(row9 "seq9/some-3-vectors-full-scan" 400
  (if (some (lambda (a b c) (= (+ a b) c)) *sq9-v1* *sq9-v2* *sq9-v3*) 1 0))

(row9 "seq9/notevery-2-lists-early-exit" 3000
  (if (notevery #'< *sq9-l1* *sq9-l2*) (+ 1 s) 0))

;;; ============================================================================
;;; 8. Sorting & Merging Specialized Vectors & Wide Strings (sort9/)
;;; ============================================================================

(defparameter *st9-wstr*
  (let ((str (make-string 1024 :element-type 'character)))
    (dotimes (i 1024 str)
      (setf (char str i) (code-char (+ 33 (mod (* (+ i 7) 193) 90)))))))
(defparameter *st9-bstr*
  (let ((str (make-string 1024 :element-type 'base-char)))
    (dotimes (i 1024 str)
      (let ((k (mod (* (+ i 5) 137) 52)))
        (setf (char str i) (code-char (if (< k 26) (+ 65 k) (+ 97 (- k 26)))))))))
(defparameter *st9-u8*
  (let ((v (make-array 2048 :element-type '(unsigned-byte 8))))
    (dotimes (i 2048 v) (setf (aref v i) (logand (* (+ i 13) 73) 255)))))
(defparameter *st9-s32*
  (let ((v (make-array 1024 :element-type '(signed-byte 32))))
    (dotimes (i 1024 v) (setf (aref v i) (- (mod (* (+ i 17) 3571) 100000) 50000)))))
(defparameter *st9-u64*
  (let ((v (make-array 1024 :element-type '(unsigned-byte 64))))
    (dotimes (i 1024 v)
      (setf (aref v i) (logand #xffffffffffffffff (* (+ i 19) #x9e3779b97f4a7c15))))))
(defparameter *st9-f64-a*
  (let ((v (make-array 1024 :element-type 'double-float)))
    (dotimes (i 1024 v) (setf (aref v i) (float (* i 2) 1d0)))))
(defparameter *st9-f64-b*
  (let ((v (make-array 1024 :element-type 'double-float)))
    (dotimes (i 1024 v) (setf (aref v i) (float (1+ (* i 2)) 1d0)))))
(defparameter *st9-u32-a*
  (let ((v (make-array 1024 :element-type '(unsigned-byte 32))))
    (dotimes (i 1024 v) (setf (aref v i) (* i 3)))))
(defparameter *st9-u32-b*
  (let ((v (make-array 1024 :element-type '(unsigned-byte 32))))
    (dotimes (i 1024 v) (setf (aref v i) (+ 1 (* i 3))))))
(defparameter *st9-str-a*
  (sort (copy-seq *st9-bstr*) #'char<))
(defparameter *st9-str-b*
  (sort (copy-seq *st9-bstr*) #'char<))

(row9 "sort9/sort-wide-string-char<" 150
  (let ((r (sort (copy-seq *st9-wstr*) #'char<)))
    (sdigest9 r)))

(row9 "sort9/sort-base-string-char-lessp" 150
  (let ((r (sort (copy-seq *st9-bstr*) #'char-lessp)))
    (+ (char-code (char-upcase (char r 0))) (char-code (char-upcase (char r 1023))))))

(row9 "sort9/stable-sort-u8-vec" 150
  (let ((r (stable-sort (copy-seq *st9-u8*) #'<)))
    (+ (aref r 0) (aref r 1024) (aref r 2047))))

(row9 "sort9/sort-s32-vec" 150
  (let ((r (sort (copy-seq *st9-s32*) #'<)))
    (logand #xffffff (+ (aref r 0) (aref r 512) (aref r 1023)))))

(row9 "sort9/sort-u64-vec" 150
  (let ((r (sort (copy-seq *st9-u64*) #'<)))
    (logand #xffffff (+ (aref r 0) (aref r 512) (aref r 1023)))))

(row9 "sort9/merge-f64-vectors" 250
  (let ((r (merge '(simple-array double-float (*)) (copy-seq *st9-f64-a*) (copy-seq *st9-f64-b*) #'<)))
    (fdigest9 (+ (aref r 0) (aref r 1024) (aref r 2047)))))

(row9 "sort9/merge-u32-vectors" 250
  (let ((r (merge '(simple-array (unsigned-byte 32) (*)) (copy-seq *st9-u32-a*) (copy-seq *st9-u32-b*) #'<)))
    (logand #xffffff (+ (aref r 0) (aref r 1024) (aref r 2047)))))

(row9 "sort9/merge-strings" 250
  (let ((r (merge 'string (copy-seq *st9-str-a*) (copy-seq *st9-str-b*) #'char<)))
    (sdigest9 r)))

;;; ============================================================================
;;; 9. Streams & Bulk I/O (io9/)
;;; ============================================================================

(defparameter *io9-char-list* (loop for i below 2048 collect (code-char (+ 65 (mod i 26)))))
(defparameter *io9-byte-list* (loop for i below 2048 collect (logand i 255)))
(defparameter *io9-str2k* (coerce *io9-char-list* 'string))
(defparameter *io9-adj-str*
  (let ((s (make-array 2048 :element-type 'character :adjustable t :fill-pointer 0)))
    (dotimes (i 2048 s) (vector-push-extend (code-char (+ 65 (mod i 26))) s))))
(defparameter *io9-lines-text*
  (with-output-to-string (out)
    (dotimes (i 120)
      (format out "line-~4,'0D-payload-abcdefghij-0123456789-xyz~%" i))))
(defparameter *io9-bin-path* (adv9-tmp "io9-bin.dat"))
(defparameter *io9-txt1-path* (adv9-tmp "io9-txt1.dat"))
(defparameter *io9-txt2-path* (adv9-tmp "io9-txt2.dat"))
(defparameter *io9-out-path* (adv9-tmp "io9-out.dat"))
(defparameter *io9-ub8-buf* (make-array 4096 :element-type '(unsigned-byte 8) :initial-element 0))

(with-open-file (out *io9-bin-path* :direction :output :element-type '(unsigned-byte 8)
                                    :if-exists :supersede :if-does-not-exist :create)
  (let ((buf (make-array 16384 :element-type '(unsigned-byte 8))))
    (dotimes (i 16384) (setf (aref buf i) (logand (+ i 7) 255)))
    (write-sequence buf out)))
(with-open-file (out *io9-txt1-path* :direction :output :if-exists :supersede :if-does-not-exist :create)
  (write-string *io9-lines-text* out))
(with-open-file (out *io9-txt2-path* :direction :output :if-exists :supersede :if-does-not-exist :create)
  (write-string *io9-lines-text* out))

(row9 "io9/read-sequence-char-list" 120
  (let ((dst (make-list 2048 :initial-element #\Space)))
    (with-input-from-string (in *io9-str2k*)
      (let ((n (read-sequence dst in)))
        (+ n (char-code (first dst)) (char-code (car (last dst))))))))

(row9 "io9/write-sequence-char-list" 120
  (let ((out (with-output-to-string (s)
               (write-sequence *io9-char-list* s))))
    (sdigest9 out)))

(row9 "io9/read-write-sequence-byte-list-file" 60
  (let ((dst (make-list 2048 :initial-element 0)))
    (with-open-file (out *io9-out-path* :direction :output :element-type '(unsigned-byte 8)
                                        :if-exists :supersede :if-does-not-exist :create)
      (write-sequence *io9-byte-list* out))
    (with-open-file (in *io9-out-path* :direction :input :element-type '(unsigned-byte 8))
      (let ((n (read-sequence dst in)))
        (+ n (first dst) (car (last dst)))))))

(row9 "io9/read-sequence-direction-io-ub8" 150
  (with-open-file (f *io9-bin-path* :direction :io :element-type '(unsigned-byte 8) :if-exists :overwrite)
    (let ((buf *io9-ub8-buf*) (acc 0))
      (dotimes (r 4 acc)
        (let ((n (read-sequence buf f)))
          (setq acc (logand #xffffff (+ acc n (aref buf 0) (aref buf (1- n))))))))))

(row9 "io9/read-line-echo-stream" 80
  (let ((acc 0))
    (with-input-from-string (in *io9-lines-text*)
      (with-output-to-string (echo-out)
        (let ((es (make-echo-stream in echo-out)))
          (loop for line = (read-line es nil nil)
                while line do (incf acc (length line))))))
    acc))

(row9 "io9/read-line-concatenated-files" 60
  (let ((acc 0))
    (with-open-file (f1 *io9-txt1-path* :direction :input)
      (with-open-file (f2 *io9-txt2-path* :direction :input)
        (let ((cs (make-concatenated-stream f1 f2)))
          (loop for line = (read-line cs nil nil)
                while line do (incf acc (length line))))))
    acc))

(row9 "io9/read-line-after-unread-char" 80
  (let ((acc 0))
    (with-open-file (f *io9-txt1-path* :direction :input)
      (loop for ch = (read-char f nil nil)
            while ch do
              (unread-char ch f)
              (let ((line (read-line f nil nil)))
                (when line (incf acc (length line))))))
    acc))

(row9 "io9/write-string-adjustable-to-sos" 250
  (let ((out (with-output-to-string (st)
               (dotimes (i 4) (write-string *io9-adj-str* st)))))
    (sdigest9 out)))

(row9 "io9/write-string-adjustable-to-file" 10
  (with-open-file (out *io9-out-path* :direction :output :if-exists :supersede :if-does-not-exist :create)
    (dotimes (i 32) (write-string *io9-adj-str* out)))
  (+ 65536 s))

;;; ============================================================================
;;; 10. Printer, PPRINT & FORMATTER (print9/)
;;; ============================================================================

(defparameter *p9-items*
  (coerce (loop for i below 64 collect
                (case (logand i 3)
                  (0 (* i 17))
                  (1 (intern (format nil "SYM9-~D" (logand i 15))))
                  (2 (format nil "str-~D" i))
                  (t (- (* i 31)))))
          'vector))
(defparameter *p9-list200*
  (loop for i below 200 collect (if (evenp i) i (intern (format nil "P9-~D" (mod i 23))))))
(defparameter *p9-names* #("alpha" "beta" "gamma" "delta" "epsilon" "zeta" "eta" "theta"))
(defparameter *p9-fmt-fn*
  (formatter "item=~10A kind=~[alpha~;beta~;gamma~;delta~] count=~D item~P ch=~C roman=~@R~%"))
(defparameter *p9-dyn-ctrl*
  (concatenate 'string "k=" "~D" " name=" "~10A" " val=" "~$" "~%"))

(row9 "print9/write-stream-keyword-loop" 150
  (let ((out (with-output-to-string (st)
               (dotimes (i 128)
                 (write (svref *p9-items* (logand (+ i s) 63)) :stream st)
                 (write-char #\Space st)))))
    (sdigest9 out)))

(row9 "print9/pprint-fill-200" 60
  (let ((out (with-output-to-string (st)
               (let ((*print-right-margin* 72) (*print-pretty* t))
                 (pprint-fill st *p9-list200*)))))
    (sdigest9 out)))

(row9 "print9/pprint-linear-200" 60
  (let ((out (with-output-to-string (st)
               (let ((*print-right-margin* 72) (*print-pretty* t))
                 (pprint-linear st *p9-list200*)))))
    (sdigest9 out)))

(row9 "print9/pprint-tabular-200" 60
  (let ((out (with-output-to-string (st)
               (let ((*print-right-margin* 72) (*print-pretty* t))
                 (pprint-tabular st *p9-list200* t nil 10)))))
    (sdigest9 out)))

(row9 "print9/formatter-rich-directives" 200
  (let ((out (with-output-to-string (st)
               (dotimes (i 16)
                 (funcall *p9-fmt-fn* st
                          (svref *p9-names* (logand (+ i s) 7))
                          (logand (+ i s) 3)
                          (+ 1 (mod (+ i s) 5))
                          (+ 1 (mod (+ i s) 5))
                          (code-char (+ 65 (logand (+ i s) 15)))
                          (+ 1 (mod (+ (* i 17) s) 99)))))))
    (sdigest9 out)))

(row9 "print9/format-dynamic-control-to-stream" 200
  (let ((ctrl *p9-dyn-ctrl*))
    (let ((out (with-output-to-string (st)
                 (dotimes (i 16)
                   (format st ctrl (+ i s) (svref *p9-names* (logand (+ i s) 7)) (* 1.25d0 (1+ i)))))))
      (sdigest9 out))))

(row9 "print9/format-exponential-and-general" 200
  (let ((out (with-output-to-string (st)
               (dotimes (i 16)
                 (let ((x (* (1+ i) 1.375d-3 (expt 10d0 (mod (+ i s) 9)))))
                   (format st "~,4E ~,4G " x x))))))
    (sdigest9 out)))

;;; ============================================================================
;;; 11. Runtime SUBTYPEP, TYPEP & Raw-Slot DEFSTRUCT (type9/)
;;; ============================================================================

(defparameter *t9-specs*
  (vector 'fixnum 'integer 'real 'number 'string 'simple-base-string 'cons 'list
          '(or fixnum string symbol)
          '(and integer (not (integer -10 10)))
          '(integer 0 65535)
          '(integer -1000 1000)
          '(unsigned-byte 64)
          '(signed-byte 64)
          '(member :a :b :c :d :e)
          '(simple-array (unsigned-byte 8) (*))
          '(array (unsigned-byte 8) (*))
          '(cons (integer 0 100) list)
          'c9-b0 'c9-b2))

(defparameter *t9-vals*
  (vector 0 42 -500 (1+ most-positive-fixnum) "hello" :c :z '(5 6)
          (make-array 4 :element-type '(unsigned-byte 8) :initial-element 1)
          *c9-b2* 3.5d0 nil))

(defstruct t9-base
  (tag 0 :type fixnum)
  (x 0d0 :type double-float)
  (y 0d0 :type double-float))

(defstruct (t9-rec (:include t9-base))
  (bits 0 :type (unsigned-byte 64))
  (z 0d0 :type double-float))

(defparameter *t9-recs-a*
  (coerce (loop for i below 64 collect
                (make-t9-rec :tag i :x (float i 1d0) :y (float (* i 2) 1d0)
                             :bits (+ #x1000000000000000 i) :z (float (* i 3) 1d0)))
          'vector))
(defparameter *t9-recs-b*
  (coerce (loop for i below 64 collect
                (make-t9-rec :tag i :x (float i 1d0) :y (float (* i 2) 1d0)
                             :bits (+ #x1000000000000000 i) :z (float (* i 3) 1d0)))
          'vector))
(defparameter *t9-eqp-ht*
  (let ((ht (make-hash-table :test 'equalp :size 128)))
    (dotimes (i 64 ht) (setf (gethash (svref *t9-recs-a* i) ht) (* i 11)))))

(row9 "type9/runtime-subtypep-compound" 300
  (let ((specs *t9-specs*) (acc 0))
    (dotimes (i 20 acc)
      (let ((a (svref specs i))
            (b (svref specs (mod (+ i s 3) 20))))
        (multiple-value-bind (sub cert) (subtypep a b)
          (incf acc (+ (if sub 2 0) (if cert 1 0))))))))

(row9 "type9/runtime-typep-or-and-member" 1500
  (let ((vals *t9-vals*)
        (s-or (svref *t9-specs* 8))
        (s-and (svref *t9-specs* 9))
        (s-mem (svref *t9-specs* 14))
        (acc 0))
    (dotimes (i 12 acc)
      (let ((v (svref vals i)))
        (when (typep v s-or) (incf acc 1))
        (when (typep v s-and) (incf acc 2))
        (when (typep v s-mem) (incf acc 4))))))

(row9 "type9/runtime-typep-u64-s64" 2000
  (let ((vals *t9-vals*)
        (su (svref *t9-specs* 12))
        (ss (svref *t9-specs* 13))
        (acc 0))
    (dotimes (i 12 acc)
      (let ((v (svref vals i)))
        (when (typep v su) (incf acc 1))
        (when (typep v ss) (incf acc 2))))))

(row9 "type9/raw-struct-equalp" 10000
  (if (equalp (svref *t9-recs-a* s) (svref *t9-recs-b* s)) 1 0))

(row9 "type9/raw-struct-equalp-gethash" 8000
  (gethash (svref *t9-recs-b* s) *t9-eqp-ht* 0))

(row9 "type9/raw-struct-copy-structure" 10000
  (let ((c (copy-t9-rec (svref *t9-recs-a* s))))
    (logand #xffffff (+ (t9-rec-tag c) (truncate (t9-rec-z c))))))

;;; ============================================================================
;;; 12. EVAL of Rich Forms & GENSYM (eval9/)
;;; ============================================================================

(row9 "eval9/eval-multiple-value-bind" 80
  (eval `(multiple-value-bind (q r) (floor ,(+ s 100) 7)
           (+ (* q 3) r))))

(row9 "eval9/eval-dotimes-loop" 80
  (eval `(let ((acc 0))
           (dotimes (i 8 acc)
             (setq acc (+ acc i ,s))))))

(row9 "eval9/eval-dolist-loop" 80
  (eval `(let ((acc 0))
           (dolist (x '(1 2 3 4 5 6 7 8) acc)
             (setq acc (+ acc (* x ,s)))))))

(row9 "eval9/eval-block-return-from" 80
  (eval `(block b9
           (let ((x ,s))
             (when (> x 10) (return-from b9 (+ x 100)))
             (+ x 1)))))

(row9 "eval9/eval-tagbody-go" 80
  (eval `(let ((i 0) (acc 0))
           (tagbody
            top
              (when (>= i 6) (go done))
              (setq acc (+ acc i ,s))
              (setq i (+ i 1))
              (go top)
            done)
           acc)))

(row9 "eval9/eval-labels-recursive" 80
  (eval `(labels ((fact (n acc)
                    (if (<= n 1) acc (fact (- n 1) (* acc n)))))
           (fact ,(+ 3 (logand s 3)) 1))))

(row9 "eval9/eval-catch-throw" 80
  (eval `(catch 'c9
           (let ((x ,s))
             (when (evenp x) (throw 'c9 (+ x 50)))
             (+ x 5)))))

(row9 "eval9/eval-simple-loop" 80
  (eval `(loop for i from 1 to 6 sum (+ i ,s))))

(row9 "eval9/gensym-tight-loop" 300
  (let ((*gensym-counter* 0) (acc 0))
    (dotimes (i 128 acc)
      (let ((g (gensym "V")))
        (incf acc (length (symbol-name g)))))))

;;; ============================================================================
;;; 13. Numeric Edge Cases: FTRUNCATE, 2-arg LOG, Single EXPT, LCM, CIS (num9/)
;;; ============================================================================

(defparameter *n9-dvals*
  (coerce (loop for i below 64 collect (* (if (evenp i) 1d0 -1d0) (+ 1.25d0 (* i 7.3d0)))) 'vector))
(defparameter *n9-huge-d*
  (coerce (loop for i below 64 collect (* (if (evenp i) 1d30 -1d30) (1+ (* 0.1d0 i)))) 'vector))
(defparameter *n9-fvals*
  (coerce (loop for i below 64 collect (float (+ 1.05f0 (* 0.03f0 i)) 1f0)) 'vector))
(defparameter *n9-bigs*
  (coerce (loop for i below 64 collect (dense9 512 (+ 17 i))) 'vector))
(defparameter *n9-bigs2*
  (coerce (loop for i below 64 collect (dense9 512 (+ 97 (* i 3)))) 'vector))
(defparameter *n9-small-d*
  (coerce (loop for i below 64 collect (/ (float (+ 1 (* i 13)) 1d0) 97d0)) 'vector))

(row9 "num9/ftruncate-2arg-double" 15000
  (multiple-value-bind (q r) (ftruncate (svref *n9-dvals* s) 3.5d0)
    (logand #xffffff (+ (fdigest9 q) (* 31 (fdigest9 r))))))

(row9 "num9/fceiling-2arg-huge-double" 10000
  (multiple-value-bind (q r) (fceiling (svref *n9-huge-d* s) 3.0d0)
    (logand #xffffff (+ (fdigest9 q) (* 31 (fdigest9 r))))))

(row9 "num9/fround-2arg-double" 15000
  (multiple-value-bind (q r) (fround (svref *n9-dvals* s) 2.75d0)
    (logand #xffffff (+ (fdigest9 q) (* 31 (fdigest9 r))))))

(row9 "num9/log-2arg-single-float" 15000
  (fdigest9 (log (svref *n9-fvals* s) 2.0f0)))

(row9 "num9/log-2arg-fixnum-base2" 15000
  (fdigest9 (log (+ 1000 (* s 73)) 2)))

(row9 "num9/log-2arg-bignum-base10" 4000
  (fdigest9 (log (svref *n9-bigs* s) 10)))

(row9 "num9/expt-single-float-fixnum" 15000
  (fdigest9 (expt (svref *n9-fvals* s) (+ 5 (logand s 7)))))

(row9 "num9/lcm-2arg-fixnum" 25000
  (logand #xffffff (lcm (+ 12 (* s 7)) (+ 18 (* s 5)))))

(row9 "num9/lcm-2arg-bignum" 300
  (fold9 (lcm (svref *n9-bigs* s) (svref *n9-bigs2* s))))

(row9 "num9/cis-double-float" 15000
  (let ((z (cis (svref *n9-small-d* s))))
    (logand #xffffff (+ (fdigest9 (realpart z)) (* 31 (fdigest9 (imagpart z)))))))

(row9 "num9/rational-double-float" 15000
  (let ((r (rational (svref *n9-small-d* s))))
    (logand #xffffff (+ (fold9 (numerator r)) (* 17 (fold9 (denominator r)))))))

(row9 "num9/rationalize-double-float" 6000
  (let ((r (rationalize (svref *n9-small-d* s))))
    (logand #xffffff (+ (fold9 (numerator r)) (* 17 (fold9 (denominator r)))))))

;;; ============================================================================
;;; 14. GC Write-Barrier & Old-Gen Mutation Patterns (gc9/)
;;; ============================================================================

(defparameter *gc9-big-sv* (make-array (* 2 1024 1024) :initial-element nil))
(defparameter *gc9-window* (make-array 8192 :initial-element nil))

(declaim (notinline gc9-churn))
(defun gc9-churn (n seed)
  (let ((acc seed))
    (dotimes (i n acc)
      (let ((c (cons i (cons (+ i seed) nil))))
        (setq acc (logand #xffffff (+ acc (car c) (cadr c))))))))

(row9 "gc9/rotating-old-gen-pages-write-barrier" 8
  (let ((a *gc9-big-sv*) (acc 0))
    (declare (type simple-vector a))
    (dotimes (r 8 acc)
      (let ((base (if (evenp r) 0 (* 1024 1024))))
        (dotimes (p 512)
          (let ((idx (+ base (ash p 11) (logand (+ s r) 7))))
            (setf (svref a idx) (cons p (+ s r)))))
        (setq acc (logand #xffffff (+ acc (gc9-churn 12000 (+ s r)))))
        (dotimes (p 512)
          (let ((idx (+ base (ash p 11) (logand (+ s r) 7))))
            (incf acc (car (svref a idx)))
            (setf (svref a idx) nil)))))))

(row9 "gc9/sparse-old-gen-young-ptr-scan" 8
  (let ((a *gc9-big-sv*) (acc 0))
    (declare (type simple-vector a))
    (dotimes (p 1024)
      (setf (svref a (ash p 11)) (cons p s)))
    (dotimes (r 6)
      (setq acc (logand #xffffff (+ acc (gc9-churn 14000 (+ s r)))))
      (dotimes (p 64)
        (let ((idx (ash (+ (* r 64) p) 11)))
          (setf (svref a idx) (cons (+ p r) s)))))
    (dotimes (p 1024 (logand #xffffff acc))
      (incf acc (car (svref a (ash p 11))))
      (setf (svref a (ash p 11)) nil))))

(row9 "gc9/sliding-window-medium-lived" 20
  (let ((w *gc9-window*) (acc 0))
    (declare (type simple-vector w))
    (dotimes (i 16384 (logand #xffffff acc))
      (let ((slot (logand i 8191))
            (obj (list i (+ i s) (cons i s))))
        (let ((old (svref w slot)))
          (when old (incf acc (car old))))
        (setf (svref w slot) obj)))))

;;; Run all registered round 9 benchmarks
(dolist (entry (nreverse *adv-benches*))
  (adv-run (car entry) (cdr entry)))
