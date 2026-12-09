;;;; Adversarial micro-benchmarks: COL vs SBCL
(in-package #:cl-user)

(defvar *adv-sink* nil)
(defvar *adv-only* nil)

(defun adv-now () (get-internal-real-time))

(defun adv-run (name fn)
  (when (or (null *adv-only*) (search *adv-only* name))
    (handler-case
        (progn
          (setq *adv-sink* (funcall fn))
          (let ((best nil) (res nil))
            (dotimes (i 3)
              (let* ((t0 (adv-now)) (r (funcall fn))
                     (dt (/ (float (- (adv-now) t0) 1d0)
                            (/ internal-time-units-per-second 1000d0))))
                (setq res r)
                (when (or (null best) (< dt best)) (setq best dt))))
            (format t "~&RESULT ~A ~,3F ~A~%" name best
                    (let ((s (prin1-to-string res)))
                      (if (> (length s) 40) (subseq s 0 40) s)))))
      (error (e)
        (format t "~&RESULT ~A ERROR ~A~%" name
                (substitute #\Space #\Newline (princ-to-string e)))))
    (finish-output)))

(defmacro defbench (name &body body)
  `(push (cons ,name (lambda () ,@body)) *adv-benches*))
(defvar *adv-benches* nil)

;;; ---------------- floats ----------------
(defun f-dsum (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((s 0d0)) (declare (double-float s))
    (dotimes (i n s) (setq s (+ s (* 1.000001d0 (float i 1d0)))))))
(defbench "float/typed-dsum-10M" (f-dsum 10000000))

(defun f-untyped-sum (n)
  (let ((s 0d0)) (dotimes (i n s) (setq s (+ s (* 0.5d0 i))))))
(defbench "float/untyped-dsum-2M" (f-untyped-sum 2000000))

(defun f-single (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((s 0f0)) (declare (single-float s))
    (dotimes (i n s) (setq s (+ (* s 0.999f0) 1f0)))))
(defbench "float/single-loop-10M" (f-single 10000000))

(defun f-sqrt-sin (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((s 0d0)) (declare (double-float s))
    (dotimes (i n s)
      (let ((x (float i 1d0))) (declare (double-float x))
        (setq s (+ s (sqrt x) (sin x)))))))
(defbench "float/sqrt+sin-2M" (f-sqrt-sin 2000000))

(defun f-darray (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((a (make-array 1000 :element-type 'double-float :initial-element 1d0)))
    (declare (type (simple-array double-float (1000)) a))
    (dotimes (k n (aref a 7))
      (dotimes (i 1000)
        (setf (aref a i) (+ (* (aref a i) 0.5d0) 0.5d0))))))
(defbench "float/darray-update-10k" (f-darray 10000))

(defun f-floor (n)
  (let ((s 0)) (dotimes (i n s) (incf s (floor (* i 1.7d0))))))
(defbench "float/floor-double-1M" (f-floor 1000000))

(defun f-print (n)
  (let ((s 0)) (dotimes (i n s) (incf s (length (prin1-to-string (/ (float i 1d0) 7d0)))))))
(defbench "float/print-double-50k" (f-print 50000))

(defun f-read (n)
  (let ((s 0d0)) (dotimes (i n s) (incf s (read-from-string "3.14159265358979d0")))))
(defbench "float/read-double-50k" (f-read 50000))

;;; ---------------- integers / bignums / ratios ----------------
(defun i-fact (n) (let ((r 1)) (loop for i from 1 to n do (setq r (* r i))) r))
(defbench "bignum/factorial-3000" (integer-length (i-fact 3000)))

(defvar *big-a* (expt 7 5000))
(defvar *big-b* (expt 3 7000))
(defvar *big-c* (expt 3 2000))
(defun i-bigmul (n)
  (let ((a *big-a*) (b *big-b*) (r 0))
    (dotimes (i n (integer-length r)) (setq r (* a b)))))
(defbench "bignum/mul-5000x7000-200" (i-bigmul 200))

(defun i-bigdiv (n)
  (let ((a (* *big-a* *big-b*)) (b *big-c*) (r 0))
    (dotimes (i n (integer-length r)) (setq r (floor a b)))))
(defbench "bignum/floor-big-200" (i-bigdiv 200))

(defbench "bignum/print-10000-digit" (length (princ-to-string (expt 10 9999))))
(defbench "bignum/expt-mod-ish"
  (let ((r 1)) (dotimes (i 200000 r) (setq r (mod (* r 123456789123456789) 1000000000000000000007)))))

(defun i-ratio (n) (let ((s 0)) (loop for i from 1 to n do (incf s (/ 1 i))) (integer-length (denominator s))))
(defbench "ratio/harmonic-2000" (i-ratio 2000))

(defun i-gcd (n) (let ((s 0)) (dotimes (i n s) (incf s (gcd (* i 7919) 1234567)))))
(defbench "int/gcd-1M" (i-gcd 1000000))

(defun i-generic (n)
  (let ((s 0)) (dotimes (i n s) (setq s (logxor s (ash (* i 3) -1) (mod i 7))))))
(defbench "int/generic-arith-5M" (i-generic 5000000))

(defun i-overflow (n)
  (let ((s 0)) (dotimes (i n s) (setq s (+ s most-positive-fixnum)) (setq s (- s most-positive-fixnum -1)))))
(defbench "int/fixnum-overflow-2M" (i-overflow 2000000))

(defun i-truncate (n)
  (declare (fixnum n))
  (let ((s 0)) (declare (fixnum s))
    (dotimes (i n s) (multiple-value-bind (q r) (truncate i 7) (setq s (logand (+ s q r) #xffffff))))))
(defbench "int/truncate-mv-5M" (i-truncate 5000000))

(defun i-ub32 (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((h 2166136261)) (declare (type (unsigned-byte 32) h))
    (dotimes (i n h) (setq h (logand #xffffffff (* (logxor h (logand i 255)) 16777619))))))
(defbench "int/fnv-ub32-10M" (i-ub32 10000000))

(defun i-ub64 (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((h 0)) (declare (type (unsigned-byte 64) h))
    (dotimes (i n h) (setq h (logand #xffffffffffffffff (+ (* h 6364136223846793005) 1442695040888963407))))))
(defbench "int/lcg-ub64-5M" (i-ub64 5000000))

;;; ---------------- CLOS ----------------
(defclass pt () ((x :initarg :x :accessor pt-x) (y :initarg :y :accessor pt-y)))
(defclass pt3 (pt) ((z :initarg :z :accessor pt-z)))
(defgeneric area (s))
(defmethod area ((p pt)) (pt-x p))
(defmethod area ((p pt3)) (+ (call-next-method) (pt-z p)))
(defgeneric collide (a b))
(defmethod collide ((a pt) (b pt)) 1)
(defmethod collide ((a pt3) (b pt)) 2)
(defmethod collide ((a pt) (b pt3)) 3)
(defmethod collide ((a integer) (b pt)) 4)

(defbench "clos/make-instance-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (pt-x (make-instance 'pt :x i :y 2))))))
(defbench "clos/accessor-5M"
  (let ((p (make-instance 'pt :x 1 :y 2)) (s 0)) (dotimes (i 5000000 s) (incf s (pt-x p)))))
(defbench "clos/slot-value-5M"
  (let ((p (make-instance 'pt :x 1 :y 2)) (s 0)) (dotimes (i 5000000 s) (incf s (slot-value p 'y)))))
(defbench "clos/setf-accessor-5M"
  (let ((p (make-instance 'pt :x 1 :y 2))) (dotimes (i 5000000 (pt-x p)) (setf (pt-x p) i))))
(defbench "clos/call-next-method-2M"
  (let ((p (make-instance 'pt3 :x 1 :y 2 :z 3)) (s 0)) (dotimes (i 2000000 s) (incf s (area p)))))
(defbench "clos/multi-dispatch-2M"
  (let ((a (make-instance 'pt)) (b (make-instance 'pt3)) (s 0))
    (dotimes (i 2000000 s) (incf s (collide a b)) (incf s (collide b a)) (incf s (collide 5 a)))))
(defgeneric megamorphic (x))
(defmethod megamorphic ((x integer)) 1)
(defmethod megamorphic ((x string)) 2)
(defmethod megamorphic ((x symbol)) 3)
(defmethod megamorphic ((x cons)) 4)
(defmethod megamorphic ((x float)) 5)
(defmethod megamorphic ((x vector)) 6)
(defmethod megamorphic ((x character)) 7)
(defmethod megamorphic ((x hash-table)) 8)
(defbench "clos/megamorphic-builtin-1M"
  (let ((objs (vector 1 "a" 'b '(1) 1.0 #(1) #\c (make-hash-table))) (s 0))
    (dotimes (i 1000000 s) (dotimes (j 8) (incf s (megamorphic (svref objs j)))))))
(defgeneric eqlspec (x))
(defmethod eqlspec ((x (eql :a))) 1)
(defmethod eqlspec ((x (eql :b))) 2)
(defmethod eqlspec ((x symbol)) 3)
(defbench "clos/eql-specializer-3M"
  (let ((s 0)) (dotimes (i 1000000 s) (incf s (+ (eqlspec :a) (eqlspec :b) (eqlspec :c))))))
(defgeneric with-around (x))
(defmethod with-around ((x pt)) 1)
(defmethod with-around :around ((x pt)) (1+ (call-next-method)))
(defmethod with-around :before ((x pt)) nil)
(defbench "clos/around-before-2M"
  (let ((p (make-instance 'pt :x 1 :y 2)) (s 0)) (dotimes (i 2000000 s) (incf s (with-around p)))))
(defbench "clos/print-object-20k"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (length (prin1-to-string (make-instance 'pt)))))))
(defbench "clos/defclass-redefine-50"
  (dotimes (i 50 t)
    (eval `(defclass dyn-class () ((a :initform ,i) (b))))
    (make-instance 'dyn-class)))

;;; ---------------- structs ----------------
(defstruct sp (x 0 :type fixnum) (y 0))
(defbench "struct/make-2M"
  (let ((s 0)) (dotimes (i 2000000 s) (incf s (sp-x (make-sp :x i :y 1))))))
(defbench "struct/accessor-10M"
  (let ((p (make-sp :x 1)) (s 0)) (dotimes (i 10000000 s) (incf s (sp-x p)))))
(defbench "struct/typep-10M"
  (let ((p (make-sp)) (s 0)) (dotimes (i 10000000 s) (when (typep p 'sp) (incf s)))))
(defbench "struct/copy+equalp-500k"
  (let ((p (make-sp :x 3 :y "abc")) (s 0)) (dotimes (i 500000 s) (when (equalp p (copy-sp p)) (incf s)))))

;;; ---------------- control ----------------
(defvar *dyn* 0)
(defun c-special (n) (let ((s 0)) (dotimes (i n s) (let ((*dyn* i)) (incf s *dyn*)))))
(defbench "ctl/special-bind-5M" (c-special 5000000))
(defun c-catch (n) (let ((s 0)) (dotimes (i n s) (incf s (catch 'tag (throw 'tag i))))))
(defbench "ctl/catch-throw-1M" (c-catch 1000000))
(defun c-block-nonlocal-inner (f) (funcall f))
(defun c-block (n) (let ((s 0)) (dotimes (i n s) (incf s (block b (c-block-nonlocal-inner (lambda () (return-from b i))))))))
(defbench "ctl/nonlocal-return-1M" (c-block 1000000))
(defun c-uwp (n) (let ((s 0)) (dotimes (i n s) (unwind-protect (incf s) (incf s)))))
(defbench "ctl/unwind-protect-5M" (c-uwp 5000000))
(defun c-handler-case (n) (let ((s 0)) (dotimes (i n s) (incf s (handler-case (if (< i 0) (error "x") i) (error () 0))))))
(defbench "ctl/handler-case-noerr-2M" (c-handler-case 2000000))
(defun c-signal (n) (let ((s 0)) (dotimes (i n s) (incf s (handler-case (error "boom ~a" i) (error () 1))))))
(defbench "ctl/signal-error-100k" (c-signal 100000))
(defun c-handler-bind (n)
  (let ((s 0))
    (dotimes (i n s)
      (handler-bind ((warning (lambda (c) (incf s) (muffle-warning c))))
        (warn "w")))))
(defbench "ctl/warn-muffle-50k" (c-handler-bind 50000))
(defun c-mv (n) (let ((s 0)) (dotimes (i n s) (multiple-value-bind (a b c) (values i 1 2) (incf s (+ a b c))))))
(defbench "ctl/values-5M" (c-mv 5000000))
(defun c-mvcall (n) (let ((s 0)) (dotimes (i n s) (incf s (multiple-value-call #'+ (values i 1) (values 2 3))))))
(defbench "ctl/mv-call-2M" (c-mvcall 2000000))
(defun c-closure (n)
  (let ((s 0)) (dotimes (i n s) (let ((f (lambda (x) (+ x i)))) (incf s (funcall f 1))))))
(defbench "ctl/closure-alloc-5M" (c-closure 5000000))
(defun c-tail (n acc) (if (zerop n) acc (c-tail (1- n) (1+ acc))))
(defbench "ctl/self-tail-call-10M" (c-tail 10000000 0))
(defun c-labels (n) (labels ((ev (k) (if (zerop k) t (od (1- k)))) (od (k) (if (zerop k) nil (ev (1- k))))) (ev n)))
#-clisp
(defbench "ctl/mutual-labels-10M" (c-labels 10000000))

;;; ---------------- calling conventions ----------------
(defun k-fn (&key (a 1) (b 2) (c 3)) (+ a b c))
(defbench "call/keyword-args-5M" (let ((s 0)) (dotimes (i 5000000 s) (incf s (k-fn :c i :a 1)))))
(defun o-fn (a &optional (b 2) (c 3)) (+ a b c))
(defbench "call/optional-args-5M" (let ((s 0)) (dotimes (i 5000000 s) (incf s (o-fn i 1)))))
(defun r-fn (&rest xs) (length xs))
(defbench "call/rest-args-5M" (let ((s 0)) (dotimes (i 5000000 s) (incf s (r-fn i 1 2 3)))))
(defbench "call/apply-list-2M" (let ((s 0) (l (list 1 2 3 4))) (dotimes (i 2000000 s) (incf s (apply #'+ i l)))))
(defbench "call/funcall-symbol-5M" (let ((s 0)) (dotimes (i 5000000 s) (incf s (funcall '1+ i)))))
(defun gen-fn (x) (1+ x))
(defbench "call/full-call-20M" (let ((s 0)) (dotimes (i 20000000 s) (setq s (gen-fn s)))))

;;; ---------------- lists / sequences ----------------
(defbench "seq/sort-list-200k"
  (let ((l (loop for i below 200000 collect (mod (* i 7919) 200003)))) (first (sort l #'<))))
(defbench "seq/sort-vector-key-200k"
  (let ((v (coerce (loop for i below 200000 collect (cons (mod (* i 7919) 200003) i)) 'vector)))
    (car (aref (sort v #'< :key #'car) 0))))
(defbench "seq/stable-sort-strings-50k"
  (let ((v (coerce (loop for i below 50000 collect (format nil "k~D" (mod (* i 7919) 50021))) 'vector)))
    (aref (stable-sort v #'string<) 0)))
(defbench "seq/find-key-test-2k"
  (let ((l (loop for i below 2000 collect (cons i i))) (s 0))
    (dotimes (i 2000 s) (incf s (car (find i l :key #'car :test #'=))))))
(defbench "seq/position-vector-5k"
  (let ((v (coerce (loop for i below 5000 collect i) 'simple-vector)) (s 0))
    (dotimes (i 5000 s) (incf s (position i v)))))
(defbench "seq/remove-if-500"
  (let ((l (loop for i below 10000 collect i)) (s 0))
    (dotimes (i 500 s) (incf s (length (remove-if #'evenp l))))))
(defbench "seq/mapcar-reduce-500"
  (let ((l (loop for i below 10000 collect i)) (s 0))
    (dotimes (i 500 s) (incf s (reduce #'+ (mapcar #'1+ l))))))
(defbench "seq/append-reverse-500"
  (let ((l (loop for i below 10000 collect i)) (s 0))
    (dotimes (i 500 s) (incf s (length (reverse (append l l)))))))
(defbench "seq/assoc-equal-strings-1k"
  (let ((al (loop for i below 1000 collect (cons (format nil "key~D" i) i))) (s 0))
    (dotimes (i 1000 s) (incf s (cdr (assoc (format nil "key~D" i) al :test #'equal))))))
(defbench "seq/remove-duplicates-5k"
  (length (remove-duplicates (loop for i below 5000 collect (mod i 2500)))))
(defbench "seq/subseq-concatenate-100k"
  (let ((s 0) (v (make-array 100 :initial-element 1)))
    (dotimes (i 100000 s) (incf s (length (concatenate 'vector (subseq v 10 50) v))))))
(defbench "seq/replace-fill-ub8-10k"
  (let ((a (make-array 10000 :element-type '(unsigned-byte 8) :initial-element 3))
        (b (make-array 10000 :element-type '(unsigned-byte 8))))
    (dotimes (i 1000 (aref b 5)) (replace b a) (fill a (logand i 255)))))
(defbench "seq/loop-collect-5M" (length (loop for i below 5000000 collect i)))
(defbench "seq/nreverse-list-5M"
  (let ((l (loop for i below 1000000 collect i))) (dotimes (i 5 (car l)) (setq l (nreverse l)))))
(defbench "seq/mismatch-search-string"
  (let ((h (make-string 100000 :initial-element #\a)) (s 0))
    (setf (char h 99990) #\b)
    (dotimes (i 20 s) (incf s (search "aab" h)))))
(defbench "seq/every-some-vector"
  (let ((v (make-array 100000 :initial-element 1)) (s 0))
    (dotimes (i 100 s) (when (every #'plusp v) (incf s)) (when (some #'zerop v) (incf s)))))
(defbench "seq/merge-sorted-lists"
  (let ((s 0)) (dotimes (i 50 s) (incf s (length (merge 'list (loop for i below 20000 by 2 collect i) (loop for i from 1 below 20000 by 2 collect i) #'<))))))

;;; ---------------- arrays ----------------
(defbench "array/2d-aref-untyped"
  (let ((a (make-array '(300 300) :initial-element 1)) (s 0))
    (dotimes (k 10 s) (dotimes (i 300) (dotimes (j 300) (incf s (aref a i j)))))))
(defun arr-2d-typed (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((a (make-array '(300 300) :element-type 'fixnum :initial-element 1)) (s 0))
    (declare (type (simple-array fixnum (300 300)) a) (fixnum s))
    (dotimes (k n s) (dotimes (i 300) (dotimes (j 300) (setq s (logand #xffffff (+ s (aref a i j)))))))))
(defbench "array/2d-aref-typed" (arr-2d-typed 50))
(defbench "array/adjustable-vector-push-extend"
  (let ((v (make-array 0 :adjustable t :fill-pointer 0))) (dotimes (i 2000000 (length v)) (vector-push-extend i v))))
(defbench "array/bit-vector-ops"
  (let ((a (make-array 100000 :element-type 'bit :initial-element 1)) (b (make-array 100000 :element-type 'bit :initial-element 0)))
    (dotimes (i 500 (count 1 b)) (bit-xor a b b))))
(defbench "array/sbit-loop"
  (let ((a (make-array 100000 :element-type 'bit)) (s 0))
    (dotimes (k 50 s) (dotimes (i 100000) (setf (sbit a i) (logand i 1)) (incf s (sbit a i))))))
(defbench "array/displaced-aref"
  (let* ((b (make-array 10000 :initial-element 1)) (d (make-array 5000 :displaced-to b :displaced-index-offset 100)) (s 0))
    (dotimes (k 200 s) (dotimes (i 5000) (incf s (aref d i))))))
(defbench "array/svref-untyped-20M"
  (let ((v (make-array 1000 :initial-element 1)) (s 0)) (dotimes (k 20000 s) (dotimes (i 1000) (incf s (svref v i))))))
(defbench "array/row-major-3d"
  (let ((a (make-array '(50 50 50) :initial-element 2)) (s 0))
    (dotimes (k 20 s) (dotimes (i (array-total-size a)) (incf s (row-major-aref a i))))))

;;; ---------------- hash tables ----------------
(defbench "hash/eq-symbols-2M"
  (let ((h (make-hash-table :test 'eq)) (syms (vector 'a 'b 'c 'd 'e 'f 'g 'h)) (s 0))
    (dotimes (i 8) (setf (gethash (svref syms i) h) i))
    (dotimes (i 2000000 s) (incf s (gethash (svref syms (logand i 7)) h)))))
(defbench "hash/equal-strings-200k"
  (let ((h (make-hash-table :test 'equal)) (s 0))
    (dotimes (i 200000) (setf (gethash (format nil "k~D" i) h) i))
    (dotimes (i 200000 s) (incf s (gethash (format nil "k~D" i) h)))))
(defbench "hash/equal-list-keys-100k"
  (let ((h (make-hash-table :test 'equal)) (s 0))
    (dotimes (i 100000) (setf (gethash (list i (1+ i)) h) i))
    (dotimes (i 100000 s) (incf s (gethash (list i (1+ i)) h)))))
(defbench "hash/equalp-100k"
  (let ((h (make-hash-table :test 'equalp)) (s 0))
    (dotimes (i 100000) (setf (gethash (format nil "K~D" i) h) i))
    (dotimes (i 100000 s) (incf s (gethash (format nil "k~D" i) h)))))
(defbench "hash/eql-bignum-keys"
  (let ((h (make-hash-table)) (s 0) (base (expt 2 70)))
    (dotimes (i 100000) (setf (gethash (+ base i) h) i))
    (dotimes (i 100000 s) (incf s (gethash (+ base i) h)))))
(defbench "hash/eql-double-keys-5k"
  (let ((h (make-hash-table)) (s 0))
    (dotimes (i 5000) (setf (gethash (float i 1d0) h) i))
    (dotimes (i 5000 s) (incf s (gethash (float i 1d0) h)))))
(defbench "hash/maphash-remhash"
  (let ((h (make-hash-table)) (s 0))
    (dotimes (i 500000) (setf (gethash i h) i))
    (maphash (lambda (k v) (incf s v) (when (evenp k) (remhash k h))) h)
    (+ s (hash-table-count h))))
(defbench "hash/sxhash-strings"
  (let ((str (make-string 1000 :initial-element #\x)) (s 0)) (dotimes (i 100000 s) (setq s (logxor s (sxhash str))))))

;;; ---------------- strings / chars / streams ----------------
(defbench "str/with-output-to-string-1M-chars"
  (length (with-output-to-string (o) (dotimes (i 1000000) (write-char #\a o)))))
(defbench "str/format-~D-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (length (format nil "~D-~A" i "x"))))))
(defbench "str/format-complex-20k"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (length (format nil "~{~A~^, ~} ~:[no~;yes~] ~8,3F ~R" (list i 2 3) (evenp i) 3.14159d0 i))))))
(defbench "str/format-~R-roman-50k"
  (let ((s 0)) (dotimes (i 50000 s) (incf s (length (format nil "~@R" (1+ (mod i 3999))))))))
(defbench "str/princ-to-string-int-500k"
  (let ((s 0)) (dotimes (i 500000 s) (incf s (length (princ-to-string i))))))
(defbench "str/parse-integer-500k"
  (let ((s 0)) (dotimes (i 500000 s) (incf s (parse-integer "1234567")))))
(defbench "str/string-upcase-100k"
  (let ((str (make-string 100 :initial-element #\a)) (s 0)) (dotimes (i 100000 s) (incf s (length (string-upcase str))))))
(defbench "str/string=-10M"
  (let ((a (copy-seq "hello world foo")) (b (copy-seq "hello world foo")) (s 0)) (dotimes (i 2000000 s) (when (string= a b) (incf s)))))
(defbench "str/char-loop-schar"
  (let ((str (make-string 10000 :initial-element #\b)) (s 0))
    (dotimes (k 1000 s) (dotimes (i 10000) (when (char= (schar str i) #\b) (incf s))))))
(defbench "str/concatenate-string-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (length (concatenate 'string "foo" "barbaz" "q"))))))
(defbench "str/string-stream-read-line"
  (let ((txt (with-output-to-string (o) (dotimes (i 50000) (format o "line number ~D~%" i)))) (s 0))
    (dotimes (k 5 s) (with-input-from-string (in txt) (loop for l = (read-line in nil) while l do (incf s (length l)))))))
(defbench "str/char-upcase-alpha-char-p"
  (let ((s 0)) (dotimes (i 5000000 s) (let ((c (code-char (+ 32 (mod i 90))))) (when (alpha-char-p (char-upcase c)) (incf s))))))
(defbench "str/intern-100k"
  (let ((p (or (find-package "ADV-INTERN") (make-package "ADV-INTERN" :use nil))) (s 0))
    (dotimes (i 100000 s) (incf s (length (symbol-name (intern (format nil "SYM~D" (mod i 5000)) p)))))))

;;; ---------------- reader / printer ----------------
(defbench "io/read-from-string-sexp-20k"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (length (read-from-string "(defun foo (a b &key c) (let ((x 1) (y \"str\")) (+ a b c x #\\a 'sym :kw 1.5)))"))))))
(defbench "io/prin1-sexp-20k"
  (let ((form '(defun foo (a b &key c) (let ((x 1) (y "str")) (+ a b c x #\a 'sym :kw 1.5)))) (s 0))
    (dotimes (i 20000 s) (incf s (length (prin1-to-string form))))))
(defbench "io/pprint-sexp-2k"
  (let ((form '(defun foo (a b &key c) (let ((x 1) (y "str")) (loop for i below 10 collect (+ a b c x i)) (+ a b c x #\a 'sym :kw 1.5)))) (s 0))
    (dotimes (i 2000 s) (incf s (length (with-output-to-string (o) (let ((*print-pretty* t) (*print-right-margin* 40)) (pprint form o))))))))
(defbench "io/file-write-read"
  (let ((path "/tmp/adv-bench-io.txt"))
    (with-open-file (o path :direction :output :if-exists :supersede)
      (dotimes (i 200000) (write-line "some line of text in the file" o)))
    (with-open-file (in path) (loop for l = (read-line in nil) while l count t))))
(defbench "io/file-ub8-write-read"
  (let ((path "/tmp/adv-bench-io.bin"))
    (with-open-file (o path :direction :output :if-exists :supersede :element-type '(unsigned-byte 8))
      (dotimes (i 2000000) (write-byte (logand i 255) o)))
    (with-open-file (in path :element-type '(unsigned-byte 8)) (loop for b = (read-byte in nil) while b sum b))))

;;; ---------------- allocation / GC ----------------
(defbench "gc/cons-churn-20M"
  (let ((s 0)) (dotimes (i 20000000 s) (let ((c (cons i i))) (incf s (car c))))))
(defun gc-tree (d) (if (zerop d) nil (cons (gc-tree (1- d)) (gc-tree (1- d)))))
(defbench "gc/binary-trees-depth20" (progn (gc-tree 20) t))
(defbench "gc/large-live-set"
  (let ((keep (make-array 1000000)))
    (dotimes (i 1000000) (setf (svref keep i) (list i i)))
    (dotimes (i 5000000) (cons i i))
    (length keep)))
(defbench "gc/big-vectors-alloc"
  (let ((s 0)) (dotimes (i 2000 s) (incf s (length (make-array 100000 :initial-element 0))))))
(defbench "gc/string-alloc"
  (let ((s 0)) (dotimes (i 1000000 s) (incf s (length (make-string 50))))))

;;; ---------------- typep / misc runtime ----------------
(defbench "type/typep-complex-5M"
  (let ((objs (vector 1 "a" 'b '(1) 1.0 #(1) #\c)) (s 0))
    (dotimes (i 5000000 s) (when (typep (svref objs (mod i 7)) '(or (integer 0 10) (vector t) (member b c))) (incf s)))))
(defbench "type/subtypep-50k"
  (let ((s 0)) (dotimes (i 50000 s) (when (subtypep '(integer 0 10) '(or (integer -5 20) string)) (incf s)))))
(defbench "type/coerce-list-vector-200k"
  (let ((s 0) (l (list 1 2 3 4 5 6 7 8))) (dotimes (i 200000 s) (incf s (length (coerce l 'vector))))))
(defbench "misc/equal-deep-trees"
  (let ((a (gc-tree 16)) (b (gc-tree 16)) (s 0)) (dotimes (i 10 s) (when (equal a b) (incf s)))))
(defbench "misc/symbol-plist-get"
  (let ((s 0)) (setf (get 'adv-sym 'k1) 1 (get 'adv-sym 'k2) 2 (get 'adv-sym 'k3) 3)
    (dotimes (i 5000000 s) (incf s (get 'adv-sym 'k3)))))
(defbench "misc/random-fixnum-5M"
  (let ((s 0) (st (make-random-state nil))) (dotimes (i 5000000 s) (incf s (random 1000 st)))))
(defbench "misc/random-double-2M"
  (let ((s 0d0) (st (make-random-state nil))) (dotimes (i 2000000 s) (incf s (random 1d0 st)))))
(defbench "misc/eval-simple-20k"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (eval `(+ ,i 1 2))))))
(defbench "misc/compile-lambda-200"
  (let ((s 0)) (dotimes (i 200 s) (incf s (funcall (compile nil `(lambda (x) (let ((y (* x ,i))) (if (> y 0) (+ y 1) (- y 1))))) 3)))))
(defbench "misc/macroexpand-loop-5k"
  (let ((s 0)) (dotimes (i 5000 s) (incf s (length (princ-to-string (macroexpand-1 '(loop for i from 0 below 10 when (evenp i) collect i into xs finally (return xs)))))))))
(defbench "misc/destructuring-bind-2M"
  (let ((s 0) (l (list 1 (list 2 3) :k 4))) (dotimes (i 2000000 s) (destructuring-bind (a (b c) &key k) l (incf s (+ a b c k))))))
(defbench "misc/char-code-name-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (length (or (char-name (code-char (mod i 256))) ""))))))

(setq *adv-benches* (nreverse *adv-benches*))
(format t "~&IMPL ~A~%" (lisp-implementation-type))
(dolist (b *adv-benches*) (adv-run (car b) (cdr b)))
(format t "~&DONE~%")
