;;;; Adversarial benchmarks: cases where SBCL is furthest ahead of COL.
;;;; Portable; every result is consumed so neither compiler can drop the work.

(in-package #:cl-user)

(defun adv-run (name fn)
  (handler-case
      (progn
        (funcall fn)
        (let ((best nil) (res nil))
          (dotimes (i 3)
            (let* ((t0 (get-internal-real-time))
                   (r (funcall fn))
                   (dt (/ (float (- (get-internal-real-time) t0) 1d0)
                          (/ internal-time-units-per-second 1000d0))))
              (setq res r)
              (when (or (null best) (< dt best)) (setq best dt))))
          (format t "  ~34A ~10,2F ms   ~A~%" name best
                  (let ((s (prin1-to-string res)))
                    (if (> (length s) 30) (subseq s 0 30) s)))))
    (error (e) (format t "  ~34A ERROR ~A~%" name e)))
  (finish-output))

(defvar *adv* nil)
(defmacro defadv (name &body body) `(push (cons ,name (lambda () ,@body)) *adv*))
(defmacro repeat (n form) (let ((r (gensym))) `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

;;; --- Algorithmic: list sequence functions using ELT (O(n^2) / O(n^3)) ---
(defvar *list-2k* (loop for i below 2000 collect (mod (* i 7919) 2003)))
(defvar *list-10k* (loop for i below 10000 collect (mod (* i 7919) 10007)))
(defadv "list/remove-duplicates-2k-x1000" (repeat 1000 (length (remove-duplicates *list-2k*))))
(defadv "list/merge-10k+10k-x200" (repeat 200 (length (merge 'list (copy-list *list-10k*) (copy-list *list-10k*) #'<))))
(defadv "list/reduce-10k-x1000" (repeat 1000 (reduce #'+ *list-10k*)))
(defadv "list/count-if-10k-x1000" (repeat 1000 (count-if #'evenp *list-10k*)))
(defadv "list/map-list-10k-x500" (repeat 500 (length (map 'list #'1+ *list-10k*))))
(defadv "list/replace-10k-x500" (repeat 500 (length (replace (copy-list *list-10k*) *list-10k*))))
(defadv "list/mismatch-10k-x500" (repeat 500 (mismatch *list-10k* (copy-list *list-10k*))))
(defadv "list/position-from-end-10k-x1000" (repeat 1000 (position 0 *list-10k* :from-end t)))
(defadv "list/substitute-10k-x500" (repeat 500 (length (substitute 0 5 *list-10k*))))

;;; --- Bit vectors / strings: element-at-a-time library code ---
(defadv "bitvec/bit-xor-100kbit-x20000"
  (let ((a (make-array 100000 :element-type 'bit :initial-element 1))
        (b (make-array 100000 :element-type 'bit :initial-element 0)))
    (dotimes (i 20000 (count 1 b)) (bit-xor a b b))))
(defadv "str/string-upcase-100ch-x100k"
  (let ((str (make-string 100 :initial-element #\a)) (s 0))
    (dotimes (i 100000 s) (incf s (char-code (char (string-upcase str) (mod i 100)))))))
(defadv "str/sxhash-1000ch-x10k"
  (let ((str (make-string 1000 :initial-element #\x)) (s 0))
    (dotimes (i 10000 s) (setq s (logxor s (sxhash (progn (setf (char str 0) (code-char (+ 65 (mod i 26)))) str)))))))

;;; --- CLOS ---
(defclass adv-pt () ((x :initarg :x :accessor adv-pt-x) (y :initarg :y :accessor adv-pt-y)))
(defgeneric adv-eql (x))
(defmethod adv-eql ((x (eql :a))) 1)
(defmethod adv-eql ((x (eql :b))) 2)
(defmethod adv-eql ((x symbol)) 3)
(defadv "clos/make-instance-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (adv-pt-x (make-instance 'adv-pt :x i :y 2))))))
(defadv "clos/eql-specializer-3M"
  (let ((s 0)) (dotimes (i 1000000 s) (incf s (+ (adv-eql :a) (adv-eql :b) (adv-eql :c))))))
(defadv "clos/setf-accessor-5M"
  (let ((p (make-instance 'adv-pt :x 1 :y 2))) (dotimes (i 5000000 (adv-pt-x p)) (setf (adv-pt-x p) i))))

;;; --- Typed numeric code (unboxed in SBCL) ---
(defun adv-lcg64 (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((h 0)) (declare (type (unsigned-byte 64) h))
    (dotimes (i n h) (setq h (logand #xffffffffffffffff (+ (* h 6364136223846793005) 1442695040888963407))))))
(defadv "num/lcg-ub64-5M" (adv-lcg64 5000000))
(defun adv-2d (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((a (make-array '(300 300) :element-type 'fixnum :initial-element 1)) (s 0))
    (declare (type (simple-array fixnum (300 300)) a) (fixnum s))
    (dotimes (k n s) (dotimes (i 300) (dotimes (j 300) (setq s (logand #xffffff (+ s (aref a i j)))))))))
(defadv "num/2d-fixnum-aref-4.5M" (adv-2d 50))
(defun adv-dsum (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((s 0d0)) (declare (double-float s))
    (dotimes (i n s) (setq s (+ s (* 1.000001d0 (float i 1d0)))))))
(defadv "num/typed-double-sum-10M" (adv-dsum 10000000))
(defun adv-single (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((s 0f0)) (declare (single-float s))
    (dotimes (i n s) (setq s (+ (* s 0.999f0) 1f0)))))
(defadv "num/typed-single-loop-10M" (adv-single 10000000))
(defadv "num/floor-double-1M" (let ((s 0)) (dotimes (i 1000000 s) (incf s (floor (* i 1.7d0))))))
(defadv "num/harmonic-ratio-2000" (let ((s 0)) (loop for i from 1 to 2000 do (incf s (/ 1 i))) (integer-length (denominator s))))
(defadv "num/factorial-3000-x50" (repeat 50 (let ((r 1)) (loop for i from 1 to 3000 do (setq r (* r i))) (integer-length r))))
(defadv "num/random-double-2M"
  (let ((s 0d0) (st (make-random-state nil))) (dotimes (i 2000000 (floor s)) (incf s (random 1d0 st)))))

;;; --- Printer / format / eval ---
(defadv "io/print-double-50k"
  (let ((s 0)) (dotimes (i 50000 s) (incf s (length (prin1-to-string (/ (float i 1d0) 7d0)))))))
(defadv "io/print-bignum-10000-digits-x100" (repeat 100 (length (princ-to-string (expt 10 9999)))))
(defadv "io/format-complex-20k"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (length (format nil "~{~A~^, ~} ~:[no~;yes~] ~8,3F ~R" (list i 2 3) (evenp i) 3.14159d0 i))))))
(defadv "misc/eval-20k" (let ((s 0)) (dotimes (i 20000 s) (incf s (eval `(+ ,i 1 2))))))
(defadv "misc/apply-list-2M" (let ((s 0) (l (list 1 2 3 4))) (dotimes (i 2000000 s) (incf s (apply #'+ i l)))))
(defadv "misc/typep-compound-5M"
  (let ((objs (vector 1 "a" 'b '(1) 1.0 #(1) #\c)) (s 0))
    (dotimes (i 5000000 s) (when (typep (svref objs (mod i 7)) '(or (integer 0 10) (vector t) (member b c))) (incf s)))))

(format t "~&Adversarial benchmarks (~A ~A)~%" (lisp-implementation-type) (lisp-implementation-version))
(dolist (b (reverse *adv*)) (adv-run (car b) (cdr b)))
