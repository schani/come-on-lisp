;;;; Runtime inputs for the structure, compound type, and APPLY benchmarks.
(defpackage #:type-control-bench (:use #:cl))
(in-package #:type-control-bench)

(defstruct point)
(defstruct (child (:include point)))
(defstruct unrelated)

(defun count-points (objects)
  (let ((count 0))
    (dotimes (pass 2500000 count)
      (dolist (object objects)
        (when (typep object 'point) (incf count))))))

(defun count-matches (objects)
  (let ((count 0))
    (dotimes (pass 714286 count)
      (dolist (object objects)
        (when (typep object '(or (integer 0 10) (vector t) (member b c)))
          (incf count))))))

(defun sum-applied (tail)
  (let ((sum 0))
    (dotimes (i 2000000 sum)
      (incf sum (apply #'+ i tail)))))

(defun measure (name input)
  (let ((expected (funcall name input)) (best nil))
    (dotimes (pass 3)
      (let* ((start (get-internal-real-time))
             (result (funcall name input))
             (ticks (- (get-internal-real-time) start)))
        (assert (eql expected result))
        (when (or (null best) (< ticks best)) (setf best ticks))))
    (format t "~&~A ~,3F ms ~S~%" name (/ (* best 1000d0) internal-time-units-per-second) expected)))

(measure 'count-points (list (make-point) (make-child) (make-unrelated) nil))
(measure 'count-matches (list 1 "a" 'b '(1) 1.0 #(1) #\c))
(measure 'sum-applied (list 1 2 3 4))
