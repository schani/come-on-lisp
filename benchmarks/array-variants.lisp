;;;; Retained allocations and runtime inputs for array shape queries.
(defpackage #:array-variants (:use #:cl))
(in-package #:array-variants)

(defvar *retained* (make-array 128))

(defun retain-arrays (matrixp)
  (let ((sum 0))
    (dotimes (i 2000000 sum)
      (let ((slot (logand i 127)))
        (setf (svref *retained* slot)
              (if matrixp (make-array '(4 4) :initial-element i)
                  (make-array 10 :element-type 'fixnum :initial-element i)))
        (incf sum (row-major-aref (svref *retained* slot) 3))))))

(defun query-shapes (arrays)
  (let ((sum 0))
    (dotimes (i 10000000 sum)
      (let ((a (svref arrays (logand i 1))))
        (incf sum (+ (array-rank a) (array-dimension a 2)))))))

(defun measure (name fn input expected)
  (let ((best most-positive-fixnum))
    (dotimes (pass 4)
      (let* ((start (get-internal-real-time))
             (result (funcall fn input))
             (elapsed (- (get-internal-real-time) start)))
        (assert (= result expected))
        (when (plusp pass) (setf best (min best elapsed)))))
    (format t "~&~A ~,3F ms ~D~%" name (/ (* best 1000d0) internal-time-units-per-second) expected)))

(measure "retained-fixnum-vectors" #'retain-arrays nil 1999999000000)
(measure "retained-matrices" #'retain-arrays t 1999999000000)
(measure "dynamic-rank-and-dimension" #'query-shapes
         (vector (make-array '(3 4 5)) (make-array '(4 3 7 1))) 95000000)
