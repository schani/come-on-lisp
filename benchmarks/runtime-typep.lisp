;;;; Pass type specifiers across a function boundary and consume every test.

(in-package #:cl-user)

(deftype bench-octet () '(integer 0 255))
(defvar *bench-octet-type* 'bench-octet)
(defvar *bench-array-type* '(simple-array double-float (*)))

(defun count-runtime-integers (type)
  (let ((count 0))
    (dotimes (i 2000000 count)
      (when (typep i type) (incf count)))))

(defun count-runtime-arrays (type objects)
  (let ((count 0))
    (dotimes (i 5000000 count)
      (when (typep (svref objects (mod i 4)) type) (incf count)))))

(flet ((measure (name thunk expected)
         (funcall thunk)
         (let ((best nil))
           (dotimes (i 3)
             (let* ((start (get-internal-real-time))
                    (result (funcall thunk))
                    (elapsed (- (get-internal-real-time) start)))
               (assert (= expected result))
               (when (or (null best) (< elapsed best)) (setf best elapsed))))
           (format t "~&RESULT ~A ~,3F ~D~%" name
                   (/ (* 1000d0 best) internal-time-units-per-second) expected))))
  (measure "runtime-deftype" (lambda () (count-runtime-integers *bench-octet-type*)) 256)
  (let ((objects (vector "a" (make-array 3 :element-type 'double-float) #(1) #*101)))
    (measure "runtime-array" (lambda () (count-runtime-arrays *bench-array-type* objects)) 1250000)))
