;;;; Allocation benchmarks with observable elements and matching initial values.
(in-package #:cl-user)

(defvar *last-garbage-cons* nil)

(defun allocation-string-checksum ()
  (let ((sum 0))
    (dotimes (i 1000000 sum)
      (let ((s (make-string 50 :initial-element #\Space)))
        (incf sum (char-code (char s (mod i 50))))))))

(defun allocation-vector-checksum ()
  (let ((sum 0))
    (dotimes (i 200 sum)
      (incf sum (svref (make-array 100000 :initial-element i) i)))))

(defun allocation-live-checksum ()
  (let ((keep (make-array 1000000)))
    (dotimes (i (length keep)) (setf (svref keep i) (list i i)))
    (dotimes (i 5000000) (setf *last-garbage-cons* (cons i i)))
    (let ((sum (car *last-garbage-cons*)))
      (dotimes (i (length keep) sum)
        (incf sum (cadr (svref keep i)))))))

(dolist (entry '((allocation-string-checksum 32000000)
                 (allocation-vector-checksum 19900)
                 (allocation-live-checksum 500004499999)))
  (destructuring-bind (fn expected) entry
    (let ((best nil))
      (dotimes (trial 4)
        (let* ((start (get-internal-real-time))
               (value (funcall fn))
               (elapsed (- (get-internal-real-time) start)))
          (assert (= value expected))
          (when (and (plusp trial) (or (null best) (< elapsed best)))
            (setf best elapsed))))
      (format t "~&RESULT ~A ~,3F ~D~%" fn (/ (* 1000d0 best) internal-time-units-per-second) expected))))
