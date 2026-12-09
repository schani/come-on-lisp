(in-package :maxima)

#+sbcl (defvar *benchmark-gc-count* 0)
#+sbcl (push (lambda () (incf *benchmark-gc-count*)) sb-ext:*after-gc-hooks*)

(defun benchmark-gc-counters ()
  #+col
  (let ((thread (col::thread-sap (col:current-thread))))
    (values (col:mem-ref thread :uint64 col-abi:+th-alloc-bytes+)
            (col:mem-ref thread :uint64 col-abi:+th-gc-count+)
            (col:mem-ref thread :uint64 col-abi:+th-gc-time+)))
  #+sbcl
  (values (sb-ext:get-bytes-consed) *benchmark-gc-count* (* 1000 sb-ext:*gc-real-time*)))

(let ((batch (symbol-function 'test-batch))
      (gate *standard-input*))
  (unwind-protect
       (progn
         (setf (symbol-function 'test-batch)
               (lambda (file &rest args)
                 (format t "~&READY ~A~%" (pathname-name file))
                 (finish-output)
                 (read-line gate)
                 (multiple-value-bind (bytes collections pause) (benchmark-gc-counters)
                   (let ((wall (get-internal-real-time)) (cpu (get-internal-run-time)))
                     (multiple-value-prog1 (apply batch file args)
                       (multiple-value-bind (b c p) (benchmark-gc-counters)
                         (format t "~&FILE ~A ~D ~D ~D ~D ~D ~D~%" (pathname-name file)
                                 (- (get-internal-real-time) wall) internal-time-units-per-second
                                 (- b bytes) (- c collections) (- p pause)
                                 (- (get-internal-run-time) cpu))))))))
         ($run_testsuite))
    (setf (symbol-function 'test-batch) batch)))
