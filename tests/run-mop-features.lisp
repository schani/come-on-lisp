(in-package #:cl-user)

(defparameter *mop-test-root*
  (truename (make-pathname :directory (butlast (pathname-directory *load-truename*))
                          :name nil :type nil :defaults *load-truename*)))

(defun mop-runner-fatal (condition)
  (format *error-output* "~&MOP runner error: ~A~%" condition)
  (finish-output *error-output*)
  (cl-user::quit 1))

(handler-case
    (load (merge-pathnames "external/quicklisp/setup.lisp" *mop-test-root*))
  (error (condition) (mop-runner-fatal condition)))

(handler-case
    (progn
      (pushnew (merge-pathnames "external/mop-features/" *mop-test-root*)
               asdf:*central-registry* :test #'equal)
      (ql:quickload :closer-mop :silent t)
      ;; Quicklisp cannot fetch lw-compat on COL. The suite only uses this macro.
      (unless (or (find-package :lispworks) (asdf:find-system :lw-compat nil))
        (asdf:defsystem #:lw-compat)
        (defpackage #:lispworks
          (:use #:cl)
          (:export #:with-unique-names))
        (eval (read-from-string
               "(defmacro lispworks:with-unique-names (names &body body)
                  \`(let ,(loop for name in names
                               collect \`(,name (gensym ,(symbol-name name))))
                     ,@body))")))
      (asdf:load-system :mop-feature-tests))
  (error (condition) (mop-runner-fatal condition)))

(defun mop-condition-detail (condition)
  ;; Some COL conditions cannot print their offending metaobject.
  (if (typep condition 'type-error)
      (format nil "TYPE-ERROR (expected ~S, got a value of type ~S)"
              (type-error-expected-type condition)
              (type-of (type-error-datum condition)))
      (or (ignore-errors (format nil "~A" condition))
          (format nil "~S" (type-of condition)))))

(defun run-mop-feature-file (file)
  (let ((name (pathname-name file))
        (errors 0)
        (form-number 0)
        (output *standard-output*))
    (labels ((record-error (condition)
               (incf errors)
               (format output "~&ERROR ~A form ~D -- ~A~%"
                       name form-number (mop-condition-detail condition)))
             (run-form (form)
               ;; LOAD would abandon every subsequent probe after one error.
               (cond ((and (consp form) (eq (car form) 'progn))
                      (mapc #'run-form (cdr form)))
                     ((and (consp form) (eq (car form) 'eval-when))
                      (when (intersection '(:execute :load-toplevel eval load)
                                          (second form))
                        (mapc #'run-form (cddr form))))
                     (t (incf form-number)
                        (handler-case (eval form)
                          (error (condition) (record-error condition)))))))
      (handler-case
          (mop-feature-tests::with-temporary-package ("TEMP")
            (let ((*load-pathname* file)
                  (*load-truename* (truename file))
                  (*standard-output* (make-broadcast-stream))
                  (eof (gensym)))
              (with-open-file (in file)
                (loop for form = (read in nil eof)
                      until (eq form eof)
                      do (run-form form)))))
        (error (condition) (record-error condition))))
    (format t "~&~A file ~A (~D errors)~%" (if (zerop errors) "PASS" "FAIL") name errors)
    (zerop errors)))

(defun run-mop-feature-suite ()
  ;; The suite's native-package default has no COL case.
  (let* ((mop-feature-tests:*mop-package-name* "C2MOP")
         (mop-feature-tests:*mop-features* nil)
         (mop-feature-tests:*mop-structure-leaks* nil)
         (files (sort (directory (merge-pathnames "external/mop-features/tests/*.lisp"
                                                  *mop-test-root*))
                      #'string< :key #'pathname-name))
         (standards mop-feature-tests:*mop-known-standard-features*)
         (extras mop-feature-tests:*mop-known-extra-features*)
         (file-failures 0)
         (passed 0)
         (failed 0)
         (leaks 0))
    (unless files (error "No MOP feature test files found."))
    (dolist (file files)
      (unless (run-mop-feature-file file)
        (incf file-failures)))
    (dolist (feature standards)
      (cond ((member feature mop-feature-tests:*mop-features*)
             (incf passed)
             (format t "~&PASS ~A~%" feature))
            (t
             (incf failed)
             (format t "~&FAIL ~A -- expected acknowledgement, none received~%" feature))))
    ;; Extras can be mutually exclusive and do not affect the exit status.
    (dolist (feature extras)
      (format t "~&~A extra ~A~%"
              (if (member feature mop-feature-tests:*mop-features*) "OBSERVED" "ABSENT")
              feature))
    (dolist (feature (set-difference mop-feature-tests:*mop-features*
                                     (union standards extras)))
      (incf failed)
      (format t "~&FAIL ~A -- unrecognized feature acknowledgement~%" feature))
    (dolist (leak (sort (copy-list mop-feature-tests:*mop-structure-leaks*) #'string<))
      (incf leaks)
      (format t "~&FAIL structure ~A~%" leak))
    (format t "~&Total: ~D features passed, ~D failed. Structure mismatches: ~D~%"
            passed failed leaks)
    (format t "~&Files: ~D completed without errors, ~D had errors~%"
            (- (length files) file-failures) file-failures)
    (finish-output)
    (if (zerop (+ failed leaks file-failures)) 0 1)))

(cl-user::quit
 (handler-case (run-mop-feature-suite)
   (error (condition) (mop-runner-fatal condition))))
