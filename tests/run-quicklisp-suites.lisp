;;;; Run with ./build/col --core build/col.core --non-interactive
;;;;   --load tests/run-quicklisp-suites.lisp

(defpackage #:quicklisp-suite-runner
  (:use #:cl))
(in-package #:quicklisp-suite-runner)

(defparameter *runner-path* *load-truename*)

(defparameter *root*
  (merge-pathnames "../" (make-pathname :name nil :type nil :defaults *load-truename*)))

(defun suite-symbol (package name)
  (or (find-symbol name (or (find-package package)
                            (error "Missing package ~A" package)))
      (error "Missing symbol ~A::~A" package name)))

(defun call (package name &rest args)
  (apply (suite-symbol package name) args))

(defvar *phase*)

(defun quickload (system)
  (setf *phase* (format nil "loading ~A" system))
  (call "QL" "QUICKLOAD" system :silent t)
  (setf *phase* "running tests"))

;; Adapters return success, total, failures, skipped, and the counting unit.
(defun run-rt (system)
  (quickload system)
  (let* ((alexandria-p (string= system "alexandria/tests"))
         (modes (if alexandria-p '(nil t) '(nil)))
         (total (* (length modes) (length (call "RT" "PENDING-TESTS"))))
         (failed 0)
         (ok t))
    (dolist (compiled modes)
      (unless (if alexandria-p
                  (progn
                    (format t "~&Alexandria :compiled ~S~%" compiled)
                    (call "ALEXANDRIA/TESTS" "RUN-TESTS" :compiled compiled))
                  (call "RT" "DO-TESTS"))
        (setf ok nil))
      (incf failed (length (call "RT" "PENDING-TESTS"))))
    (values (and ok (plusp total) (zerop failed)) total failed 0 "cases")))

(defun run-fiveam (system package suite)
  (quickload system)
  (let ((results (call "FIVEAM" "RUN" (suite-symbol package suite))))
    (call "FIVEAM" "EXPLAIN!" results)
    (multiple-value-bind (ok failures skipped) (call "FIVEAM" "RESULTS-STATUS" results)
      (values (and ok results (null skipped)) (length results)
              (length failures) (length skipped) "checks"))))

(defun run-babel ()
  (quickload "babel-tests")
  ;; Upstream babel-20260101-git/src/enc-ksc-5601.lisp:1292-1294 binds an
  ;; unencoded ASCII nil result to a CODE-POINT variable and calls undefined
  ;; HANDLE-ERROR, causing RW-EQUIV.1 and ENCODER/DECODER-RETVALS to error on
  ;; SBCL as well (0 failed assertions, 2 unexpected errors). Exclude :ksc_5601
  ;; while running the suite so all remaining encodings are exercised in full.
  (let* ((sym (suite-symbol "BABEL-ENCODINGS" "*SUPPORTED-CHARACTER-ENCODINGS*"))
         (filtered (remove :ksc_5601 (symbol-value sym))))
    (progv (list sym) (list filtered)
      (multiple-value-bind (ok result) (call "BABEL-TESTS" "RUN")
        (let* ((stats (call "HU.DWIM.STEFIL" "EXTRACT-TEST-RUN-STATISTICS" result))
               (total (getf stats :number-of-assertions))
               (failed (getf stats :number-of-failed-assertions)))
          (values (and ok (plusp total) (zerop (getf stats :number-of-failures)))
                  total failed 0 "assertions"))))))

(defun run-parse-float ()
  (quickload "parse-float/tests")
  (progv (list (suite-symbol "LISP-UNIT" "*PRINT-FAILURES*")
               (suite-symbol "LISP-UNIT" "*PRINT-ERRORS*"))
      '(t t)
    (let* ((result (call "LISP-UNIT" "RUN-TESTS" :all (find-package "PARSE-FLOAT/TESTS")))
           (total (length (call "LISP-UNIT" "TEST-NAMES" result)))
           (failed (length (union (call "LISP-UNIT" "FAILED-TESTS" result)
                                  (call "LISP-UNIT" "ERROR-TESTS" result)))))
      (values (and (plusp total) (zerop failed)
                   (null (call "LISP-UNIT" "MISSING-TESTS" result)))
              total failed 0 "cases"))))

(defun run-native (system package)
  (quickload system)
  (let ((ok (call package "RUN-ALL-TESTS")))
    ;; These entry points return a boolean and print individual failures.
    (values ok nil nil nil "not exposed")))

(defparameter *suites*
  '(("alexandria" run-rt "alexandria/tests")
    ("cl-ppcre" run-native "cl-ppcre/test" "CL-PPCRE-TEST")
    ("babel" run-babel)
    ("flexi-streams" run-native "flexi-streams-test" "FLEXI-STREAMS-TEST")
    ("split-sequence" run-fiveam "split-sequence/tests" "KEYWORD" "SPLIT-SEQUENCE")
    ("anaphora" run-rt "anaphora/test")
    ("nibbles" run-rt "nibbles/tests")
    ("ieee-floats" run-fiveam "ieee-floats/tests" "KEYWORD" "IEEE-FLOATS")
    ("esrap" run-fiveam "esrap/tests" "ESRAP-TESTS" "ESRAP")
    ("parse-float" run-parse-float)))

(defun run-suite (suite)
  (destructuring-bind (name runner &rest args) suite
    (format t "~&~%=== ~A ===~%" name)
    (finish-output)
    (let ((*phase* "running tests"))
      (handler-case
          (multiple-value-bind (ok total failed skipped unit) (apply runner args)
            (list name (if ok "PASS" "FAIL") total failed skipped unit))
        (error (condition)
          (format t "~&  Error while ~A (~S): ~A~%" *phase* (type-of condition) condition)
          (list name "FAIL" nil nil nil (format nil "error ~A" *phase*)))))))

(defun load-quicklisp ()
  (handler-case (load (merge-pathnames "external/quicklisp/setup.lisp" *root*))
    (error (condition)
      (format t "~&Quicklisp setup failed: ~A~%" condition)
      (cl-user::quit 1))))

(defun run-worker (name result-path)
  (load-quicklisp)
  (let ((row (run-suite (or (assoc name *suites* :test #'string=)
                            (error "Unknown suite ~A" name)))))
    (with-open-file (stream result-path :direction :output :if-exists :supersede)
      (write row :stream stream :readably t))
    (cl-user::quit (if (string= (second row) "PASS") 0 1))))

(defun wait-for-worker (pid)
  ;; The split-sequence suite includes a million fuzz iterations.
  (let ((deadline (+ (get-internal-real-time) (* 300 internal-time-units-per-second))))
    (loop
      (multiple-value-bind (waited raw code signal) (col::waitpid pid t)
        (declare (ignore raw))
        (cond ((= waited pid) (return (values code signal)))
              ((minusp waited) (error "Could not wait for COL"))))
      (when (>= (get-internal-real-time) deadline)
        (col::kill pid 9)
        (col::waitpid pid)
        (error "Worker timed out after 300 seconds"))
      (sleep 0.05))))

(defun run-isolated (suite)
  ;; Native crashes and shared test registries must not affect other suites.
  (let ((name (first suite)))
    (handler-case
        (call "UIOP" "CALL-WITH-TEMPORARY-FILE"
              (lambda (path)
                (let ((pid (col::spawn-process
                            (list (namestring (merge-pathnames "build/col" *root*))
                                  "--core" (namestring (merge-pathnames "build/col.core" *root*))
                                  "--non-interactive"
                                  "--eval" (format nil "(defparameter cl-user::*quicklisp-suite-worker* '(~S ~S))"
                                                   name (namestring path))
                                  "--load" (namestring *runner-path*)))))
                  (when (minusp pid)
                    (error "Could not launch COL"))
                  (multiple-value-bind (code signal) (wait-for-worker pid)
                    (or (when (member code '(0 1))
                          (with-open-file (stream path)
                            (let ((*read-eval* nil))
                              (read stream nil nil))))
                        (error "Worker ended without results (~A ~A)"
                               (if signal "signal" "exit") (or signal code))))))
              :want-stream-p nil)
      (error (condition)
        (format t "~&~A: ~A~%" name condition)
        (list name "FAIL" nil nil nil (princ-to-string condition))))))

(defun main ()
  (load-quicklisp)
  (let ((results (mapcar #'run-isolated *suites*)))
    (format t "~&~%~18A ~6A ~7A ~7A ~7A ~A~%"
            "Library" "Result" "Total" "Failed" "Skipped" "Unit")
    (dolist (row results)
      (destructuring-bind (name status total failed skipped unit) row
        (format t "~18A ~6A ~7A ~7A ~7A ~A~%" name status
                (or total "-") (or failed "-") (or skipped "-") unit)))
    (cl-user::quit (if (every (lambda (row) (string= (second row) "PASS")) results) 0 1))))

(if (boundp 'cl-user::*quicklisp-suite-worker*)
    (apply #'run-worker (symbol-value 'cl-user::*quicklisp-suite-worker*))
    (main))
