;;;; Run from the repository root with:
;;;;   ./build/col --core build/col.core --non-interactive --load tests/run-sacla.lisp
;;;; Set SACLA_FILE to a file stem to run one file, SACLA_TRACE to trace forms,
;;;; or SACLA_TIMEOUT_MS to change the worker inactivity limit (default 1000).

(in-package #:cl-user)

(defparameter *sacla-files*
  '("must-condition" "must-array" "must-character" "must-cons"
    "must-data-and-control" "must-do" "must-eval" "must-hash-table"
    "must-loop" "must-package" "must-printer" "must-reader" "must-sequence"
    "must-string" "must-symbol" "should-array" "should-character" "should-cons"
    "should-data-and-control" "should-eval" "should-hash-table" "should-package"
    "should-sequence" "should-string" "should-symbol" "desirable-printer"
    "x-sequence"))

(defparameter *sacla-upstream-bugs*
  '(("must-reader" 1313
     ;; A false #+ consumes the next form. READ-FROM-STRING then signals EOF.
     (handler-case (null (let ((*features* '())) (read-from-string "#+test1 a")))
       (error () nil)))
    ("must-sequence" 44
     ;; ANSI CL allows string literals to be (SIMPLE-ARRAY CHARACTER (*)) rather than
     ;; BASE-STRING (matching SBCL), so displacing a BASE-CHAR array to "0123456789" signals an error.
     (simple-string-p (copy-seq (make-array 3 :displaced-to "0123456789"
                                              :displaced-index-offset 3
                                              :element-type 'base-char))))
    ("should-array" 2
     ;; Strings are arrays, so ADJUSTABLE-ARRAY-P must accept them.
     (progn (handler-case (progn (adjustable-array-p "not-a-symbol"))
              (type-error nil t)
              (error nil nil)
              (:no-error (&rest rest) (declare (ignore rest)) nil))))))

(defun sacla-display (object escape)
  (handler-case
      (let ((*print-circle* t) (*print-readably* nil) (*print-pretty* nil)
            (*print-length* 24) (*print-level* 7))
        (write-to-string object :escape escape))
    (error () "<unprintable>")))

(defun sacla-eval (form condition-tests-p)
  (if condition-tests-p
      ;; Like the upstream driver, don't intercept SIGNAL in must-condition.
      (block evaluated
        (let ((*debugger-hook* (lambda (condition hook)
                                 (declare (ignore hook))
                                 (return-from evaluated (values nil condition)))))
          (values (eval form) nil)))
      (handler-case (values (eval form) nil)
        (error (condition) (values nil condition)))))

(defun sacla-send (message)
  ;; One ASCII line per message, even if a test prints control characters.
  (let* ((printed (write-to-string message :escape t :pretty nil))
         (line (with-output-to-string (out)
                 (loop for char across printed
                       for code = (char-code char)
                       do (if (<= 32 code 126)
                              (write-char char out)
                              (format out "U+~4,'0X" code))))))
    (write-line line)
    (finish-output)))

(defun sacla-worker (name offset index)
  (let* ((directory (merge-pathnames "../external/clisp/sacla-tests/" *load-truename*))
         (path (make-pathname :name name :type "lisp" :defaults directory))
         (*package* (make-package "SACLA-TEST" :use '("CL" "CL-USER")))
         (*readtable* (copy-readtable nil))
         (*print-pretty* nil)
         (condition-tests-p (string= name "must-condition"))
         (eof (gensym)))
    (flet ((read-failure (condition)
             (sacla-send (list :incomplete (sacla-display condition nil)))
             (return-from sacla-worker nil)))
      (let ((input (handler-case (open path)
                     (error (condition) (read-failure condition)))))
        (unwind-protect
             (progn
               (unless (file-position input offset)
                 (sacla-send (list :incomplete (format nil "Cannot seek to offset ~D" offset)))
                 (return-from sacla-worker nil))
               (loop
                 (let ((form (handler-case (read input nil eof)
                               (error (condition) (read-failure condition)))))
                   (when (eq form eof) (return))
                   (sacla-send (list :try (file-position input) (sacla-display form t)))
                   (incf index)
                   (if (some (lambda (bug)
                               (and (string= name (first bug)) (= index (second bug))
                                    (equal form (third bug))))
                             *sacla-upstream-bugs*)
                       (sacla-send '(:skip))
                       (multiple-value-bind (actual condition)
                           (let ((*standard-output* (make-broadcast-stream))
                                 (*error-output* (make-broadcast-stream)))
                             (sacla-eval form condition-tests-p))
                         (sacla-send
                          (list :result
                                (cond (condition (format nil "~A ~A" (type-of condition)
                                                         (sacla-display condition nil)))
                                      ((null actual) "NIL"))))))))
               (sacla-send '(:done)))
          (close input))))))

(defun sacla-worker-args (name offset index)
  (let* ((args (col:command-line-arguments))
         (core (second (member "--core" (rest args) :test #'string=))))
    (append (list (first args))
            (when core (list "--core" core))
            (list "--non-interactive"
                  "--eval" (format nil "(defparameter *sacla-worker* '(~S ~D ~D))" name offset index)
                  "--load" (namestring *load-truename*)))))

(defun sacla-monitor (name offset index timeout receive)
  (multiple-value-bind (reader writer) (col:pipe)
    (unless reader (error "Cannot open SACLA worker pipe"))
    (let ((pid (col:spawn-process (sacla-worker-args name offset index)
                                  :stdout-fd writer :close-fds (list reader writer)))
          (timed-out nil)
          (reaped nil))
      (col:fd-close writer)
      (unwind-protect
           (progn
             (unless (plusp pid) (error "Cannot start SACLA worker"))
             (let ((buffer (make-array 4096 :element-type '(unsigned-byte 8)))
                   (line (make-string-output-stream)))
               (loop
                 ;; POLLIN. HUP also wakes poll, then read drains or returns EOF.
                 (when (zerop (col:poll-fd reader 1 timeout))
                   (setf timed-out t)
                   (return))
                 (let ((count (col:fd-read reader buffer 0 (length buffer))))
                   (unless (plusp count) (return))
                   (dotimes (i count)
                     (let ((byte (aref buffer i)))
                       (if (= byte 10)
                           (let ((*read-eval* nil))
                             (funcall receive (read-from-string
                                               (get-output-stream-string line))))
                           (write-char (code-char byte) line)))))))
             (when timed-out (col:kill pid 9))
             (multiple-value-bind (waited raw code signal) (col:waitpid pid)
               (declare (ignore raw))
               (setf reaped t)
               (cond (timed-out (format nil "TIMEOUT (~D ms)" timeout))
                     ((and (plusp waited) signal) (format nil "CRASH (signal ~D)" signal))
                     ((and (plusp waited) code) (format nil "worker exit ~D" code))
                     (t "worker stopped"))))
        (col:fd-close reader)
        (when (and (plusp pid) (not reaped))
          (col:kill pid 9)
          (col:waitpid pid))))))

(defun sacla-file (name trace timeout)
  (let ((offset 0) (total 0) (failed 0) (skipped 0) (active nil) (complete nil) (problem nil))
    (format t "~&RUN ~A~%" name)
    (finish-output)
    (loop
      (let ((status
              (sacla-monitor
               name offset total timeout
               (lambda (message)
                 (destructuring-bind (kind &rest data) message
                   (ecase kind
                     (:try
                      (setf active (second data) offset (first data))
                      (incf total)
                      (when trace
                        (format t "~&TRY ~A #~D ~A~%" name total active)))
                     (:result
                      (when (first data)
                        (incf failed)
                        (format t "~&FAIL ~A #~D ~A => ~A~%"
                                name total active (first data)))
                      (setf active nil))
                     (:skip
                      (incf skipped)
                      (format t "~&SKIP (upstream SACLA bug) ~A #~D ~A~%" name total active)
                      (setf active nil))
                     (:done (setf complete t))
                     (:incomplete (setf problem (first data)))))))))
        (cond (complete (return))
              (active
               (incf failed)
               (format t "~&FAIL ~A #~D ~A => ~A~%" name total active status)
               (setf active nil)
               ;; Resume at the next form in a fresh image. A dead worker's
               ;; Lisp state cannot be recovered.
               (finish-output))
              (t
               (format t "~&INCOMPLETE ~A after #~D => ~A~%" name total (or problem status))
               (return)))))
    (values (- total skipped) failed skipped complete)))

(defun run-sacla ()
  (let* ((selected (col:getenv "SACLA_FILE"))
         (trace (col:getenv "SACLA_TRACE"))
         (timeout-text (col:getenv "SACLA_TIMEOUT_MS"))
         (timeout (if timeout-text (ignore-errors (parse-integer timeout-text)) 1000))
         (total 0)
         (failed 0)
         (skipped 0)
         (incomplete 0))
    (unless (and timeout (<= 1 timeout #x7fffffff))
      (format t "~&Invalid SACLA_TIMEOUT_MS ~S~%" timeout-text)
      (cl-user::quit 1))
    (when (and selected (not (member selected *sacla-files* :test #'string=)))
      (format t "~&Unknown SACLA_FILE ~S~%" selected)
      (cl-user::quit 1))
    (dolist (name (if selected (list selected) *sacla-files*))
      (multiple-value-bind (count failures skips complete)
          (sacla-file name trace timeout)
        (incf total count)
        (incf failed failures)
        (incf skipped skips)
        (unless complete (incf incomplete))
        (format t "~&RESULT ~A ~D/~D passed, ~D failed, ~D skipped~A~%"
                name (- count failures) count failures skips
                (if complete "" " (incomplete)"))))
    (format t "~&TOTAL ~D/~D passed, ~D failed, ~D skipped, ~D incomplete files~%"
            (- total failed) total failed skipped incomplete)
    (finish-output)
    (cl-user::quit (if (and (zerop failed) (zerop incomplete)) 0 1))))

(defvar *sacla-worker* nil)

(if *sacla-worker*
    (progn
      (apply #'sacla-worker *sacla-worker*)
      (cl-user::quit 0))
    (run-sacla))
