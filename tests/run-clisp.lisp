;;;; Run with ./build/col --core build/col.core --non-interactive --load tests/run-clisp.lisp
;;;; CLISP_TEST_VERBOSE=1 prints every failure; CLISP_TEST_TIMEOUT sets seconds per file.

(defpackage #:clisp-tests-runner (:use #:cl))
(in-package #:clisp-tests-runner)

(defparameter *runner* (namestring *load-truename*))
(defparameter *suite* (merge-pathnames "../external/clisp/tests/" *load-truename*))

;; Load before compiling the driver so its macro and special declarations
;; (CHECK-IGNORE-ERRORS and *RUN-TEST-TRUENAME*) are visible.
(load (merge-pathnames "tests.lisp" *suite*))

;; Include mixed files and filter extension cases individually.
;; HASH and PATH have unguarded forms whose only answers are CLISP/XCL literals.
(defparameter *tests*
  '("alltest" "array" "backquot" "characters" "clos" "eval20" "floeps"
    "format" "hashlong" "iofkts" "lambda" "lists151" "lists152" "lists153"
    "lists154" "lists155" "lists156" "list-set" "loop" "macro8" "map"
    "number" "number2" "pack11" "readtable" "setf" "steele7" "streams"
    "streamslong" "strings" "symbol10" "symbols" "time" "tread" "type"
    "bind-eval" "bind-compile" "conditions" "excepsit" "mop" "hashtable"))

(defparameter *blocked*
  '(("hash" "unguarded forms with CLISP/XCL-only expected results")
    ("path" "unguarded forms with CLISP/XCL-only pathname results")
    ("unportable" "implementation-dependent results with no COL alternative")))

(defparameter *extension-packages* '("EXT" "LISP" "SYS" "CUSTOM" "CLOS" "MT"))

(defun extension-package-error (condition name)
  ;; COL reports a missing package in an ASCII reader token as SIMPLE-ERROR.
  (when (and (typep condition 'simple-error)
             (equal (simple-condition-format-control condition) "Package ~S not found"))
    (let ((package (first (simple-condition-format-arguments condition))))
      (when (or (member package *extension-packages* :test #'equal)
                (and (string= name "mop") (equal package "HASH-CLASSES")))
        package))))

(defun read-case-object (in name &optional (eof-error-p t) eof-value)
  (let ((offset (file-position in)))
    (handler-case (read in eof-error-p eof-value)
      (error (c)
        (let ((package (extension-package-error c name)))
          (unless package (error c))
          ;; READ stopped inside the object. Reread it without resolving symbols
          ;; or executing #. so the next READ still starts at the paired object.
          (unless (file-position in offset) (error c))
          (let ((*read-suppress* t)) (read in))
          (values nil package))))))

(defun form-calls-p (form predicate)
  (let ((seen (make-hash-table :test 'eq)))
    (labels ((walk (x)
               (when (and (consp x) (not (gethash x seen)))
                 (setf (gethash x seen) t)
                 (case (car x)
                   (quote nil)
                   ((defun function) (or (funcall predicate (cadr x)) (walk (cdr x))))
                   (otherwise (or (funcall predicate (car x))
                                  (walk (car x)) (walk-args (cdr x)))))))
             (walk-args (args)
               (when (and (consp args) (not (gethash args seen)))
                 (setf (gethash args seen) t)
                 (or (walk (car args)) (walk-args (cdr args))))))
      (walk form))))

(defun extension-form-p (form name)
  (form-calls-p form
    (lambda (symbol)
      (and (symbolp symbol)
           (or (member (symbol-name symbol)
                       '("GC" "XGCD" "WITH-RESTARTS" "STRING-CHAR-P" "EXQUO"
                         "SETF-GETHASH") :test #'string=)
               (and (string= name "number2") (string= symbol "CHECK-XGCD")))))))

(defun legacy-package-designator-p (form)
  (let ((name (if (and (consp form) (eq (car form) 'quote) (symbolp (second form)))
                  (symbol-name (second form)) form)))
    (member name '("LISP" "USER" "SYS" "SYSTEM") :test #'equal)))

(defun nonportable-case-p (name form expected)
  (cond
    ((string= name "pack11")
     ;; These cases assume the presence of specific vendor nicknames.
     (when (and expected (consp form))
       (flet ((checks-package (sub opener)
                (and (consp sub) (eq (car sub) opener)
                     (legacy-package-designator-p (second sub)))))
         (case (car form)
           (and (checks-package (second form) 'find-package))
           (find (checks-package (third form) 'package-nicknames))
           (package-name (legacy-package-designator-p (second form)))))))
    ((string= name "excepsit")
     ;; There is no prescribed cutoff for exact integer arithmetic.
     (and (symbolp expected) (string= expected "ARITHMETIC-ERROR")
          (member form '((ash 1 66610000) (expt 10 10000000)) :test #'equal)))
    ((string= name "number2")
     (and (consp form) (symbolp (car form)) (string= (car form) "CHECK-ERROR")
          (equal (cdr form) '((ash 1 10000000)))))
    ((string= name "lists156")
     ;; PAIRLIS leaves unequal list lengths undefined.
     (and (consp form) (eq (car form) 'pairlis)
          (consp (second form)) (eq (caadr form) 'quote)
          (equal (third form) ''(1 2)) (= (length (cadadr form)) 3)))
    ((string= name "hashlong")
     ;; SXHASH may collide for unequal input.
     (member form '((= (sxhash '(1 2 3 4 5 6 7 8)) (sxhash '(1 2 3 4 5 6 7 8 9)))
                    (= (sxhash '(1 (2 . 3) 4 (5 . 6) (7 (8))))
                       (sxhash '(1 (2 . 3) 4 (5 . 6) (8 (7))))))
             :test #'equal))
    ((string= name "backquot")
     ;; Keep evaluation tests, not exact expansion or destructive splicing checks.
     (or (form-calls-p form (lambda (op) (eq op 'macroexpand-1)))
         (and (symbolp form) (member (symbol-name form) '("AA" "BB" "CC") :test #'equal))))
    ((string= name "setf")
     (and (consp form) (eq (car form) 'macroexpand-1)))
    ((string= name "hashtable")
     ;; ANSI does not require a readable representation for hash tables.
     (and (form-calls-p form (lambda (op) (eq op 'read-from-string)))
          (form-calls-p form (lambda (op) (eq op 'write-to-string)))))
    ((string= name "mop")
     ;; These auxiliary sources require the implementation-specific MOP package.
     (equal form '(progn
                   (load (merge-pathnames "mop-aux.lisp" *run-test-truename*))
                   (load (merge-pathnames "hash-classes.lisp" *run-test-truename*))
                   t)))))

(defun diagnostic (object)
  (handler-case
      (let ((*print-circle* t) (*print-pretty* nil) (*print-readably* nil)
            (*print-length* 12) (*print-level* 5))
        (let ((s (prin1-to-string object)))
          (if (> (length s) 600)
              (concatenate 'string (subseq s 0 600) "...")
              s)))
    (error () "<unprintable>")))

(defun evaluate-case (form mode)
  (handler-case
      (values (case mode
                (:compile (funcall (compile nil `(lambda () ,form))))
                (:condition-type (check-ignore-errors (values (eval form))))
                (otherwise (eval form)))
              nil)
    (error (c) (values 'error c))))

(defun matches-p (expected actual mode)
  (if (eq mode :condition-type)
      (typep actual expected)
      (or (eql expected actual) (equal expected actual) (equalp expected actual))))

(defun case-matches-p (name form expected actual mode)
  (cond
    ((and (string= name "symbol10") (consp form) (symbolp (car form))
          (string= (car form) "TESTVAR") (consp expected) (= (length expected) 11))
     ;; TESTVAR's fourth field is gated on vendor special-variable introspection.
     (equal (append (subseq expected 0 3) (nthcdr 4 expected)) actual))
    ((and (string= name "list-set") (consp form) (eq (car form) 'union)
          (listp actual))
     ;; UNION does not specify the order of the result.
     (and (= (length expected) (length actual)) (null (set-exclusive-or expected actual))))
    (t (matches-p expected actual mode))))

(defun adapt-case-form (name form expected)
  (cond
    ((and (member name '("alltest" "characters" "iofkts") :test #'string=)
          (consp form) (symbolp (car form)) (string= (car form) "STRING-CHAR-P")
          (eq expected t))
     ;; Use the ANSI branch selected upstream for other implementations.
     (cons 'characterp (cdr form)))
    ((and (string= name "hashlong") (consp form) (eq (car form) 'defun)
          (symbolp (second form)) (string= (second form) "SYMBOLE"))
     ;; The stress test needs a hash writer and the COMMON-LISP external symbols.
     (subst '(lambda (key table value) (setf (gethash key table) value))
            (intern "SETF-GETHASH" *package*)
            (subst '(find-package "COMMON-LISP") '(find-package "LISP") form :test #'equal)))
    ((and (string= name "symbols") (equal form '(prin1-to-string (gensym "FOO-")))
          (equal expected "#:FOO-33"))
     ;; Upstream compiles its runner. COL's EVAL expands code between cases.
     `(let ((*gensym-counter* 33)) ,form))
    ((and (string= name "tread")
          (equal form '(progn (setq *readtable* t) (read-from-string "123"))))
     ;; Keep the invalid readtable local to the error probe.
     `(let ((*readtable* *readtable*)) ,form))
    ((and (string= name "symbol10") (consp form) (eq (car form) 'symbol-cleanup)
          (consp (second form)) (eq (caadr form) 'quote) (constantp (cadadr form)))
     ;; The upstream helper cannot undo DEFCONSTANT on COL. Unintern the fixture.
     `(unintern ,(second form)))
    (t form)))

(defun check-col-superclasses (class expected)
  (let ((actual (mapcar #'class-name
                        (col-mop:class-precedence-list (find-class class))))
        (expected (list* class 'condition 'standard-object t expected)))
    (list (set-difference actual expected) (set-difference expected actual))))

(defun prepare-file (name in)
  (when (string= name "conditions")
    ;; All upstream MY-CPL definitions are feature-gated, but its answer
    ;; and the dependent CHECK-SUPERCLASSES pair are not.
    (unless (and (string= (read in) "MY-CPL")
                 (let ((form (read in)))
                   (and (consp form) (eq (first form) 'defun)
                        (string= (second form) "CHECK-SUPERCLASSES")))
                 (string= (read in) "CHECK-SUPERCLASSES"))
      (error "Unexpected conditions.tst setup"))
    (setf (symbol-function (intern "CHECK-SUPERCLASSES" *package*))
          #'check-col-superclasses))
  (when (string= name "mop")
    ;; The first pair selects an implementation-specific MOP package.
    (let ((form (read in)) (expected (read in)))
      (unless (and (consp form) (eq (first form) 'let) (eq expected t))
        (error "Unexpected mop.tst package setup")))))

(defun run-case (name index offset form expected mode journal report verbose failures)
  (let ((unknown (and (symbolp expected) (string= expected "UNKNOWN")))
        (out (make-string-output-stream))
        (err (make-string-output-stream)))
    (multiple-value-bind (actual condition)
        (let ((*standard-output* out) (*error-output* err) (*trace-output* err))
          ;; UNKNOWN forms may set up later cases. Ignore only the oracle.
          (evaluate-case form mode))
      (let* ((pass (and (not unknown)
                        (handler-case
                            (and (not (and condition (eq mode :conditions)))
                                 (case-matches-p name form expected actual mode))
                          (error (c) (setf condition c) nil))))
             (result (cond (unknown :skip) (pass :pass) (t :fail))))
        (format journal "~S~%" result)
        (finish-output journal)
        (when (and (eq result :fail) (or verbose (< failures 3)))
          (format report "~&~A #~D @~D ~A~%  expected ~A, got ~A~%"
                  name index offset (diagnostic form)
                  (diagnostic expected) (diagnostic actual))
          (when condition
            (format report "  ~A: ~A~%" (type-of condition)
                    (handler-case (princ-to-string condition)
                      (error () "<unprintable>"))))
          (let ((stdout (get-output-stream-string out))
                (stderr (get-output-stream-string err)))
            (when (plusp (length stdout))
              (format report "  OUT ~A~%" (diagnostic stdout)))
            (when (plusp (length stderr))
              (format report "  ERR ~A~%" (diagnostic stderr))))
          (finish-output report))
        result))))

(defun run-file (name scratch)
  (unless (col:chdir scratch) (error "Cannot enter scratch directory ~A" scratch))
  (let* ((*default-pathname-defaults* (pathname scratch))
         (mode (cond ((string= name "bind-compile") :compile)
                     ((string= name "excepsit") :condition-type)
                     ((string= name "conditions") :conditions)
                     (t :eval)))
         (file (merge-pathnames
                (make-pathname :name (if (member name '("bind-eval" "bind-compile")
                                                 :test #'string=)
                                         "bind" name)
                               :type "tst")
                *suite*))
         (*run-test-truename* (truename file))
         (*package* (make-package "CLISP-TEST" :use '("CL" "CLISP-TESTS-RUNNER")))
         (*print-circle* t)
         (*print-pretty* nil)
         (*features* (if (string= name "loop")
                         (cons :correct-behavior *features*)
                         *features*))
         (report *standard-output*)
         (verbose (equal (col:getenv "CLISP_TEST_VERBOSE") "1"))
         (eof (gensym))
         (failures 0)
         (offset 0)
         (index 0))
    (with-open-file (journal "results" :direction :output :if-exists :error)
      (handler-case
          (with-open-file (in file)
            (prepare-file name in)
            (loop
              (setf offset (file-position in))
              (multiple-value-bind (form form-package) (read-case-object in name nil eof)
                (when (eq form eof) (return))
                (multiple-value-bind (expected expected-package) (read-case-object in name)
                  ;; LISP:T is the oracle for an ANSI IN-PACKAGE fixture.
                  (when (and (string= name "pack11") (equal expected-package "LISP")
                             (equal form '(progn (in-package "PACK11-P2") t)))
                    (setf expected t expected-package nil))
                  (incf index)
                  (format journal "(:case ~D ~D)~%" index offset)
                  (finish-output journal)
                  (setf form (adapt-case-form name form expected))
                  (cond ((or form-package expected-package (extension-form-p form name)
                             (nonportable-case-p name form expected))
                         (format journal ":skip~%")
                         (finish-output journal))
                        ((eq :fail (run-case name index offset form expected mode
                                             journal report verbose failures))
                         (incf failures)))))))
        (error (c)
          (format report "~&~A stopped before case ~D @~D: ~A~%"
                  name (1+ index) offset c)
          (finish-output report)
          (return-from run-file 2)))
      (format journal ":end~%"))
    (if (zerop failures) 0 1)))

(defun spawn (args)
  (let ((pid (col:spawn-process args)))
    (unless (plusp pid) (error "Cannot start ~S" args))
    pid))

(defun command (&rest args)
  (multiple-value-bind (pid status exit signal) (col:waitpid (spawn args))
    (declare (ignore pid status))
    (unless (eql exit 0)
      (error "~S failed (exit ~S, signal ~S)" args exit signal))))

(defun absolute-argument (arg)
  (namestring (merge-pathnames arg)))

(defun core-option (args)
  (let ((tail (member "--core" args :test #'string=)))
    (when (second tail) (list "--core" (absolute-argument (second tail))))))

(defun wait-for-file (pid timeout)
  (let ((deadline (+ (get-internal-real-time) (* timeout internal-time-units-per-second))))
    (loop
      (multiple-value-bind (waited status exit signal) (col:waitpid pid t)
        (declare (ignore status))
        (cond ((= waited pid) (return (values exit signal nil)))
              ((minusp waited) (error "waitpid failed for ~D" pid))))
      (when (>= (get-internal-real-time) deadline)
        (col:kill pid 9)
        (col:waitpid pid)
        (return (values nil nil t)))
      (sleep 0.05))))

(defun read-results (scratch)
  (let ((pass 0) (fail 0) (skip 0) pending complete)
    (with-open-file (in (merge-pathnames "results" scratch) :if-does-not-exist nil)
      (when in
        (loop for entry = (read in nil nil) while entry do
          (case entry
            (:pass (incf pass) (setf pending nil))
            (:fail (incf fail) (setf pending nil))
            (:skip (incf skip) (setf pending nil))
            (:end (setf complete t))
            (otherwise (setf pending entry))))))
    (values pass fail skip pending complete)))

(defun run-suite (args)
  (let* ((timeout (parse-integer (or (col:getenv "CLISP_TEST_TIMEOUT") "45")))
         (root (format nil "/tmp/col-clisp-tests-~D/" (col:getpid)))
         (child (append (list (absolute-argument (first args)))
                        (core-option args) (list "--non-interactive" "--load" *runner*)))
         (passes 0) (failures 0) (skips 0) (incomplete 0) (rows nil))
    (unless (plusp timeout) (error "CLISP_TEST_TIMEOUT must be positive"))
    (command "/bin/mkdir" "-m" "700" root)
    (unwind-protect
         (dolist (name *tests*)
           (let ((scratch (concatenate 'string root name "/")))
             (command "/bin/mkdir" scratch)
             (format t "~&Testing ~A~%" name)
             (finish-output)
             (multiple-value-bind (exit signal timed-out)
                 (wait-for-file (spawn (append child (list "--" "--clisp-test-child" name scratch)))
                                timeout)
               (multiple-value-bind (pass fail skip pending complete) (read-results scratch)
                 (let ((status (cond (timed-out "TIMEOUT")
                                     (signal (format nil "SIGNAL ~D" signal))
                                     ((not complete) (format nil "INCOMPLETE (exit ~S)" exit))
                                     ((not (eql exit (if (zerop fail) 0 1)))
                                      (format nil "UNEXPECTED EXIT ~S" exit))
                                     (t "OK"))))
                   (incf passes pass)
                   (incf failures fail)
                   (incf skips skip)
                   (unless (string= status "OK") (incf incomplete))
                   (when pending
                     (format t "~&~A stopped during case ~D @~D~%"
                             name (second pending) (third pending)))
                   (push (list name pass (+ pass fail) fail skip status) rows))))))
      (command "/bin/rm" "-rf" root))
    (format t "~&~%File               Pass   Total    Fail    Skip  Status~%")
    (dolist (row (nreverse rows))
      (destructuring-bind (name pass total fail skip status) row
        (format t "~A~20T~5D~28T~5D~36T~5D~44T~5D  ~A~%" name pass total fail skip status)))
    (dolist (blocked *blocked*)
      (format t "~A~20T    -~28T    -~36T    -~44T    -  EXCLUDED (~A)~%"
              (first blocked) (second blocked)))
    (format t "~&TOTAL~20T~5D~28T~5D~36T~5D~44T~5D  ~D incomplete files~%"
            passes (+ passes failures) failures skips incomplete)
    (if (and (zerop failures) (zerop incomplete)) 0 1)))

(let* ((args (col:command-line-arguments))
       (child (member "--clisp-test-child" args :test #'string=)))
  (cl-user::quit
   (handler-case
       (if child (run-file (second child) (third child)) (run-suite args))
     (error (c)
       (format *error-output* "~&CLISP runner: ~A~%" c)
       1))))
