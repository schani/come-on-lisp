;;;; Run with ./build/col --core build/col.core --non-interactive --load tests/run-ansi.lisp
;;;; Or via: make test-ansi

(let* ((root (merge-pathnames "../" (make-pathname :name nil :type nil :defaults *load-truename*)))
       (ansi-dir (merge-pathnames "external/ansi-test/" root))
       (*default-pathname-defaults* ansi-dir))
  (col:chdir (namestring ansi-dir))
  (load "init.lsp"))

;; Match doit.lsp: these two tests assume top-level eval rather than LOAD.
(mapc #'regression-test:rem-test '(cl-test::load-pathname.1 cl-test::load-truename.1))

;; ANSI/CLISP conflict: ANSI CL 6.1.2.1.1 leaves the loop-variable value in
;; FINALLY after FOR..FROM..TO termination underspecified; COL matches CLISP's
;; portable test suite (next out-of-range value) rather than ansi-test's last
;; in-range value expectation.
(setf regression-test:*expected-failures*
      '(cl-test::loop.1.40
        cl-test::loop.1.41
        cl-test::loop.1.42
        cl-test::loop.1.43))

;; Run the upstream trap assertions in the FP mode specified by their note.
(dolist (entry (cdr rt::*entries*))
  (when (member :no-floating-point-underflow-by-default (rt::entry-notes entry))
    (setf (rt::form entry) `(col:with-underflow-traps (t) ,(rt::form entry)))))

(time (regression-test:do-tests))

(let* ((passed (length regression-test:*passed-tests*))
       (failed (length regression-test:*failed-tests*))
       (total (+ passed failed))
       (unexpected regression-test:*unexpected-failures*))
  (format t "~&~%============================================================~%")
  (format t " ANSI-TEST Summary: ~D / ~D passed (~,2F%), ~D expected fail, ~D unexpected fail~%"
          passed total
          (if (plusp total) (* 100.0d0 (/ passed total)) 0.0d0)
          (- failed (length unexpected))
          (length unexpected))
  (format t "============================================================~%")
  (finish-output)
  (cl-user::quit (if (null unexpected) 0 1)))
