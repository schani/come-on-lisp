;;;; Runner for Paul Dietz's ansi-test/random/ differential compiler & type-prop tests
;;;; Runs both:
;;;;   1. random-int-form: generates random valid CL integer programs and compares
;;;;      compiled (random optimize settings) vs unoptimized/interpreted execution
;;;;   2. random-type-prop-tests: randomized type-propagation tests for CL builtins
;;;;
;;;; Environment overrides:
;;;;   COL_RANDOM_INT_COUNT  (default 100)  - number of random integer forms
;;;;   COL_RANDOM_INT_SIZE   (default 25)   - max AST size per random integer form
;;;;   COL_RANDOM_PROP_REPS  (default 10)   - repetitions per type-prop test entry

(in-package :cl-user)

(defun %col-env-int (name default)
  (let ((s (when (fboundp 'col::getenv) (col::getenv name))))
    (if (and s (> (length s) 0))
        (or (parse-integer s :junk-allowed t) default)
        default)))

(defvar *%ansi-test-root*
  (truename (merge-pathnames #P"external/ansi-test/" (truename #P"./"))))

(defvar *%ansi-random-dir*
  (merge-pathnames #P"random/" *%ansi-test-root*))

(defvar *%ansi-aux-dir*
  (merge-pathnames #P"auxiliary/" *%ansi-test-root*))

;; Load ansi-test base harness cleanly from external/ansi-test/
(let ((*default-pathname-defaults* *%ansi-test-root*)
      (*standard-output* (make-broadcast-stream))
      (*error-output* (make-broadcast-stream)))
  (load (merge-pathnames #P"gclload1.lsp" *%ansi-test-root*)))

;; Teach compile-and-load to resolve files in random/, auxiliary/, or root,
;; and load cleanly via COL's native JIT without littering external/ with .cfasl files.
(defvar *%random-loaded-files* (make-hash-table :test 'equal))

(defun cl-user::compile-and-load (pathspec &key force)
  (let* ((p (pathname pathspec))
         (resolved
           (or (and *load-pathname* (probe-file (merge-pathnames p *load-pathname*)))
               (probe-file (merge-pathnames p *%ansi-random-dir*))
               (probe-file (merge-pathnames p *%ansi-aux-dir*))
               (probe-file (merge-pathnames p *%ansi-test-root*))
               (probe-file p)
               (error "compile-and-load: cannot find ~S" pathspec)))
         (key (namestring resolved)))
    (when (or force (not (gethash key *%random-loaded-files*)))
      (setf (gethash key *%random-loaded-files*) t)
      (load resolved))))

;; Load random-int-form and random-type-prop-tests
(let ((*default-pathname-defaults* *%ansi-random-dir*)
      (*standard-output* (make-broadcast-stream))
      (*error-output* (make-broadcast-stream)))
  (cl-user::compile-and-load "random-aux.lsp")
  (cl-user::compile-and-load "random-int-form.lsp")
  (load (merge-pathnames #P"random-type-prop-tests.lsp" *%ansi-random-dir*)))

(in-package :cl-test)

(let* ((int-count (cl-user::%col-env-int "COL_RANDOM_INT_COUNT" 100))
       (int-size  (cl-user::%col-env-int "COL_RANDOM_INT_SIZE" 25))
       (prop-reps (cl-user::%col-env-int "COL_RANDOM_PROP_REPS" 10))
       (int-failures 0)
       (int-errors 0)
       (prop-total 0)
       (prop-pass 0)
       (prop-fail 0))
  (format t "~&============================================================~%")
  (format t " Come On Lisp — ansi-test/random/ Differential & Type-Prop Suite~%")
  (format t "============================================================~%")
  (format t "Phase 1: random-int-form (count=~D, max-size=~D)~%" int-count int-size)
  (finish-output)

  ;; Phase 1: Differential random integer forms (compiled optimized vs unoptimized/interpreted)
  (let ((*random-vals-list-bound* 5)
        (*print-immediately* nil))
    (dotimes (i int-count)
      (handler-case
          (let ((diffs (let ((*standard-output* (make-broadcast-stream))
                             (*error-output* (make-broadcast-stream)))
                         (test-random-integer-form int-size 3 :index (1+ i)))))
            (when diffs
              (incf int-failures (length diffs))
              (when (<= int-failures 10)
                (format t "  [MISMATCH #~D at iter ~D] ~S~%"
                        int-failures (1+ i) (car diffs))
                (finish-output))))
        (error (c)
          (incf int-errors)
          (when (<= int-errors 10)
            (format t "  [ERROR #~D at iter ~D] ~A~%    opt-src: ~S~%    vals:    ~S~%"
                    int-errors (1+ i) c
                    (when (boundp '*optimized-fn-src*) *optimized-fn-src*)
                    (when (boundp '*int-form-vals*) *int-form-vals*))
            (finish-output))))))

  (format t "  Phase 1 result: ~D/~D forms OK, ~D mismatches, ~D errors~%"
          (- int-count int-failures int-errors) int-count int-failures int-errors)
  (finish-output)

  ;; Phase 2: random-type-prop-tests (all registered RT entries)
  (format t "~%Phase 2: random-type-prop-tests (reps=~D per entry)~%" prop-reps)
  (finish-output)
  (let ((*default-reps* prop-reps)
        (entries (cdr rt::*entries*)))
    (setq prop-total (length entries))
    (dolist (entry entries)
      (let ((nm (rt::name entry))
            (ok nil)
            (err nil))
        (handler-case
            (let ((*standard-output* (make-broadcast-stream))
                  (*error-output* (make-broadcast-stream)))
              (setq ok (rt::do-entry entry)))
          (error (c)
            (setq err c ok nil)))
        (if ok
            (incf prop-pass)
            (progn
              (incf prop-fail)
              (when (<= prop-fail 30)
                (format t "  [FAIL] ~A~@[ : ~A~]~%" nm err)
                (when (and (boundp '*form*) *form*)
                  (format t "         form: ~S  params: ~S~%"
                          *form* (when (boundp '*params*) *params*)))
                (finish-output)))))))

  (format t "  Phase 2 result: ~D / ~D passed (~D failed)~%" prop-pass prop-total prop-fail)
  (format t "------------------------------------------------------------~%")
  (let ((total-bad (+ int-failures int-errors prop-fail)))
    (format t "TOTAL: int-form (~D mismatches, ~D errors), type-prop (~D/~D passed)~%"
            int-failures int-errors prop-pass prop-total)
    (finish-output)
    (cl-user::quit (if (= total-bad 0) 0 1))))
