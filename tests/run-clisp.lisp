;;;; Run with ./build/col --core build/col.core --non-interactive --load tests/run-clisp.lisp
;;;; CLISP_TEST_VERBOSE=1 prints every failure; CLISP_TEST_TIMEOUT sets seconds per file.

(defpackage #:clisp-tests-runner (:use #:cl))
(in-package #:clisp-tests-runner)

(defparameter *runner* (namestring *load-truename*))
(defparameter *suite* (merge-pathnames "../external/clisp/tests/" *load-truename*))

;; Load before compiling the driver so its macro and special declarations
;; (CHECK-IGNORE-ERRORS and *RUN-TEST-TRUENAME*) are visible.
(load (merge-pathnames "tests.lisp" *suite*))

;; Upstream tests.lisp's SYMBOL-CLEANUP has #+CLISP/#+SBCL/#+CMU/... clauses to
;; clear DEFCONSTANT status before MAKUNBOUND; supply COL's equivalent here.
(let ((orig #'symbol-cleanup))
  (defun symbol-cleanup (s)
    (when (and (symbolp s) (not (keywordp s)) (not (eq s nil)) (not (eq s t)))
      (cl-user::%sym-set-flags s (logand (cl-user::%sym-flags s) (lognot 2))))
    (funcall orig s)))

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

(defun overflowing-long-float-token-p (token)
  (let ((marker (position #\L token :test #'char-equal)))
    (when (and marker (plusp marker))
      (let* ((exponent (ignore-errors (parse-integer token :start (1+ marker))))
             (start (if (find (char token 0) "+-") 1 0))
             (mantissa (subseq token start marker))
             (dot (position #\. mantissa))
             (fractional-digits (if dot (- (length mantissa) dot 1) 0))
             (digits (remove #\. mantissa :count 1)))
        (when (and exponent (plusp exponent) (plusp (length digits))
                   (every (lambda (c) (digit-char-p c 10)) digits))
          ;; Cap the scale at 309, where any nonzero significand overflows.
          (> (* (parse-integer digits) (expt 10 (min 309 (- exponent fractional-digits))))
             (rational most-positive-long-float)))))))

(defun long-float-overflow-p (condition in offset)
  ;; The reader stops just after the bad token, before its delimiter.
  (when (and (typep condition 'reader-error)
             (eq (ignore-errors (stream-error-stream condition)) in))
    (let ((end (file-position in)))
      (when (and offset end (< offset end) (file-position in offset))
        (let* ((prefix (with-output-to-string (out)
                         (loop while (< (file-position in) end)
                               do (write-char (read-char in) out))))
               (boundary (position-if (lambda (c) (find c '(#\Space #\Tab #\Newline #\Return
                                                             #\Page #\( #\))))
                                      prefix :from-end t)))
          (overflowing-long-float-token-p (subseq prefix (if boundary (1+ boundary) 0))))))))

(defun read-case-object (in name &optional (eof-error-p t) eof-value)
  (let ((offset (file-position in)))
    (handler-case (read in eof-error-p eof-value)
      (error (c)
        (let ((skip (or (extension-package-error c name)
                        (and (string= name "number2") (long-float-overflow-p c in offset)
                             :long-float-overflow))))
          (unless skip (error c))
          ;; READ stopped inside the object. Reread it without resolving symbols
          ;; or executing #. so the next READ still starts at the paired object.
          (unless (file-position in offset) (error c))
          (let ((*read-suppress* t)) (read in))
          (values nil skip))))))

(defun read-case-expected (in name form)
  ;; These TREAD oracles have only XCL and CLISP branches. Select the
  ;; CLISP literal without enabling CLISP code in the test itself.
  (let ((*features*
          (if (and (string= name "tread")
                   (or (member form '((read-from-string "::111")
                                      (read-from-string "abc::")
                                      (read-from-string "::")
                                      (read-from-string "#\\escape")
                                      (prin1-to-string 1.23s20)
                                      (prin1-to-string (make-synonym-stream '*read-base*)))
                               :test #'equal)
                       (and *print-pretty* (consp form) (eq (car form) 'write-to-string)
                            (let ((data (second form)))
                              (or (equal data (read-from-string "'(a b (nil) c)"))
                                  (equal data (read-from-string "'(a b (nil c) d)")))))))
              (cons :clisp *features*)
              *features*)))
    (read-case-object in name)))

(defun read-case-form (in name offset eof)
  (when (and (string= name "macro8") (member offset '(10756 10863 10975 11125)))
    ;; Four CLISP-only forms have unguarded T oracles. Read each pair
    ;; intact, but do not run the CLISP continuable-error probes.
    (let ((*features* (cons :clisp *features*)))
      (return-from read-case-form (values (read-case-object in name nil eof) :clisp))))
  (let ((mop-symbols
          (cond
            ((and (string= name "iofkts") (= offset 17812))
             '(col-mop:class-slots col-mop:slot-definition-name))
            ((and (string= name "mop") (member offset '(16804 18865)))
             '(col-mop:class-direct-superclasses)))))
    (if mop-symbols
        ;; Read these fixture definitions with the COL equivalents of the
        ;; MOP names. Do not make unrelated CLOS extensions readable.
        (let ((alias (make-package "CLOS" :use nil)))
          (unwind-protect
               (progn
                 (import mop-symbols alias)
                 (export mop-symbols alias)
                 (read-case-object in name nil eof))
            (delete-package alias)))
        (read-case-object in name nil eof))))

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

;; Case numbers refer to the COL branches of the upstream fixtures. These
;; oracles disagreed with SBCL on replay, independent of COL's result.
(defparameter *nonportable-oracles*
  '(("alltest"
     ;; Recognizing this union as a vector result type varies by operator.
     419 427 431 439)
    ("backquot"
     ;; Exact quasiquote expansion and printing are implementation-dependent.
     11 30 33 34)
    ("characters"
     ;; CLtL1 character bit constants.
     213 214 215 216)
    ("clos"
     ;; CLISP's CLOS package, unresolved types, and Gray stream fixture.
     1 443 444 453 454 460 461 471)
    ("conditions"
     ;; No prescribed class for compound condition types or exact diagnostics.
     50 51 87 90 91)
    ("eval20"
     ;; CLtL1 EVAL-WHEN situations and compiler diagnostic text/counts.
     9 10 43)
    ("excepsit"
     ;; Re-removing a method, proclaiming a symbol macro special, seeking
     ;; beyond EOF, pathname syntax/validation, and CLISP's rational limits.
     5 97 141 250 334 340 341 342 343 380 381 382 383)
    ("iofkts"
     ;; CLISP's #A syntax and modification of the standard pprint table.
     221 224)
    ("loop"
     ;; Initialization scope, nonstandard syntax, and optional warnings.
     1 2 3 4 5 6 7 8 9 80 131 166)
    ("macro8"
     ;; Optional compiler macros, invalid &WHOLE, and diagnostic counts.
     60 83 166 202 203 204 205 214 216 219 220 222 226 228 229 230 232
     ;; Optional #\Null, CLISP's modern packages, and discarded invalid AREF.
     199 200 224)
    ("mop"
     ;; CLISP's generic-function/method class changes and slot allocation.
     88 198 199 205 206)
    ("number"
     ;; These quotients exceed float precision and the zero remainders
     ;; depend on rounding in the quotient and product.
     1892 1911 1936 1976 1982 2661 2712 2725)
    ("number2"
     ;; MOD-EXPT and float extrema.
     144 145 286 289)
    ("setf"
     ;; Structure representation redefinition, optional INLINE, and
     ;; documentation retention on replaced function objects.
     151 160 193 194)
    ("streamslong"
     ;; String-stream position encodings and repositioning support vary.
     ;; External-format names, :BUFFERED, and changing element type are extensions.
     10 12 13 14)
    ("tread"
     ;; Escape's constituent syntax and unreadable synonym-stream text.
     158 159 185)
    ("type"
     ;; Defining CL:OTHERWISE as a type and violating a THE assertion.
     ;; BYTE specifiers have no required representation or named type.
     212 213 225 257 258 259)))

(defun number-oracle-sections (in)
  ;; The reader aliases S to F and L to D, losing the literal's width.
  (let (short single long)
    (loop for offset = (file-position in)
          for line = (read-line in nil) while line
          do (cond ((string= line ";; ==== S H O R T - F L O A T S ====")
                    (setf short offset))
                   ((string= line ";; ==== S I N G L E - F L O A T S ====")
                    (setf single offset))
                   ((string= line ";; ==== L O N G - F L O A T S ====")
                    (setf long offset)
                    (return))))
    (file-position in 0)
    (unless (and short single long) (error "Missing NUMBER float section"))
    (list short single long)))

(defun foreign-float-width-p (sections form-end form)
  (when sections
    (destructuring-bind (short single long) sections
      ;; CLISP short and long have 17 and 64 significand bits here. Keep
      ;; long-float case 3428 because its oracle also passed on SBCL.
      (or (and (< short form-end single) (/= (float-digits 1s0) 17))
          (and (> form-end long) (/= (float-digits 1l0) 64)
               (not (equal form '(multiple-value-list
                                  (floor -8.8368349664293751446L-11
                                         1.7247862508910726963L-11)))))))))

(defun audited-floor-match-p (index form expected actual)
  ;; Only FLOOR cases whose exact CLISP oracle failed on SBCL. Check an
  ;; exact quotient and bound cancellation error at the larger input's scale.
  (when (and (member index '(1879 1880 1882 1886 1918 1919 1920 1942 1953 1954
                             1955 1956 1987 1990 2012 2013 2014 2608 2609 2610
                             2612 2616 2618 2619 2620 2621 2622 2623 2636 2637
                             2638 2639 2640 2641 2642 2643 2644 2645 2646 2659
                             2669 2681 2683 2690 2691 2692 2693 2694 2695 2702
                             2703 2704 2705 2706 2707 2716 2717 2727 2734 2742
                             2748 2753 2754 2755))
             (consp form) (eq (car form) 'multiple-value-list)
             (consp (second form)) (eq (caadr form) 'floor)
             (consp actual) (consp (cdr actual)) (null (cddr actual))
             (integerp (first actual)) (floatp (second actual)))
    (destructuring-bind (op dividend divisor) (second form)
      (declare (ignore op))
      (multiple-value-bind (quotient remainder) (floor (rational dividend) (rational divisor))
        (let ((got (second actual)))
          (and (= (first actual) (first expected) quotient)
               (typep got (type-of dividend))
               (or (zerop got) (and (eq (minusp got) (minusp divisor))
                                    (< (abs got) (abs divisor))))
               (<= (abs (- (rational got) remainder))
                   (expt 2 (max (nth-value 1 (integer-decode-float dividend))
                                (nth-value 1 (integer-decode-float divisor)))))))))))

(defun rounded-float-match-p (expected actual &optional (ulps 1) digits)
  (and (numberp actual)
       (flet ((near (want got)
                (and (floatp want) (typep got (type-of want))
                     (if (zerop want)
                         (zerop got)
                         (<= (abs (- (rational want) (rational got)))
                             (* ulps (expt 2 (+ (nth-value 1 (integer-decode-float want))
                                                (if digits (- (float-digits want) digits) 0)))))))))
         (if (complexp expected)
             (and (complexp actual)
                  (near (realpart expected) (realpart actual))
                  (near (imagpart expected) (imagpart actual)))
             (near expected actual)))))

(defun audited-transcendental-match-p (index expected actual)
  (cond
    ;; Only these exact CLISP oracles failed on SBCL. CLISP's short
    ;; precision is 17 bits. The rest differ by a few final IEEE bits.
    ((= index 34) (rounded-float-match-p expected actual))
    ((= index 189) (rounded-float-match-p expected actual 4 17))
    ((member index '(32 56 181 185 193 197 201 205 209 213 217 221 225 229 233 265))
     (rounded-float-match-p expected actual 2 17))
    ((member index '(65 66 130 132 137 139 187 188 190 191 192 195 196 207 208
                     210 211 215 216 218 220 224 235 236))
     (rounded-float-match-p expected actual 4))
    ((= index 72)
     ;; CLISP rounds the imaginary component of TANH(20+2i) to zero.
     (and (complexp actual) (= (realpart actual) 1.0)
          (<= (abs (imagpart actual)) 1e-17)))))

(defun forward-class-oracle-p (index form expected actual)
  ;; SBCL permits naming and specializing forward references before finalization.
  (case index
    ((32 33 59 60) (eq actual t))
    ((35 62) (eq actual (symbol-value (third form))))
    ((37 64) (eq actual (second (third form))))
    ((38 65) (and (symbolp actual)
                  (string= actual (concatenate 'string (symbol-name expected) "CHANGED"))))
    ((49 76) (typep actual 'method))
    ((50 77) (eql actual 7))))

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

(defun case-matches-p (name index form expected actual mode)
  (cond
    ((and (string= name "symbol10") (consp form) (symbolp (car form))
          (string= (car form) "TESTVAR") (consp expected) (= (length expected) 11))
     ;; TESTVAR's fourth field is gated on vendor special-variable introspection.
     (equal (append (subseq expected 0 3) (nthcdr 4 expected)) actual))
    ((and (string= name "list-set") (consp form) (eq (car form) 'union)
          (listp actual))
     ;; UNION does not specify the order of the result.
     (and (= (length expected) (length actual)) (null (set-exclusive-or expected actual))))
    (t (or (matches-p expected actual mode)
           (cond
             ((string= name "number")
              (audited-floor-match-p index form expected actual))
             ((string= name "number2")
              (audited-transcendental-match-p index expected actual))
             ((string= name "mop") (forward-class-oracle-p index form expected actual))
             ((and (string= name "alltest") (= index 216) (stringp actual))
              ;; Compare LOG's numeric result, not its printed decimal.
              (rounded-float-match-p (read-from-string expected) (read-from-string actual)))
             ((and (string= name "tread")
                   (member index '(228 234 243 247 248 249 250 251 252 260 276 279))
                   (stringp actual))
              ;; Float suffixes and digit counts differ. Require a round trip.
              (eql (second form) (read-from-string actual)))
             ((and (string= name "streams") (= index 326))
              ;; DESCRIBE's layout is unspecified.
              (integerp actual)))))))

(defun format-float-oracle-p (index)
  (member index '(50 51 52 53 54 55 56 57 58 59 60 61 66 67 72 73)))

(defun audited-expected (name index expected)
  (cond
    ((and (string= name "alltest") (member index '(217 242 251 252 257 290)))
     ;; Use the upstream IEEE alternatives also selected by SBCL.
     (case index
       (217 0) ; LOG with base zero returns zero.
       (242 #c(0.0 0.004475168)) (251 "0.4812118") (252 "0.41643077")
       (257 "0.45814538") (290 "0.39999962")))
    ((string= name "iofkts")
     ;; SBCL branches for PARSE-INTEGER's stop index and terminal character type.
     (case index
       (26 '(123 5)) (27 '(123 3)) (28 '(123 5)) (51 '(1 1))
       (55 'character) (220 t)
       (otherwise expected)))
    ((and (string= name "eval20") (member index '(47 48)))
     ;; Ignore compiler diagnostic counts, but still build the declaration fixture.
     'unknown)
    ((or (and (string= name "format") (format-float-oracle-p index))
         (and (string= name "macro8") (= index 206))
         (and (string= name "number2") (member index '(328 330))))
     t)
    ((and (string= name "loop") (= index 154))
     ;; The REPEAT termination test precedes advancing the other driver.
     (list (first expected) (second (first expected))))
    ((and (string= name "streamslong") (= index 9))
     ;; FILE-POSITION's setter returns a generalized boolean, not a position.
     (list* 0 2 t (nthcdr 3 expected)))
    ((string= name "type")
     (case index
       ;; Short and single are aliases. COERCE need not recognize these
       ;; compound array result types.
       ((14 24) t)
       ((132 133) 'error)
       (otherwise expected)))
    ((and (string= name "excepsit") (<= 386 index 388))
     ;; SBCL and COL diagnose a non-list final APPLY argument as a type error.
     'type-error)
    (t expected)))

(defun adapt-case-form (name index form expected)
  (cond
    ((and (or (string= name "alltest") (string= name "array"))
          (member index (if (string= name "array") '(54 55 56)
                            '(11 333 334 339 340 341 342 343 344 345 346 353 357))))
     ;; Upstream enumerates vendors' printed implementation constants.
     (let* ((binding (caadr form)) (limit (second (second binding))))
       `(eql ,limit (read-from-string (prin1-to-string ,limit)))))
    ((and (string= name "clos") (member index '(78 79)))
     ;; Test the concrete numeric classes, as upstream does for SBCL.
     `(eq ,(second form) (find-class ',(if (= index 78) 'fixnum 'single-float))))
    ((and (string= name "format") (format-float-oracle-p index))
     ;; Minimums may include subnormals, and SHORT may alias SINGLE.
     ;; Check ~E output against the implementation's own constant.
     (let ((limit (if (eq (car form) 'format) (fourth form) (second form))))
       `(rounded-float-match-p ,limit (read-from-string (format nil "~E" ,limit)))))
    ((and (string= name "iofkts") (= index 220))
     ;; Assert readback of the qualified symbols, not their exact spelling.
     `(equal (read-from-string ,form) '(cl-user::a cl-user::b cl-user::c)))
    ((and (string= name "macro8") (= index 189))
     ;; The cleanup deletes the default compiled pathname.
     (let ((file (intern "F" *package*)))
       (subst `(compile-file-pathname ,file)
              `(make-pathname :type "fas" :defaults ,file) form :test #'equal)))
    ((and (string= name "macro8") (= index 206))
     ;; SETF returns the assigned function, not the function's name.
     `(eq ,form #'eval))
    ((and (string= name "mop") (= index 106))
     ;; Use COL's MOP names for the fixture's metaclass hooks.
     (sublis (mapcar (lambda (symbol) (cons (intern (symbol-name symbol) *package*) symbol))
                     '(col-mop:validate-superclass col-mop:finalize-inheritance
                       col-mop:class-finalized-p))
             form))
    ((and (string= name "number2") (member index '(88 89)))
     ;; Complex exponentiation can round even when the exact root is integral.
     `(<= (abs (- ,(second form) ,(third form)))
          (* 4 single-float-epsilon (abs ,(third form)))))
    ((and (string= name "number2") (consp form) (eq (car form) 'eql)
          (member index '(77 78 79 80 81 82 83 86 87 90 95 96 97 98 99 100
                          101 102 103 104 105 106 107 108 109 110 111 112 113
                          114 115 116 117 118)))
     ;; ANSI permits inexact results for these value probes.
     (cons '= (cdr form)))
    ((and (string= name "number2") (member index '(287 288)))
     ;; The CLISP minima in these oracles are normalized.
     (if (= index 287)
         (subst 'least-positive-normalized-single-float 'least-positive-single-float form)
         (subst 'least-positive-normalized-double-float 'least-positive-double-float form)))
    ((and (string= name "number2") (member index '(328 330)))
     ;; Keep checking the arithmetic error, not its implementation-specific slots.
     `(handler-case (progn ,(second form) nil) (arithmetic-error () t)))
    ((and (string= name "streams") (member index '(366 368 370 373)))
     ;; Use ANSI streams for the direction checks that follow MAKE-STREAM.
     (case index
       (366 `(streamp (setf ,(second (second (fourth form))) (make-string-input-stream ""))))
       ;; The invalid stream direction does not prescribe a condition type.
       (368 (subst 'error 'stream-error form))
       (otherwise (subst '(make-string-output-stream) (third (second form)) form :test #'equal))))
    ((and (string= name "streamslong") (= index 3))
     ;; Use the ANSI string element type before the FORMAT/string checks.
     (subst 'character (intern "STRING-CHAR" *package*) form))
    ((and (string= name "symbol10") (= index 150))
     ;; The reader must reject the absent external symbol, but its
     ;; condition need not inherit from PACKAGE-ERROR.
     (subst 'error 'package-error form))
    ((and (string= name "type") (member index '(96 97 103)))
     ;; SUBTYPEP may return uncertainty where MEMBER and SATISFIES are involved.
     `(multiple-value-bind (yes certain) ,form (or yes (not certain))))
    ((and (string= name "type") (member index '(113 114)))
     ;; ANSI CHARACTER replaces the CLtL1 STRING-CHAR type.
     (subst 'character (intern "STRING-CHAR" *package*) form))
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
    ((and (string= name "tread")
          (equal form '(progn (setq *print-base* nil) (prin1-to-string *print-base*))))
     ;; Keep the invalid printer setting out of the runner.
     `(let ((*print-base* *print-base*)) ,form))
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
  (when (string= name "clos")
    ;; Supply the fixture's unguarded calls to its vendor-specific helpers.
    (import '(col-mop:subclassp col-mop:method-function) *package*))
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
                                 (case-matches-p name index form expected actual mode))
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
            (let ((sections (when (string= name "number") (number-oracle-sections in))))
              (loop
                ;; Fixture offsets identify the first non-whitespace byte.
                (peek-char t in nil eof)
                (setf offset (file-position in))
                (multiple-value-bind (form form-package) (read-case-form in name offset eof)
                  (when (eq form eof) (return))
                  (let ((form-end (file-position in)))
                    (multiple-value-bind (expected expected-package)
                        (if (eq form-package :long-float-overflow)
                            (let ((*read-suppress* t)) (read in))
                            (read-case-expected in name form))
                      ;; LISP:T is the oracle for an ANSI IN-PACKAGE fixture.
                      (when (and (string= name "pack11") (equal expected-package "LISP")
                                 (equal form '(progn (in-package "PACK11-P2") t)))
                        (setf expected t expected-package nil))
                      (incf index)
                      (format journal "(:case ~D ~D)~%" index offset)
                      (finish-output journal)
                      (setf form (adapt-case-form name index form expected)
                            expected (audited-expected name index expected))
                      (cond ((or form-package expected-package (extension-form-p form name)
                                 (foreign-float-width-p sections form-end form)
                                 (member index (cdr (assoc name *nonportable-oracles* :test #'string=)))
                                 (nonportable-case-p name form expected))
                             (format journal ":skip~%")
                             (finish-output journal))
                            ((eq :fail (run-case name index offset form expected mode
                                                 journal report verbose failures))
                             (incf failures)))))))))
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
