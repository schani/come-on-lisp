;;;; Come On Lisp — Runtime Evaluator, Compiler Hooks, LOAD, Time, CLI & Interactive REPL

(in-package #:cl-user)

;;; ============================================================================
;;; Runtime Compiler / Evaluator Hooks (Upgraded to Native JIT by driver.lisp!)
;;; ============================================================================

(defvar *jit-compile-hook* nil)       ; (lambda (name lambda-expr) -> compiled-fn)
(defvar *jit-eval-hook* nil)          ; (lambda (form) -> values)
(defvar *jit-disassemble-hook* nil)   ; (lambda (fn) -> nil)
(defvar *jit-compile-file-hook* nil)  ; (lambda (path &key output-file ...) -> ...)
(defvar *jit-load-fasl-hook* nil)     ; (lambda (path &key verbose print) -> t)
(defvar *jit-lexical-hook* nil)       ; (lambda (form vars fns blocks tags redefined) -> compiled thunk or NIL)

(defvar *load-verbose* nil)
(defvar *load-print* nil)
(defvar *load-pathname* nil)
(defvar *load-truename* nil)
(defvar *compile-verbose* nil)
(defvar *compile-print* nil)
(defvar *compile-file-pathname* nil)
(defvar *compile-file-truename* nil)
(defvar *modules* nil)

;; REPL history variables
(defvar * nil)
(defvar ** nil)
(defvar *** nil)
(defvar + nil)
(defvar ++ nil)
(defvar +++ nil)
(defvar / nil)
(defvar // nil)
(defvar /// nil)
(defvar - nil)

;;; ============================================================================
;;; Time & System Introspection
;;; ============================================================================

(defconstant internal-time-units-per-second 1000000000)

(defun get-internal-real-time ()
  (%rt-call 53)) ; RT_OS_REAL_TIME_NS

(defun get-internal-run-time ()
  (%rt-call 54)) ; RT_OS_RUN_TIME_NS

(defun get-universal-time ()
  (%rt-call 184))

(setf (compiler-macro-function 'get-universal-time)
      (lambda (form env)
        (declare (ignore env))
        (if (equal form '(get-universal-time)) '(%rt-call 184) form)))

(defmacro %decode-calendar (seconds timezone daylight &optional fast)
  (let ((div (if fast '%fixnum-div 'floor))
        (mod (if fast '%fixnum-rem 'mod)))
    `(let* ((minutes (,div ,seconds 60))
            (hours (,div minutes 60))
            (days (,div hours 24))
            ;; Gregorian eras begin on March 1 of a multiple-of-400 year.
            (civil (+ days 693901))
            (era (,div civil 146097))
            (day-of-era (- civil (* era 146097)))
            (year-of-era (,div (+ (- day-of-era (,div day-of-era 1460))
                                 (- (,div day-of-era 36524) (,div day-of-era 146096)))
                              365))
            (day-of-year (- day-of-era
                            (+ (* 365 year-of-era)
                               (- (,div year-of-era 4) (,div year-of-era 100)))))
            (march-month (,div (+ (* 5 day-of-year) 2) 153))
            (day (+ 1 (- day-of-year (,div (+ (* 153 march-month) 2) 5))))
            (month (+ march-month (if (< march-month 10) 3 -9)))
            (year (+ (* era 400) year-of-era (if (<= month 2) 1 0))))
       ,@(when fast
           '((declare (fixnum minutes hours days civil era day-of-era year-of-era
                              day-of-year march-month day month year))))
       (values (,mod ,seconds 60) (,mod minutes 60) (,mod hours 24)
               day month year (,mod days 7) ,daylight ,timezone))))

(defun %decode-calendar-fast (fast-seconds timezone daylight)
  (declare (optimize (speed 3) (safety 0)) (fixnum fast-seconds))
  (%decode-calendar fast-seconds timezone daylight t))

(defun %local-time-offset (ut)
  (let* ((unix (- ut 2208988800))
         ;; Map years beyond 9999 into a matching Gregorian cycle for libc.
         (clock (if (> unix 253402300799)
                    (+ 946684800 (mod (- unix 946684800) 12622780800))
                    unix))
         (zone (%rt-call 448 clock)))
    (unless zone (error "Cannot determine local timezone for ~S" ut))
    (if (consp zone) (values (car zone) (cdr zone)) (values zone nil))))

(defun decode-universal-time (universal-time &optional time-zone)
  (let ((seconds universal-time) (daylight nil))
    (cond ((null time-zone)
           (multiple-value-bind (east standard-east) (%local-time-offset universal-time)
             (setq seconds (+ seconds east)
                   daylight (not (null standard-east))
                   time-zone (/ (- (or standard-east east)) 3600))))
          ((not (eql time-zone 0)) (decf seconds (* time-zone 3600))))
    (if (and (%fixnump seconds) (>= seconds 0))
        (%decode-calendar-fast seconds time-zone daylight)
        (%decode-calendar seconds time-zone daylight))))

(defun get-decoded-time ()
  (decode-universal-time (get-universal-time)))

(defun encode-universal-time (second minute hour date month year &optional time-zone)
  (let ((y year))
    (when (and (>= y 0) (< y 100))
      (let ((cur-year (nth-value 5 (get-decoded-time))))
        (let* ((cand (+ (* (floor cur-year 100) 100) y))
               (diff (- cand cur-year)))
          (setq y (cond
                    ((> diff 50) (- cand 100))
                    ((< diff -50) (+ cand 100))
                    (t cand))))))
    (let* ((early (<= month 2))
           (march-year (if early (1- y) y))
           (era (floor march-year 400))
           (year-of-era (- march-year (* era 400)))
           (march-month (+ month (if early 9 -3)))
           (days (- (+ (* era 146097)
                       (* year-of-era 365)
                       (- (floor year-of-era 4) (floor year-of-era 100))
                       (floor (+ (* 153 march-month) 2) 5)
                       (1- date))
                    693901))
           (local (+ (* (+ (* (+ (* days 24) hour) 60) minute) 60) second)))
      (if time-zone
          (+ local (* time-zone 3600))
          (let ((guess (- local (%local-time-offset local))))
            (- local (%local-time-offset guess)))))))

(defun sleep (seconds)
  (unless (and (realp seconds) (>= seconds 0)) (%type-error seconds '(real 0)))
  (when (> seconds 0)
    (let ((ns (truncate (* (%to-double seconds) 1000000000.0d0))))
      (%rt-call 56 ns)))
  nil)

(defmacro time (form)
  (let ((t0 (gensym "T0-"))
        (r0 (gensym "R0-"))
        (t1 (gensym "T1-"))
        (r1 (gensym "R1-")))
    `(let ((,t0 (get-internal-real-time))
           (,r0 (get-internal-run-time)))
       (multiple-value-prog1 ,form
         (let ((,t1 (get-internal-real-time))
               (,r1 (get-internal-run-time)))
           (format *trace-output*
                   "~&Evaluation took:~%  ~,6F seconds of real time~%  ~,6F seconds of run time~%"
                   (/ (%to-double (- ,t1 ,t0)) 1000000000.0d0)
                   (/ (%to-double (- ,r1 ,r0)) 1000000000.0d0))
           (finish-output *trace-output*))))))

(defun lisp-implementation-type () "Come On Lisp")
(defun lisp-implementation-version () "0.1.5")
(defun machine-type () "ARM64")
(defun machine-version () "Apple Silicon")
(defun machine-instance () "localhost")
(defun software-type () "Darwin")
(defun software-version () "macOS")
(defun short-site-name () "localhost")
(defun long-site-name () "localhost")

(defun command-line-arguments ()
  (let* ((vec (%rt-call 58)) ; RT_OS_ARGS -> simple-vector of strings
         (res nil))
    (dotimes (i (length vec))
      (push (svref vec i) res))
    (nreverse res)))

(defun getenv (name)
  (%rt-call 52 name))

(defun gc (&key full)
  (declare (ignore full))
  (%rt-call 0) ; RT_GC_COLLECT
  nil)

(defun room (&optional (x :default))
  (declare (ignore x))
  (format t "~&Come On Lisp (ARM64) — Exact Copying Semi-Space GC~%")
  (values))

(defun quit (&optional (code 0))
  (finish-output *standard-output*)
  (finish-output *error-output*)
  (%rt-call 57 code))

(defun exit (&key (code 0))
  (quit code))

(defun save-lisp-and-die (path &key (toplevel #'%col-main))
  (finish-output *standard-output*)
  (finish-output *error-output*)
  (clear-input *standard-input*)
  (let* ((ns (namestring path))
         (rc (%rt-call 60 ns toplevel))) ; RT_SAVE_CORE
    (unless rc
      (error "SAVE-LISP-AND-DIE: failed saving core to ~A" ns))
    (%rt-call 57 0)))

;;; ============================================================================
;;; Unified Fast Tree-Walking Evaluator (Cold Bootstrap + Zero-JIT EVAL Path)
;;; Environment:
;;;   vars   alist: (sym . val) | (sym . *%feval-special-marker*) | (sym . (*%feval-smac-tag* . expansion))
;;;   fns    alist: (name . fast-fn-vec) | (name . fn) | (name . (*%feval-macro-tag* . expander))
;;;   blocks alist: (block-name . catch-tag-cons)
;;;   tags   alist: (label . (tb-catch-tag . body-tail))
;;; ============================================================================

(defvar *%interp-specials* (make-hash-table :test 'eq))
(defvar *%feval-special-marker* (cons :feval-special nil))
(defvar *%feval-smac-tag* (cons :feval-smac nil))
(defvar *%feval-macro-tag* (cons :feval-macro nil))
(defvar *%feval-done-sentinel* (cons :feval-done nil))
(defvar *%feval-fn-tag* (cons :feval-fn nil))

;;; Loop iterations and closure calls tick. Code that is still running after
;;; +%FEVAL-HOT-TICKS+ is compiled in its interpreted environment.
(defconstant +%feval-hot-ticks+ 10000)
(defvar *%feval-ticks* 0)

(defmacro %feval-hot-p (start)
  "Tick, and return true when START is more than +%FEVAL-HOT-TICKS+ ticks ago."
  `(let ((now (+ (the fixnum *%feval-ticks*) 1)))
     (declare (fixnum now))
     (setq *%feval-ticks* now)
     (> (- now (the fixnum ,start)) +%feval-hot-ticks+)))

(defvar *%feval-compiling* nil)

(defun %feval-compile (form vars fns blocks tags &optional redefined)
  (and *jit-lexical-hook* (not *%feval-compiling*)
       (let ((*%feval-compiling* t) (*gensym-counter* *gensym-counter*))
         (funcall *jit-lexical-hook* form vars fns blocks tags redefined))))

(defun %feval-restart-tick ()
  "The start tick of code that is being compiled: try once, but not while the compiler runs."
  (if *%feval-compiling* *%feval-ticks* most-positive-fixnum))

(defmacro %feval-hot-step (native start forms vars fns blocks tags)
  "Run the loop body FORMS once. NATIVE and START are the loop's state variables."
  `(progn
     (when (and (null ,native) (%feval-hot-p ,start))
       (setq ,start (%feval-restart-tick)
             ,native (%feval-compile (cons 'progn ,forms) ,vars ,fns ,blocks ,tags)))
     (if ,native
         (funcall (the function ,native))
         (%feval-progn ,forms ,vars ,fns ,blocks ,tags))))

(defun %interp-special-p (sym)
  (or (gethash sym *%interp-specials*)
      ;; Symbol flags bit 0 = special!
      (let ((f (%sym-flags sym)))
        (and (fixnump f) (not (= (logand f 1) 0))))))

(defun %unbound-variable-error (sym)
  (restart-case (error 'unbound-variable :name sym)
    (use-value (value) value)
    (store-value (value) (set sym value))))

(defun %interp-mark-special (sym)
  (when (nth-value 1 (%symbol-macro-expansion sym))
    (error 'program-error))
  (setf (gethash sym *%interp-specials*) t)
  (let ((f (%sym-flags sym)))
    (%sym-set-flags sym (logior (if (fixnump f) f 0) 1))))

(defun %env-vars (e)   (svref e 0))
(defun %env-fns (e)    (svref e 1))
(defun %env-blocks (e) (svref e 2))
(defun %env-tags (e)   (svref e 3))

(defun %make-env (&optional vars fns blocks tags)
  (let ((e (%alloc-vec 8 4 8)))
    (%svset e 0 vars)
    (%svset e 1 fns)
    (%svset e 2 blocks)
    (%svset e 3 tags)
    e))

(defun %interp-macroexpand-1 (form env)
  (cond
    ((symbolp form)
     (let ((cell (assoc form (%env-vars env) :test #'eq)))
       (if cell
           (let ((v (cdr cell)))
             (if (and (consp v) (eq (car v) *%feval-smac-tag*))
                 (values (cdr v) t)
                 (values form nil)))
           (multiple-value-bind (gexp found) (%symbol-macro-expansion form)
             (if found (values gexp t) (values form nil))))))
    ((and (consp form) (symbolp (car form)))
     (let* ((op (car form))
            (lf (assoc op (%env-fns env) :test #'eq)))
       (if lf
           (let ((e (cdr lf)))
             (if (and (consp e) (eq (car e) *%feval-macro-tag*))
                 (values (funcall (or *macroexpand-hook* #'funcall) (cdr e) form env) t)
                 (values form nil)))
           (let ((gm (macro-function op)))
             (if gm
                 (values (funcall (or *macroexpand-hook* #'funcall) gm form env) t)
                 (values form nil))))))
    (t (values form nil))))

(defun %feval-macroexpand-1 (form vars fns blocks tags)
  (if (or vars fns)
      (macroexpand-1 form (%make-env vars fns blocks tags))
      (macroexpand-1 form)))

(defun %interp-eval-with-dyn-bindings (dyn-pairs thunk)
  (if dyn-pairs
      (progv (mapcar #'car dyn-pairs) (mapcar #'cdr dyn-pairs) (funcall thunk))
      (funcall thunk)))

(defvar *%interp-closure-blocks* (list (cons (cons :interp-closure nil) nil)))

(defun %interp-make-closure (ll body vars fns blocks tags &optional name)
  (multiple-value-bind (forms decl-specials) (%feval-skip-decls body t)
    (let ((req nil) (opt nil) (rest-var nil) (keys nil) (keyp nil) (allow-others nil) (aux nil)
          (mode :req))
      (dolist (item ll)
        (cond
          ((eq item '&optional)        (setq mode :opt))
          ((or (eq item '&rest) (eq item '&body)) (setq mode :rest))
          ((eq item '&key)             (setq mode :key keyp t))
          ((eq item '&allow-other-keys) (setq allow-others t))
          ((eq item '&aux)             (setq mode :aux))
          (t
           (case mode
             (:req (push item req))
             (:opt (push (if (consp item) (list (first item) (second item) (third item)) (list item nil nil)) opt))
             (:rest (setq rest-var item))
             (:key
              (let* ((vspec (if (consp item) (first item) item))
                     (init  (if (consp item) (second item) nil))
                     (supp  (if (consp item) (third item) nil))
                     (kw    (if (consp vspec) (first vspec)
                                (intern (symbol-name vspec) *keyword-package*)))
                     (var   (if (consp vspec) (second vspec) vspec)))
                (push (list kw var init supp) keys)))
             (:aux (push (if (consp item) (list (first item) (second item)) (list item nil)) aux))))))
      (setq req (nreverse req) opt (nreverse opt) keys (nreverse keys) aux (nreverse aux))
      (let ((allowed (mapcar #'car keys))
            (cblocks (or blocks *%interp-closure-blocks*))
            (wrapped-forms (if name
                               (list `(block ,(if (consp name) (second name) name) ,@forms))
                               forms)))
        (lambda (&rest args)
          (let ((cvars vars)
                (dyn-bindings nil)
                (cur-args args))
            (flet ((bind-var (sym val)
                     (if (or (%interp-special-p sym) (member sym decl-specials :test #'eq))
                         (progn
                           (push (cons sym val) dyn-bindings)
                           (push (cons sym *%feval-special-marker*) cvars))
                         (push (cons sym val) cvars)))
                   (eval-init (init-form)
                     (%interp-eval-with-dyn-bindings
                      (reverse dyn-bindings)
                      (lambda () (%feval init-form cvars fns cblocks tags)))))
              (dolist (r req)
                (when (null cur-args)
                  (error 'simple-program-error :format-control "Too few arguments to ~S" :format-arguments (list name)))
                (bind-var r (car cur-args))
                (setq cur-args (cdr cur-args)))
              (dolist (o opt)
                (let ((ov (first o)) (oinit (second o)) (osupp (third o)))
                  (if cur-args
                      (progn (bind-var ov (car cur-args))
                             (when osupp (bind-var osupp t))
                             (setq cur-args (cdr cur-args)))
                      (progn (bind-var ov (eval-init oinit))
                             (when osupp (bind-var osupp nil))))))
              (when (and cur-args (not rest-var) (not keyp))
                (error 'simple-program-error :format-control "Too many arguments to ~S" :format-arguments (list name)))
              (when rest-var (bind-var rest-var cur-args))
              (when keyp
                (%check-keyword-arguments cur-args allowed name allow-others)
                (dolist (k keys)
                  (let ((kw (first k)) (kv (second k)) (kinit (third k)) (ksupp (fourth k))
                        (found nil) (kval nil))
                    (do ((p cur-args (cddr p))) ((null p))
                      (when (eq (car p) kw)
                        (setq found t kval (cadr p))
                        (return)))
                    (if found
                        (progn (bind-var kv kval) (when ksupp (bind-var ksupp t)))
                        (progn (bind-var kv (eval-init kinit)) (when ksupp (bind-var ksupp nil)))))))
              (dolist (a aux)
                (bind-var (first a) (eval-init (second a))))
              (dolist (sp decl-specials)
                (unless (assoc sp dyn-bindings :test #'eq)
                  (push (cons sp *%feval-special-marker*) cvars)))
              (%interp-eval-with-dyn-bindings
               (nreverse dyn-bindings)
               (lambda () (%feval-progn wrapped-forms cvars fns cblocks tags))))))))))

(defun %interp-make-macro-expander (mname mll mbody vars fns blocks tags)
  (multiple-value-bind (plain-p nargs) (%feval-plain-ll-p mll)
    (declare (ignore nargs))
    (when plain-p
      (multiple-value-bind (forms decl-sp) (%feval-skip-decls mbody t)
        (when (null decl-sp)
          (let ((needs-block (%feval-needs-block-p forms mname)))
            (return-from %interp-make-macro-expander
              (lambda (form env)
                (declare (ignore env))
                (let ((arg-tail (cdr form))
                      (call-vars vars)
                      (p mll))
                  (do () ((null p))
                    (unless (consp arg-tail)
                      (error 'program-error
                             :format-control "Too few arguments to macro ~S"
                             :format-arguments (list mname)))
                    (push (cons (car p) (car arg-tail)) call-vars)
                    (setq p (cdr p) arg-tail (cdr arg-tail)))
                  (when arg-tail
                    (error 'program-error
                           :format-control "Too many arguments to macro ~S"
                           :format-arguments (list mname)))
                  (if needs-block
                      (let ((btag (cons mname nil)))
                        (catch btag
                          (%feval-progn forms call-vars fns (cons (cons mname btag) blocks) tags)))
                      (%feval-progn forms call-vars fns blocks tags))))))))))
  (multiple-value-bind (clean-ll whole-var env-var) (%strip-env-param mll t)
    ;; Convert dotted tail in clean-ll to &rest for destructuring-bind compatibility
    (let ((fixed-ll nil) (tail clean-ll))
      (do () ((null tail) (setq clean-ll (nreverse fixed-ll)))
        (if (not (consp tail))
            (progn (push '&rest fixed-ll) (push tail fixed-ll) (setq clean-ll (nreverse fixed-ll)) (return))
            (progn (push (car tail) fixed-ll) (setq tail (cdr tail))))))
    (multiple-value-bind (decls doc forms) (%split-decls mbody t)
      (declare (ignore doc))
      (let ((fs (gensym "MFORM-")) (es (gensym "MENV-")))
        (%interp-make-closure
         (list fs es)
         (list `(let (,@(when (and whole-var (symbolp whole-var)) `((,whole-var ,fs)))
                      ,@(when env-var `((,env-var ,es))))
                  (destructuring-bind ,(if (consp whole-var) (cons whole-var clean-ll) clean-ll)
                      ,(if (consp whole-var) `(cons ,fs (cdr ,fs)) `(cdr ,fs))
                    ,@decls
                    (block ,mname ,@forms))))
         vars fns blocks tags)))))

(defun %interp-eval (form env)
  (%feval form (%env-vars env) (%env-fns env) (%env-blocks env) (%env-tags env)))

;;; ============================================================================
;;; Fast Direct Tree-Walking Evaluator (Zero-JIT path for one-shot EVAL forms)
;;; ============================================================================

(defun %feval-plain-var-p (sym)
  (declare (optimize (speed 3) (safety 0)))
  (and sym (symbolp sym)
       (= (%fixnum-logand (%sym-flags sym) 3) 0)
       (not (member sym lambda-list-keywords :test #'eq))))

(defun %feval-skip-decls (body &optional allow-doc)
  (declare (optimize (speed 3) (safety 0)))
  (unless (and (consp body)
               (or (and allow-doc (stringp (car body)) (consp (cdr body)))
                   (and (consp (car body)) (eq (caar body) 'declare))))
    (return-from %feval-skip-decls (values body nil)))
  (let ((cur body) (specials nil) (seen-doc nil))
    (tagbody
     lp
       (when (consp cur)
         (let ((item (car cur)))
           (cond
             ((and (consp item) (eq (car item) 'declare))
              (dolist (d (cdr item))
                (when (and (consp d) (eq (car d) 'special))
                  (dolist (s (cdr d)) (push s specials))))
              (setq cur (cdr cur))
              (go lp))
             ((and allow-doc (not seen-doc) (stringp item) (consp (cdr cur)))
              (setq seen-doc t cur (cdr cur))
              (go lp))))))
    (values cur specials)))

(defun %feval-plain-ll-p (ll)
  (declare (optimize (speed 3) (safety 0)))
  (let ((count 0) (p ll))
    (declare (fixnum count))
    (tagbody
     lp
       (when (null p) (return-from %feval-plain-ll-p (values t count)))
       (unless (consp p) (return-from %feval-plain-ll-p (values nil 0)))
       (let ((v (car p)))
         (unless (%feval-plain-var-p v)
           (return-from %feval-plain-ll-p (values nil 0)))
         ;; Check duplicate parameter names
         (do ((q (cdr p) (cdr q))) ((not (consp q)))
           (when (eq (car q) v) (return-from %feval-plain-ll-p (values nil 0)))))
       (incf count)
       (setq p (cdr p))
       (go lp))))

(defun %feval-fast-fn-p (x)
  (declare (optimize (speed 3) (safety 0)))
  (and (%otherp-wt x 8) (eq (%svref x 0) *%feval-fn-tag*)))

(defun %feval-needs-block-p (forms fname)
  (declare (optimize (speed 3) (safety 0)))
  (labels ((scan (x)
             (cond
               ((atom x) nil)
               ((eq (car x) 'quote) nil)
               ((eq (car x) 'return-from)
                (or (eq (cadr x) fname) (scan (caddr x))))
               ((and (symbolp (car x))
                     (or (member (car x) '(if progn when unless and or setq) :test #'eq)
                         (= (%fixnum-logand (%sym-flags (car x)) 12) 0)))
                (do ((p (cdr x) (cdr p))) ((not (consp p)) nil)
                  (when (scan (car p)) (return t))))
               (t t))))
    (do ((p forms (cdr p))) ((not (consp p)) nil)
      (when (scan (car p)) (return t)))))

(defun %feval-native-group (entry)
  "ENTRY and the functions its LABELS defines with it."
  (declare (optimize (speed 3) (safety 0)))
  (let ((fns (%svref entry 5)) (group nil))
    (dolist (pair fns)
      (let ((e (cdr pair)))
        (when (and (%feval-fast-fn-p e) (eq (%svref e 5) fns) (eq (%svref e 4) (%svref entry 4))
                   (not (assoc (car pair) group :test #'eq)))
          (push pair group))))
    (if (assoc (%svref entry 1) group :test #'eq) group nil)))

(defun %feval-promote-fn (entry &optional (group (%feval-native-group entry)))
  "Compile ENTRY and return its native function, or NIL."
  (declare (optimize (speed 3) (safety 0)))
  (%svset entry 12 (%feval-restart-tick))
  (let* ((name (%svref entry 1))
         (thunk (%feval-compile
                 (if group
                     `(labels ,(mapcar (lambda (pair)
                                         (list* (car pair) (%svref (cdr pair) 2) (%svref (cdr pair) 3)))
                                       group)
                        (list ,@(mapcar (lambda (pair) `(function ,(car pair))) group)))
                     `(list (lambda ,(%svref entry 2)
                              ,@(if (%svref entry 9)
                                    `((block ,name ,@(%svref entry 3)))
                                    (%svref entry 3)))))
                 (%svref entry 4)
                 (%svref entry 5)
                 (%svref entry 6) (%svref entry 7) (mapcar #'car group))))
    (when (and group (null thunk))
      (return-from %feval-promote-fn (%feval-promote-fn entry nil)))
    (when thunk
      (let ((natives (funcall (the function thunk))))
        (if group
            (dolist (pair group)
              (%svset (cdr pair) 11 (car natives))
              (setq natives (cdr natives)))
            (%svset entry 11 (car natives)))))
    (%svref entry 11)))

(defun %feval-native-fn (entry)
  "The native function of ENTRY if it has one or is hot enough to get one now, else NIL."
  (declare (optimize (speed 3) (safety 0)))
  (or (%svref entry 11)
      (let ((start (%svref entry 12)))
        (cond ((null start) (%svset entry 12 *%feval-ticks*) nil)
              ((%feval-hot-p start) (%feval-promote-fn entry))
              (t nil)))))

(defun %feval-apply-fast-fn-list (entry call-args)
  (declare (optimize (speed 3) (safety 0)))
  (unless (and (%otherp-wt entry 8) (eq (%svref entry 0) *%feval-fn-tag*))
    (return-from %feval-apply-fast-fn-list (apply entry call-args)))
  (let ((native (%feval-native-fn entry)))
    (when native (return-from %feval-apply-fast-fn-list (%apply-list native call-args))))
  (let* ((params (%svref entry 2))
         (body (%svref entry 3))
         (cenv (%svref entry 4))
         (cfns (%svref entry 5))
         (cblocks (%svref entry 6))
         (ctags (%svref entry 7))
         (needs-block (%svref entry 9))
         (p params)
         (a call-args))
    (tagbody
     lp
       (when (null p)
         (when a
           (error 'simple-program-error
                  :format-control "Too many arguments to ~S"
                  :format-arguments (list (%svref entry 1))))
         (go run))
       (when (null a)
         (error 'simple-program-error
                :format-control "Too few arguments to ~S"
                :format-arguments (list (%svref entry 1))))
       (setq cenv (cons (cons (car p) (car a)) cenv)
             p (cdr p) a (cdr a))
       (go lp)
     run)
    (if needs-block
        (let ((btag (cons (%svref entry 1) nil)))
          (catch btag
            (%feval-progn body cenv cfns (cons btag cblocks) ctags)))
        (%feval-progn body cenv cfns cblocks ctags))))

(defun %feval-make-fn (fname ll fbody vars fns blocks tags &optional named-p)
  (declare (optimize (speed 3) (safety 0)))
  (multiple-value-bind (fforms fsp) (%feval-skip-decls fbody t)
    (multiple-value-bind (plain arity) (%feval-plain-ll-p ll)
      (if (and (or (not named-p) (symbolp fname)) plain (null fsp))
          (let ((entry (%alloc-vec 8 13 8)))
            (%svset entry 0 *%feval-fn-tag*)
            (%svset entry 1 (and named-p fname))
            (%svset entry 2 ll)
            (%svset entry 3 fforms)
            (%svset entry 4 vars)
            (%svset entry 5 fns)
            (%svset entry 6 (or blocks *%interp-closure-blocks*))
            (%svset entry 7 tags)
            (%svset entry 8 arity)
            (%svset entry 9 (and named-p (%feval-needs-block-p fforms fname)))
            (%svset entry 10 nil)
            (%svset entry 11 nil)
            (%svset entry 12 nil)
            entry)
          (%interp-make-closure ll fbody vars fns blocks tags (and named-p fname))))))

(defun %feval-materialize-fn (entry)
  (if (and (%otherp-wt entry 8) (eq (%svref entry 0) *%feval-fn-tag*))
      (or (%svref entry 10)
          (let ((fn (macrolet ((entry-lambda (&rest params)
                                 `(lambda ,params
                                    (let ((native (%svref entry 11)))
                                      (if native
                                          (funcall (the function native) ,@params)
                                          (%feval-apply-fast-fn-list entry (list ,@params)))))))
                      (case (%svref entry 8)
                        (0 (entry-lambda))
                        (1 (entry-lambda a))
                        (2 (entry-lambda a b))
                        (3 (entry-lambda a b c))
                        (t (lambda (&rest call-args) (%feval-apply-fast-fn-list entry call-args)))))))
            (%svset entry 10 fn)
            fn))
      entry))

(defun %feval-fn-objects (fn)
  "The function to call for the interpreter's local function FN, and its function object."
  (if (%feval-fast-fn-p fn)
      (let ((object (%feval-materialize-fn fn)))
        (cons (or (%svref fn 11) object) object))
      (cons fn fn)))

(defun %feval-progn (forms vars fns blocks tags)
  (declare (optimize (speed 3) (safety 0)))
  (if (null forms)
      nil
      (let ((cur forms))
        (tagbody
         lp
           (let ((nxt (cdr cur)))
             (when (null nxt)
               (return-from %feval-progn (%feval (car cur) vars fns blocks tags)))
             (%feval (car cur) vars fns blocks tags)
             (setq cur nxt)
             (go lp))))))

(defun %feval-call-global (fn args vars fns blocks tags)
  (declare (optimize (speed 3) (safety 0)))
  (cond
    ((null args) (funcall fn))
    ((null (cdr args))
     (funcall fn (%feval (car args) vars fns blocks tags)))
    ((null (cddr args))
     (let ((a1 (%feval (car args) vars fns blocks tags))
           (a2 (%feval (cadr args) vars fns blocks tags)))
       (funcall fn a1 a2)))
    ((null (cdddr args))
     (let ((a1 (%feval (car args) vars fns blocks tags))
           (a2 (%feval (cadr args) vars fns blocks tags))
           (a3 (%feval (caddr args) vars fns blocks tags)))
       (funcall fn a1 a2 a3)))
    ((null (cddddr args))
     (let ((a1 (%feval (car args) vars fns blocks tags))
           (a2 (%feval (cadr args) vars fns blocks tags))
           (a3 (%feval (caddr args) vars fns blocks tags))
           (a4 (%feval (cadddr args) vars fns blocks tags)))
       (funcall fn a1 a2 a3 a4)))
    (t
     (let ((ev nil))
       (dolist (a args) (push (%feval a vars fns blocks tags) ev))
       (%apply-list fn (nreverse ev))))))

(defun %feval-call-fast-fn (entry args vars fns blocks tags)
  (declare (optimize (speed 3) (safety 0)))
  (let ((native (%feval-native-fn entry)))
    (when native
      (return-from %feval-call-fast-fn (%feval-call-global native args vars fns blocks tags))))
  (let* ((arity (the fixnum (%svref entry 8)))
         (params (%svref entry 2))
         (body (%svref entry 3))
         (cenv (%svref entry 4))
         (cfns (%svref entry 5))
         (cblocks (%svref entry 6))
         (ctags (%svref entry 7))
         (needs-block (%svref entry 9)))
    (cond
      ((and (= arity 0) (null args)))
      ((and (= arity 1) (consp args) (null (cdr args)))
       (let ((a1 (%feval (car args) vars fns blocks tags)))
         (setq cenv (cons (cons (car params) a1) cenv))))
      ((and (= arity 2) (consp args) (consp (cdr args)) (null (cddr args)))
       (let ((a1 (%feval (car args) vars fns blocks tags))
             (a2 (%feval (cadr args) vars fns blocks tags)))
         (setq cenv (cons (cons (cadr params) a2)
                          (cons (cons (car params) a1) cenv)))))
      ((and (= arity 3) (consp args) (consp (cdr args)) (consp (cddr args)) (null (cdddr args)))
       (let ((a1 (%feval (car args) vars fns blocks tags))
             (a2 (%feval (cadr args) vars fns blocks tags))
             (a3 (%feval (caddr args) vars fns blocks tags)))
         (setq cenv (cons (cons (caddr params) a3)
                          (cons (cons (cadr params) a2)
                                (cons (cons (car params) a1) cenv))))))
      (t
       (let ((ev nil))
         (dolist (a args) (push (%feval a vars fns blocks tags) ev))
         (return-from %feval-call-fast-fn (%feval-apply-fast-fn-list entry (nreverse ev))))))
    (if needs-block
        (let ((btag (cons (%svref entry 1) nil)))
          (catch btag
            (%feval-progn body cenv cfns (cons btag cblocks) ctags)))
        (%feval-progn body cenv cfns cblocks ctags))))

(defun %feval-tagbody (args vars fns blocks tags)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((tb-tag (cons :tb nil))
         (done *%feval-done-sentinel*)
         (local-segs nil)
         (new-tags tags)
         (start *%feval-ticks*)
         (p args))
    (declare (fixnum start))
    (tagbody
     slp
       (when (null p) (go sdn))
       (when (atom (car p))
         (let ((lbl (car p)) (tail (cdr p)))
           (when (assoc lbl local-segs :test #'eql)
             (error 'simple-program-error :format-control "The tag ~S appears more than once in a TAGBODY."
                                          :format-arguments (list lbl)))
           (push (cons lbl tail) local-segs)
           (push (cons lbl (cons tb-tag tail)) new-tags)))
       (setq p (cdr p))
       (go slp)
     sdn)
    (let ((cur args)
          (thrown nil)
          (fast-macros (and (null fns) (eq *macroexpand-hook* #'funcall))))
      (macrolet ((jump (seg)
                   ;; A hot loop finishes in native code.
                   `(progn
                      (when (%feval-hot-p start)
                        (setq start (%feval-restart-tick))
                        (let ((native (%feval-compile `(tagbody (go ,(car ,seg)) ,@args) vars fns blocks tags)))
                          (when native
                            (funcall (the function native))
                            (return-from %feval-tagbody nil))))
                      (setq cur (cdr ,seg)))))
       (tagbody
       tlp
         (let ((jumped
                 (catch tb-tag
                   (when thrown (jump (rassoc cur local-segs :test #'eq)))
                   (tagbody
                    flp
                      (when (null cur) (return-from %feval-tagbody nil))
                      (let ((form (car cur)))
                        (when (consp form)
                          (let ((op (car form)))
                            (cond
                              ((and (eq op 'go) (consp (cdr form)) (null (cddr form)))
                               (let ((seg (assoc (cadr form) local-segs :test #'eql)))
                                 (when seg
                                   (jump seg)
                                   (go flp))))
                              ((and (or (and fast-macros (or (eq op 'when) (eq op 'unless)))
                                        (eq op 'if))
                                    (consp (cdr form)) (consp (cddr form)) (null (cdddr form))
                                    (consp (caddr form)) (eq (car (caddr form)) 'go)
                                    (consp (cdr (caddr form))) (null (cddr (caddr form))))
                               (let ((seg (assoc (cadr (caddr form)) local-segs :test #'eql)))
                                 (when seg
                                   (let ((cond-val (%feval (cadr form) vars fns blocks new-tags)))
                                     (if (if (eq op 'unless) (not cond-val) cond-val)
                                         (jump seg)
                                         (setq cur (cdr cur))))
                                   (go flp))))))
                          (%feval form vars fns blocks new-tags)))
                      (setq cur (cdr cur))
                      (go flp))
                   done)))
           (when (eq jumped done) (return-from %feval-tagbody nil))
           (setq cur jumped thrown t)
           (go tlp)))))))

(defun %feval-contains-sym-p (form sym)
  (cond
    ((eq form sym) t)
    ((atom form) nil)
    ((eq (car form) 'quote) nil)
    (t (or (%feval-contains-sym-p (car form) sym)
           (%feval-contains-sym-p (cdr form) sym)))))

(defun %feval-loop-kw-p (x name)
  (and (symbolp x) (string-equal (symbol-name x) name)))

(defun %feval-loop-pat-p (pat seen)
  "Return updated seen list if PAT is a valid loop destructuring pattern, or :invalid."
  (cond
    ((null pat) seen)
    ((symbolp pat)
     (if (and (%feval-plain-var-p pat) (not (member pat seen :test #'eq)))
         (cons pat seen)
         :invalid))
    ((consp pat)
     (let ((s1 (%feval-loop-pat-p (car pat) seen)))
       (if (eq s1 :invalid) :invalid (%feval-loop-pat-p (cdr pat) s1))))
    (t :invalid)))

(defun %feval-parse-loop-action (cur)
  "Parse trailing ((SUM|COUNT|COLLECT|DO) body-expr) and return (values action body-expr) or NIL."
  (when (and (consp cur) (consp (cdr cur)) (null (cddr cur)))
    (let* ((akw (car cur))
           (action
             (cond
               ((or (%feval-loop-kw-p akw "SUM") (%feval-loop-kw-p akw "SUMMING")) :sum)
               ((or (%feval-loop-kw-p akw "COUNT") (%feval-loop-kw-p akw "COUNTING")) :count)
               ((or (%feval-loop-kw-p akw "COLLECT") (%feval-loop-kw-p akw "COLLECTING")) :collect)
               ((or (%feval-loop-kw-p akw "DO") (%feval-loop-kw-p akw "DOING")) :do)
               (t nil)))
           (body-expr (cadr cur)))
      (when (and action
                 (or (not (eq action :do)) (consp body-expr))
                 (not (%feval-contains-sym-p body-expr 'loop-finish)))
        (values action body-expr)))))

(defun %feval-parse-simple-loop (args)
  "Match simple single-clause LOOP forms:
   1. (FOR/AS var [FROM/UPFROM start] (BELOW|TO|UPTO) limit [BY step] (SUM|COUNT|COLLECT|DO) expr)
   2. (FOR/AS var-or-pat IN list-expr [BY step-fn] (SUM|COUNT|COLLECT|DO) expr)
   3. (FOR/AS var BEING (THE|EACH) (HASH-KEY[S]|HASH-VALUE[S]) (OF|IN) ht [USING (...)] (SUM|COUNT|COLLECT|DO) expr)
   Returns (values limit-kind var start-expr limit-expr step-expr action body-expr) or NIL."
  (when (and (consp args)
             (or (%feval-loop-kw-p (car args) "FOR") (%feval-loop-kw-p (car args) "AS"))
             (consp (cdr args)))
    (let ((var (cadr args))
          (cur (cddr args)))
      (when (consp cur)
        (cond
          ;; Case 2: FOR/AS pat IN list-expr [BY step-fn] action body
          ((%feval-loop-kw-p (car cur) "IN")
           (when (and (consp (cdr cur)) (not (eq (%feval-loop-pat-p var nil) :invalid)))
             (let ((list-expr (cadr cur))
                   (step-fn nil))
               (setq cur (cddr cur))
               (when (and (consp cur) (%feval-loop-kw-p (car cur) "BY"))
                 (unless (consp (cdr cur)) (return-from %feval-parse-simple-loop nil))
                 (setq step-fn (cadr cur) cur (cddr cur)))
               (multiple-value-bind (action body-expr) (%feval-parse-loop-action cur)
                 (when action
                   (values :in var list-expr nil step-fn action body-expr))))))
          ;; Case 3: FOR/AS var BEING (THE|EACH) (HASH-KEY[S]|HASH-VALUE[S]) (OF|IN) ht [USING ((... v2))] action body
          ((%feval-loop-kw-p (car cur) "BEING")
           (when (and (or (null var) (%feval-plain-var-p var))
                      (consp (cdr cur))
                      (or (%feval-loop-kw-p (cadr cur) "THE") (%feval-loop-kw-p (cadr cur) "EACH"))
                      (consp (cddr cur))
                      (consp (cdddr cur))
                      (or (%feval-loop-kw-p (cadddr cur) "OF") (%feval-loop-kw-p (cadddr cur) "IN"))
                      (consp (cddddr cur)))
             (let* ((what (caddr cur))
                    (kind (cond
                            ((or (%feval-loop-kw-p what "HASH-KEY") (%feval-loop-kw-p what "HASH-KEYS")) :hash-keys)
                            ((or (%feval-loop-kw-p what "HASH-VALUE") (%feval-loop-kw-p what "HASH-VALUES")) :hash-values)
                            (t nil)))
                    (ht-expr (car (cddddr cur)))
                    (other-var nil))
               (when kind
                 (setq cur (cdr (cddddr cur)))
                 (when (and (consp cur) (%feval-loop-kw-p (car cur) "USING"))
                   (unless (and (consp (cdr cur)) (consp (cadr cur)) (null (cdadr cur))
                                (consp (caadr cur)) (consp (cdr (caadr cur))) (null (cddr (caadr cur))))
                     (return-from %feval-parse-simple-loop nil))
                   (let* ((uspec (caadr cur))
                          (ukw (car uspec))
                          (uv (cadr uspec)))
                     (unless (and (if (eq kind :hash-keys)
                                      (or (%feval-loop-kw-p ukw "HASH-VALUE") (%feval-loop-kw-p ukw "HASH-VALUES"))
                                      (or (%feval-loop-kw-p ukw "HASH-KEY") (%feval-loop-kw-p ukw "HASH-KEYS")))
                                  (or (null uv) (and (%feval-plain-var-p uv) (not (eq uv var)))))
                       (return-from %feval-parse-simple-loop nil))
                     (setq other-var uv cur (cddr cur))))
                 (multiple-value-bind (action body-expr) (%feval-parse-loop-action cur)
                   (when action
                     (values kind var ht-expr other-var nil action body-expr)))))))
          ;; Case 1: numeric FOR/AS var [FROM/UPFROM start] (BELOW|TO|UPTO) limit [BY step] action body
          ((%feval-plain-var-p var)
           (let ((start-expr 0)
                 (limit-kind nil)
                 (limit-expr nil)
                 (step-expr 1))
             (when (or (%feval-loop-kw-p (car cur) "FROM")
                       (%feval-loop-kw-p (car cur) "UPFROM"))
               (unless (consp (cdr cur)) (return-from %feval-parse-simple-loop nil))
               (setq start-expr (cadr cur) cur (cddr cur)))
             (unless (and (consp cur) (consp (cdr cur)))
               (return-from %feval-parse-simple-loop nil))
             (cond
               ((%feval-loop-kw-p (car cur) "BELOW")
                (setq limit-kind :below limit-expr (cadr cur) cur (cddr cur)))
               ((or (%feval-loop-kw-p (car cur) "TO") (%feval-loop-kw-p (car cur) "UPTO"))
                (setq limit-kind :to limit-expr (cadr cur) cur (cddr cur)))
               (t (return-from %feval-parse-simple-loop nil)))
             (when (and (consp cur) (%feval-loop-kw-p (car cur) "BY"))
               (unless (consp (cdr cur)) (return-from %feval-parse-simple-loop nil))
               (setq step-expr (cadr cur) cur (cddr cur)))
             (multiple-value-bind (action body-expr) (%feval-parse-loop-action cur)
               (when action
                 (values limit-kind var start-expr limit-expr step-expr action body-expr))))))))))

(defun %feval-rest-of-loop (action body-expr var start below-p limit step acc)
  "A form that runs the iterations from START of a numeric LOOP whose value so far is ACC.
   It steps the existing binding of VAR, which closures may share."
  (let ((k (make-symbol "K")) (a (make-symbol "ACC")) (next (make-symbol "NEXT")) (end (make-symbol "END")))
    `(let ((,a ',acc) (,k ',start))
       (tagbody
          ,next
          (if (,(if below-p '>= '>) ,k ',limit) (go ,end))
          (setq ,var ,k)
          ,(case action
             (:sum `(setq ,a (+ ,a ,body-expr)))
             (:count `(when ,body-expr (setq ,a (+ ,a 1))))
             (:collect `(setq ,a (cons ,body-expr ,a)))
             (otherwise `(progn ,body-expr)))
          (setq ,k (+ ,k ',step))
          (go ,next)
          ,end)
       ,(if (eq action :collect) `(nreverse ,a) a))))

(defun %feval-simple-loop (limit-kind var start-expr limit-expr step-expr action body-expr vars fns blocks tags)
  (declare (optimize (speed 3) (safety 1)))
  (macrolet ((body ()
               '(%feval-hot-step native hot-start body-forms loop-vars fns loop-blocks tags))
             ;; ITER-MAC takes a step, the loop's value, the value accumulated so far, and the
             ;; loop's value if native code ran the remaining iterations and returned RESULT.
             (run-action (iter-mac fixnum-count-p)
               `(case action
                  (:sum
                   (let ((acc 0))
                     (,iter-mac (setq acc (+ acc (body))) acc acc result)))
                  (:count
                   (let ((acc 0))
                     ,@(when fixnum-count-p '((declare (fixnum acc))))
                     (,iter-mac (when (body) (setq acc (+ acc 1))) acc acc result)))
                  (:collect
                   (let* ((head (cons nil nil)) (tail head))
                     (,iter-mac (let ((c (cons (body) nil)))
                                  (rplacd tail c) (setq tail c))
                                (cdr head) nil (progn (rplacd tail result) (cdr head)))))
                  (otherwise
                   (,iter-mac (body) nil nil result)))))
    (let* ((btag (cons nil nil))
           (loop-blocks (cons btag blocks))
           (body-forms (list body-expr))
           (native nil)
           (hot-start *%feval-ticks*))
      (cond
        ((eq limit-kind :in)
         (let* ((lst (%feval start-expr vars fns blocks tags))
                (step-fn (when step-expr (%feval step-expr vars fns blocks tags)))
                (loop-vars vars)
                (pat-cells nil))
           (labels ((build-pat (p)
                      (cond ((null p) nil)
                            ((symbolp p) (let ((c (cons p nil))) (push c loop-vars) c))
                            (t (cons (build-pat (car p)) (build-pat (cdr p))))))
                    (bind-pat (pc v)
                      (cond ((null pc) nil)
                            ((and (car pc) (symbolp (car pc))) (rplacd pc v))
                            (t (bind-pat (car pc) (if (consp v) (car v) nil))
                               (bind-pat (cdr pc) (if (consp v) (cdr v) nil))))))
             (setq pat-cells (build-pat var))
             (catch btag
               (macrolet ((iter (step-body ret-expr &rest native)
                            (declare (ignore native))
                            `(do ((p lst (if step-fn (funcall step-fn p) (cdr p))))
                                 ((atom p) (when p (%type-error p 'list)) ,ret-expr)
                               (bind-pat pat-cells (car p))
                               ,step-body)))
                 (run-action iter t))))))
        ((or (eq limit-kind :hash-keys) (eq limit-kind :hash-values))
         (let* ((ht (%feval start-expr vars fns blocks tags))
                (keys-p (eq limit-kind :hash-keys))
                (loop-vars vars)
                (kcell nil)
                (vcell nil))
           (unless (hash-table-p ht) (%type-error ht 'hash-table))
           (let ((kvar (if keys-p var limit-expr))
                 (vvar (if keys-p limit-expr var)))
             (when kvar (setq kcell (cons kvar nil)) (push kcell loop-vars))
             (when vvar (setq vcell (cons vvar nil)) (push vcell loop-vars)))
           (catch btag
             (macrolet ((iter (step-body ret-expr &rest native)
                          (declare (ignore native))
                          `(progn
                             (maphash (lambda (k v)
                                        (when kcell (rplacd kcell k))
                                        (when vcell (rplacd vcell v))
                                        ,step-body)
                                      ht)
                             ,ret-expr)))
               (run-action iter t)))))
        (t
         (let* ((start (%feval start-expr vars fns blocks tags))
                (limit (%feval limit-expr vars fns blocks tags))
                (step (if (eql step-expr 1) 1 (%feval step-expr vars fns blocks tags)))
                (cell (cons var start))
                (loop-vars (cons cell vars))
                (below-p (eq limit-kind :below)))
           (macrolet ((run-num (j-var lim-var stp-var fixnum-p)
                        `(macrolet ((body () '(%feval body-expr loop-vars fns loop-blocks tags))
                                    (iter (step-body ret-expr acc-expr native-ret-expr)
                                      `(do () ((if below-p (>= ,',j-var ,',lim-var) (> ,',j-var ,',lim-var)) ,ret-expr)
                                         (rplacd cell ,',j-var)
                                         (when (%feval-hot-p hot-start)
                                           (setq hot-start (%feval-restart-tick))
                                           (let ((rest (%feval-compile
                                                        (%feval-rest-of-loop action body-expr var ,',j-var below-p
                                                                             ,',lim-var ,',stp-var ,acc-expr)
                                                        loop-vars fns loop-blocks tags)))
                                             (when rest
                                               (return (let ((result (funcall (the function rest))))
                                                         (declare (ignorable result))
                                                         ,native-ret-expr)))))
                                         ,step-body
                                         (setq ,',j-var (+ ,',j-var ,',stp-var)))))
                           (run-action iter ,fixnum-p))))
             (catch btag
               (if (and (fixnump start) (fixnump limit) (fixnump step) (> (the fixnum step) 0))
                   (let ((j (the fixnum start)) (lim (the fixnum limit)) (stp (the fixnum step)))
                     (declare (fixnum j lim stp))
                     (run-num j lim stp t))
                   (let ((j start))
                     (run-num j limit step nil)))))))))))

(defun %feval-inline-lambda-env (ll fbody call-args vars fns blocks tags)
  "If (lambda ll . fbody) has a plain lambda list matching call-args count,
   evaluate call-args and return (values t fforms new-vars); otherwise (values nil nil nil)."
  (declare (optimize (speed 3) (safety 1)))
  (multiple-value-bind (fforms fsp) (%feval-skip-decls fbody t)
    (multiple-value-bind (plain arity) (%feval-plain-ll-p ll)
      (when (and plain (null fsp))
        (cond
          ((and (= arity 0) (null call-args))
           (return-from %feval-inline-lambda-env (values t fforms vars)))
          ((and (= arity 1) (consp call-args) (null (cdr call-args)))
           (let ((a1 (%feval (car call-args) vars fns blocks tags)))
             (return-from %feval-inline-lambda-env
               (values t fforms (cons (cons (car ll) a1) vars)))))
          ((and (= arity 2) (consp call-args) (consp (cdr call-args)) (null (cddr call-args)))
           (let ((a1 (%feval (car call-args) vars fns blocks tags))
                 (a2 (%feval (cadr call-args) vars fns blocks tags)))
             (return-from %feval-inline-lambda-env
               (values t fforms (cons (cons (cadr ll) a2)
                                      (cons (cons (car ll) a1) vars))))))
          ((and (= arity 3) (consp call-args) (consp (cdr call-args))
                (consp (cddr call-args)) (null (cdddr call-args)))
           (let ((a1 (%feval (car call-args) vars fns blocks tags))
                 (a2 (%feval (cadr call-args) vars fns blocks tags))
                 (a3 (%feval (caddr call-args) vars fns blocks tags)))
             (return-from %feval-inline-lambda-env
               (values t fforms (cons (cons (caddr ll) a3)
                                      (cons (cons (cadr ll) a2)
                                            (cons (cons (car ll) a1) vars)))))))))))
  (values nil nil nil))

(defun %feval (form vars fns blocks tags)
  (declare (optimize (speed 3) (safety 0)))
  (cond
    ((null form) nil)
    ((eq form t) t)
    ((fixnump form) form)
    ((symbolp form)
     (when (keywordp form) (return-from %feval form))
     (let ((cell (and vars (assoc form vars :test #'eq))))
       (if cell
           (let ((val (cdr cell)))
             (cond
               ((eq val *%feval-special-marker*) (symbol-value form))
               ((and (consp val) (eq (car val) *%feval-smac-tag*))
                (%feval (cdr val) vars fns blocks tags))
               (t val)))
           (if (%global-symbol-macros-p)
               (multiple-value-bind (gexp found) (%symbol-macro-expansion form)
                 (if found (%feval gexp vars fns blocks tags) (symbol-value form)))
               (symbol-value form)))))
    ((atom form) form)
    (t
     (macrolet ((ev (x) `(%feval ,x vars fns blocks tags))
                (ev-mexp (f) `(%feval (%feval-macroexpand-1 ,f vars fns blocks tags) vars fns blocks tags))
                (smac-entry-p (v) `(and (consp ,v) (eq (car ,v) *%feval-smac-tag*)))
                (lex-cell (sym)
                  `(let ((c (and vars (assoc ,sym vars :test #'eq))))
                     (and c (not (eq (cdr c) *%feval-special-marker*))
                          (not (smac-entry-p (cdr c))) c)))
                (plain-sym-place-p (sym)
                  `(and (symbolp ,sym) ,sym
                        (let ((c (and vars (assoc ,sym vars :test #'eq))))
                          (if c
                              (not (smac-entry-p (cdr c)))
                              (not (and (%global-symbol-macros-p)
                                        (nth-value 1 (%symbol-macro-expansion ,sym))))))))
                (write-sym-place (sym lcell val)
                  `(if ,lcell
                       (rplacd ,lcell ,val)
                       (progn
                         (when (/= (%fixnum-logand (%sym-flags ,sym) 2) 0)
                           (error 'program-error))
                         (%sym-set-val ,sym ,val))))
                (fast-macro (cond-expr &body body)
                  `(if ,(if (eq cond-expr t)
                            '(eq *macroexpand-hook* #'funcall)
                            `(and (eq *macroexpand-hook* #'funcall) ,cond-expr))
                       (progn ,@body)
                       (ev-mexp form)))
                (bind-1-var-body (var-expr val-expr cbody &optional body-runner)
                  `(multiple-value-bind (cforms decl-sp) (%feval-skip-decls ,cbody)
                     (let ((body-vars vars) (bvar ,var-expr))
                       (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) body-vars))
                       (macrolet ((run-it (env-v)
                                    ,(if body-runner
                                         `(list ',body-runner env-v)
                                         ``(%feval-progn cforms ,env-v fns blocks tags))))
                         (if bvar
                             (let ((bval ,val-expr))
                               (if (or (/= (%fixnum-logand (%sym-flags bvar) 1) 0)
                                       (and decl-sp (member bvar decl-sp :test #'eq)))
                                   (progv (list bvar) (list bval)
                                     (run-it (cons (cons bvar *%feval-special-marker*) body-vars)))
                                   (run-it (cons (cons bvar bval) body-vars))))
                             (run-it body-vars))))))
                (eval-let-parallel (bindings body env-blocks runner)
                  `(multiple-value-bind (forms decl-sp) (%feval-skip-decls ,body)
                     (if (and (null decl-sp)
                              (or (null ,bindings)
                                  (and (consp ,bindings) (null (cdr ,bindings))
                                       (%feval-plain-var-p (let ((b (car ,bindings))) (if (consp b) (car b) b))))))
                         (if (null ,bindings)
                             (,runner forms vars fns ,env-blocks tags)
                             (let* ((b (car ,bindings))
                                    (v (if (consp b) (car b) b))
                                    (val (if (and (consp b) (consp (cdr b)))
                                             (%feval (cadr b) vars fns ,env-blocks tags) nil)))
                               (,runner forms (cons (cons v val) vars) fns ,env-blocks tags)))
                         (let ((new-vars vars) (dyns nil) (evaled nil))
                           (dolist (b ,bindings)
                             (let* ((v (if (consp b) (car b) b))
                                    (val (if (and (consp b) (consp (cdr b)))
                                             (%feval (cadr b) vars fns ,env-blocks tags) nil)))
                               (when (or (not (symbolp v)) (null v) (/= (%fixnum-logand (%sym-flags v) 2) 0))
                                 (error 'program-error))
                               (push (cons v val) evaled)))
                           (dolist (ev-pair (nreverse evaled))
                             (let ((v (car ev-pair)))
                               (if (or (/= (%fixnum-logand (%sym-flags v) 1) 0)
                                       (and decl-sp (member v decl-sp :test #'eq)))
                                   (progn (push ev-pair dyns) (push (cons v *%feval-special-marker*) new-vars))
                                   (push ev-pair new-vars))))
                           (dolist (sp decl-sp)
                             (unless (assoc sp dyns :test #'eq)
                               (push (cons sp *%feval-special-marker*) new-vars)))
                           (if dyns
                               (let ((drev (nreverse dyns)))
                                 (progv (mapcar #'car drev) (mapcar #'cdr drev)
                                   (,runner forms new-vars fns ,env-blocks tags)))
                               (,runner forms new-vars fns ,env-blocks tags))))))
                (eval-let-serial (bindings body env-blocks runner)
                  `(multiple-value-bind (forms decl-sp) (%feval-skip-decls ,body)
                     (labels ((const-init-p (e)
                                (or (null e) (eq e t) (fixnump e) (numberp e) (characterp e)
                                    (stringp e) (keywordp e)
                                    (and (consp e) (eq (car e) 'quote) (consp (cdr e)) (null (cddr e)))))
                              (let*-step (rem cur-vars)
                                (if (null rem)
                                    (progn
                                      (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) cur-vars))
                                      (,runner forms cur-vars fns ,env-blocks tags))
                                    (let* ((b (car rem))
                                           (v (if (consp b) (car b) b))
                                           (val (if (and (consp b) (consp (cdr b)))
                                                    (%feval (cadr b) cur-vars fns ,env-blocks tags)
                                                    nil)))
                                      (when (or (not (symbolp v)) (null v) (/= (%fixnum-logand (%sym-flags v) 2) 0))
                                        (error 'program-error))
                                      (if (or (/= (%fixnum-logand (%sym-flags v) 1) 0)
                                              (and decl-sp (member v decl-sp :test #'eq)))
                                          (let ((psyms (list v)) (pvals (list val))
                                                (nvars (cons (cons v *%feval-special-marker*) cur-vars))
                                                (tail (cdr rem)))
                                            (do () ((not (consp tail)))
                                              (let* ((nb (car tail))
                                                     (nv (if (consp nb) (car nb) nb))
                                                     (has-init (and (consp nb) (consp (cdr nb))))
                                                     (ninit (and has-init (cadr nb))))
                                                (unless (and (symbolp nv) nv
                                                             (= (%fixnum-logand (%sym-flags nv) 2) 0)
                                                             (or (/= (%fixnum-logand (%sym-flags nv) 1) 0)
                                                                 (and decl-sp (member nv decl-sp :test #'eq)))
                                                             (or (not has-init) (const-init-p ninit)))
                                                  (return))
                                                (push nv psyms)
                                                (push (if has-init (if (consp ninit) (cadr ninit) ninit) nil) pvals)
                                                (push (cons nv *%feval-special-marker*) nvars)
                                                (setq tail (cdr tail))))
                                            (if (cdr psyms)
                                                (progv (nreverse psyms) (nreverse pvals) (let*-step tail nvars))
                                                (progv psyms pvals (let*-step tail nvars))))
                                          (let*-step (cdr rem) (cons (cons v val) cur-vars)))))))
                       (let*-step ,bindings vars)))))
       (let ((op (car form))
             (args (cdr form)))
         ;; ((lambda (...) ...) args...)
         (when (consp op)
           (if (eq (car op) 'lambda)
               (multiple-value-bind (ok fforms new-vars)
                   (%feval-inline-lambda-env (cadr op) (cddr op) args vars fns blocks tags)
                 (if ok
                     (return-from %feval (%feval-progn fforms new-vars fns blocks tags))
                     (return-from %feval
                       (%feval-call-global (%interp-make-closure (cadr op) (cddr op) vars fns blocks tags)
                                           args vars fns blocks tags))))
               (error 'simple-program-error :format-control "Invalid function call operator ~S" :format-arguments (list op))))
         ;; Check lexical functions and lexical macros (flet / labels / macrolet) first!
         (when fns
           (let ((lf (assoc op fns :test #'eq)))
             (when lf
               (let ((entry (cdr lf)))
                 (return-from %feval
                   (cond
                     ((and (%otherp-wt entry 8) (eq (%svref entry 0) *%feval-fn-tag*))
                      (%feval-call-fast-fn entry args vars fns blocks tags))
                     ((and (consp entry) (eq (car entry) *%feval-macro-tag*))
                      (ev (funcall (or *macroexpand-hook* #'funcall)
                                   (cdr entry) form (%make-env vars fns blocks tags))))
                     (t (%feval-call-global entry args vars fns blocks tags))))))))
         (case op
           (quote (car args))

           (progn (%feval-progn args vars fns blocks tags))

           (if (if (ev (car args)) (ev (cadr args)) (when (cddr args) (ev (caddr args)))))

           ;; Hot binary operators (direct native inline dispatch!)
           ((+ - * < > <= >= = /= eq eql floor truncate mod rem cons logand logior logxor ash svref aref char schar nth getf)
            (cond
              ((and (consp args) (consp (cdr args)) (null (cddr args)))
               (let ((a (ev (car args))) (b (ev (cadr args))))
                 (case op
                   (+ (+ a b)) (- (- a b)) (* (* a b))
                   (< (< a b)) (> (> a b)) (<= (<= a b)) (>= (>= a b))
                   (= (= a b)) (/= (/= a b)) (eq (eq a b)) (eql (eql a b))
                   (floor (floor a b)) (truncate (truncate a b))
                   (mod (mod a b)) (rem (rem a b)) (cons (cons a b))
                   (logand (logand a b)) (logior (logior a b))
                   (logxor (logxor a b)) (ash (ash a b))
                   (svref (locally (declare (optimize (safety 1))) (svref a b)))
                   (aref (locally (declare (optimize (safety 1))) (aref a b)))
                   (char (locally (declare (optimize (safety 1))) (char a b)))
                   (schar (locally (declare (optimize (safety 1))) (schar a b)))
                   (nth (locally (declare (optimize (safety 1))) (nth a b)))
                   (getf (locally (declare (optimize (safety 1))) (getf a b))))))
              ((and (eq op 'getf) (consp args) (consp (cdr args)) (consp (cddr args)) (null (cdddr args)))
               (let ((a (ev (car args))) (b (ev (cadr args))) (c (ev (caddr args))))
                 (locally (declare (optimize (safety 1))) (getf a b c))))
              ((and (or (eq op '+) (eq op '*))
                    (consp args) (consp (cdr args)) (consp (cddr args)) (null (cdddr args)))
               (let ((a (ev (car args))) (b (ev (cadr args))) (c (ev (caddr args))))
                 (if (eq op '+) (+ (+ a b) c) (* (* a b) c))))
              (t (%feval-call-global (symbol-function op) args vars fns blocks tags))))

           ;; Fast LIST constructor (0..4 args)
           (list
            (cond
              ((null args) nil)
              ((null (cdr args)) (cons (ev (car args)) nil))
              ((null (cddr args)) (let ((a1 (ev (car args))) (a2 (ev (cadr args)))) (cons a1 (cons a2 nil))))
              ((null (cdddr args))
               (let ((a1 (ev (car args))) (a2 (ev (cadr args))) (a3 (ev (caddr args))))
                 (cons a1 (cons a2 (cons a3 nil)))))
              ((null (cddddr args))
               (let ((a1 (ev (car args))) (a2 (ev (cadr args))) (a3 (ev (caddr args))) (a4 (ev (cadddr args))))
                 (cons a1 (cons a2 (cons a3 (cons a4 nil))))))
              (t (%feval-call-global (symbol-function 'list) args vars fns blocks tags))))

           ;; Hot unary operators
           ((1+ 1- not null car cdr evenp oddp zerop plusp minusp abs length)
            (if (and (consp args) (null (cdr args)))
                (let ((a (ev (car args))))
                  (case op
                    (1+ (1+ a)) (1- (1- a)) (not (not a)) (null (null a))
                    (car (if (consp a) (car a) (if (null a) nil (%type-error a 'list))))
                    (cdr (if (consp a) (cdr a) (if (null a) nil (%type-error a 'list))))
                    (evenp (evenp a)) (oddp (oddp a))
                    (zerop (zerop a)) (plusp (plusp a)) (minusp (minusp a))
                    (abs (abs a)) (length (length a))))
                (%feval-call-global (symbol-function op) args vars fns blocks tags)))

           (setq
            (let ((res nil))
              (do ((p args (cddr p))) ((null p) res)
                (when (null (cdr p)) (error 'program-error))
                (let ((sym (car p)) (val-form (cadr p)))
                  (unless (symbolp sym) (error 'program-error))
                  (let ((cell (and vars (assoc sym vars :test #'eq))))
                    (cond
                      ((and cell (smac-entry-p (cdr cell)))
                       (setq res (ev `(setf ,(cddr cell) ,val-form))))
                      ((and cell (not (eq (cdr cell) *%feval-special-marker*)))
                       (let ((val (ev val-form)))
                         (rplacd cell val)
                         (setq res val)))
                      ((and (%global-symbol-macros-p)
                            (nth-value 1 (%symbol-macro-expansion sym)))
                       (setq res (ev `(setf ,(%symbol-macro-expansion sym) ,val-form))))
                      (t
                       (let ((val (ev val-form)))
                         (write-sym-place sym nil val)
                         (setq res val)))))))))

           (let (let ((bindings (car args)) (body (cdr args)))
                  (eval-let-parallel bindings body blocks %feval-progn)))

           (let* (let ((bindings (car args)) (body (cdr args)))
                   (eval-let-serial bindings body blocks %feval-progn)))

           (block
            (let ((tag (cons (car args) nil)))
              (catch tag (%feval-progn (cdr args) vars fns (cons tag blocks) tags))))

           (return-from
            (let ((tag (assoc (car args) blocks :test #'eq)))
              (unless tag (error "RETURN-FROM: unknown block ~S" (car args)))
              (throw tag (if (cdr args) (ev (cadr args)) nil))))

           (tagbody (%feval-tagbody args vars fns blocks tags))

           (go
            (let ((entry (assoc (car args) tags :test #'eql)))
              (unless entry (error "GO: unknown tag ~S" (car args)))
              (throw (cadr entry) (cddr entry))))

           (catch (let ((tag (ev (car args)))) (catch tag (%feval-progn (cdr args) vars fns blocks tags))))

           (throw (let ((tag (ev (car args)))) (throw tag (ev (cadr args)))))

           (unwind-protect (unwind-protect (ev (car args)) (%feval-progn (cdr args) vars fns blocks tags)))

           (values
            (cond
              ((null args) (values))
              ((null (cdr args)) (values (ev (car args))))
              ((null (cddr args)) (let ((a1 (ev (car args))) (a2 (ev (cadr args)))) (values a1 a2)))
              ((null (cdddr args))
               (let ((a1 (ev (car args))) (a2 (ev (cadr args))) (a3 (ev (caddr args)))) (values a1 a2 a3)))
              (t (let ((evs nil)) (dolist (a args) (push (ev a) evs)) (values-list (nreverse evs))))))

           (multiple-value-prog1
            (multiple-value-prog1 (ev (car args)) (%feval-progn (cdr args) vars fns blocks tags)))

           (multiple-value-call
            (let ((fn (ev (car args))) (all-vals nil))
              (dolist (f (cdr args)) (setq all-vals (nconc all-vals (multiple-value-list (ev f)))))
              (apply fn all-vals)))

           (flet
            (let ((defs (car args)) (new-fns fns))
              (multiple-value-bind (forms decl-sp) (%feval-skip-decls (cdr args))
                (let ((body-vars vars))
                  (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) body-vars))
                  (dolist (d defs)
                    (push (cons (car d) (%feval-make-fn (car d) (cadr d) (cddr d) vars fns blocks tags t))
                          new-fns))
                  (%feval-progn forms body-vars new-fns blocks tags)))))

           (labels
            (let ((defs (car args)) (new-fns fns) (cells nil))
              (multiple-value-bind (forms decl-sp) (%feval-skip-decls (cdr args))
                (let ((body-vars vars))
                  (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) body-vars))
                  (dolist (d defs)
                    (let ((cell (cons (car d) nil)))
                      (push cell cells)
                      (push cell new-fns)))
                  (do ((ds defs (cdr ds)) (cs (nreverse cells) (cdr cs))) ((null ds))
                    (let ((d (car ds)))
                      (rplacd (car cs) (%feval-make-fn (car d) (cadr d) (cddr d) vars new-fns blocks tags t))))
                  (%feval-progn forms body-vars new-fns blocks tags)))))

           (macrolet
            (let ((new-fns fns))
              (dolist (d (car args))
                (push (cons (car d) (cons *%feval-macro-tag*
                                          (%interp-make-macro-expander (car d) (cadr d) (cddr d) vars fns blocks tags)))
                      new-fns))
              (multiple-value-bind (forms decl-sp) (%feval-skip-decls (cdr args))
                (let ((body-vars vars))
                  (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) body-vars))
                  (%feval-progn forms body-vars new-fns blocks tags)))))

           (symbol-macrolet
            (let ((new-vars vars))
              (dolist (d (car args))
                (push (cons (car d) (cons *%feval-smac-tag* (cadr d))) new-vars))
              (multiple-value-bind (forms decl-sp) (%feval-skip-decls (cdr args))
                (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) new-vars))
                (%feval-progn forms new-vars fns blocks tags))))

           (funcall
            (let ((fn-form (car args)))
              (when (and (consp fn-form)
                         (or (and (eq (car fn-form) 'lambda) (eq *macroexpand-hook* #'funcall))
                             (and (eq (car fn-form) 'function) (consp (cdr fn-form)) (null (cddr fn-form))
                                  (consp (cadr fn-form)) (eq (caadr fn-form) 'lambda))))
                (let ((lform (if (eq (car fn-form) 'lambda) fn-form (cadr fn-form))))
                  (multiple-value-bind (ok fforms new-vars)
                      (%feval-inline-lambda-env (cadr lform) (cddr lform) (cdr args) vars fns blocks tags)
                    (when ok (return-from %feval (%feval-progn fforms new-vars fns blocks tags))))))
              (%feval-call-global (symbol-function 'funcall) args vars fns blocks tags)))

           (lambda
            (fast-macro t
              (if (and (null vars) (null fns) (null blocks) (null tags) *jit-compile-hook*)
                  (funcall *jit-compile-hook* nil form)
                  (%feval-materialize-fn (%feval-make-fn nil (car args) (cdr args) vars fns blocks tags nil)))))

           (function
            (let ((fn-spec (car args)))
              (if (and (consp fn-spec) (eq (car fn-spec) 'lambda))
                  (if (and (null vars) (null fns) (null blocks) (null tags) *jit-compile-hook*)
                      (funcall *jit-compile-hook* nil fn-spec)
                      (%feval-materialize-fn (%feval-make-fn nil (cadr fn-spec) (cddr fn-spec) vars fns blocks tags nil)))
                  (let ((lf (and fns (assoc fn-spec fns :test #'equal))))
                    (if (and lf (not (and (consp (cdr lf)) (eq (cadr lf) *%feval-macro-tag*))))
                        (%feval-materialize-fn (cdr lf))
                        (fdefinition fn-spec))))))

           (loop
            (if (eq *macroexpand-hook* #'funcall)
                (multiple-value-bind (limit-kind var start-expr limit-expr step-expr action body-expr)
                    (%feval-parse-simple-loop args)
                  (if limit-kind
                      (%feval-simple-loop limit-kind var start-expr limit-expr step-expr action body-expr
                                          vars fns blocks tags)
                      (ev-mexp form)))
                (ev-mexp form)))

           (the (ev (cadr args)))

           (locally
            (multiple-value-bind (forms decl-sp) (%feval-skip-decls args)
              (if decl-sp
                  (let ((new-vars vars))
                    (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) new-vars))
                    (%feval-progn forms new-vars fns blocks tags))
                  (%feval-progn forms vars fns blocks tags))))

           (progv (progv (ev (car args)) (ev (cadr args)) (%feval-progn (cddr args) vars fns blocks tags)))

           (eval-when
            (when (or (member :execute (car args)) (member 'eval (car args)))
              (%feval-progn (cdr args) vars fns blocks tags)))

           (load-time-value (%feval (car args) nil nil (and blocks *%interp-closure-blocks*) nil))

           ;; Cold-bootstrap top-level forms (before install-jit-hooks installs their macros)
           ((declaim in-package defvar defparameter defconstant defun defmacro)
            (if *jit-eval-hook*
                (ev-mexp form)
                (case op
                  (declaim
                   (dolist (spec args nil)
                     (when (and (consp spec) (eq (car spec) 'special))
                       (dolist (s (cdr spec)) (%interp-mark-special s)))))
                  (in-package
                   (let ((pkg (find-package (car args))))
                     (unless pkg (error "IN-PACKAGE: package ~S not found" (car args)))
                     (setq *package* pkg)))
                  (defvar
                   (let ((sym (car args)))
                     (%interp-mark-special sym)
                     (when (and (cdr args) (%unboundp (%sym-val sym)))
                       (%sym-set-val sym (ev (cadr args))))
                     sym))
                  ((defparameter defconstant)
                   (let ((sym (car args)))
                     (%interp-mark-special sym)
                     (%sym-set-val sym (ev (cadr args)))
                     sym))
                  (defun
                   (let* ((fname (car args)) (ll (cadr args)) (body (cddr args))
                          (fn (if *jit-compile-hook*
                                  (funcall *jit-compile-hook* fname `(lambda ,ll ,@body))
                                  (%interp-make-closure ll body vars fns blocks tags fname))))
                     (if (and (consp fname) (eq (car fname) 'setf))
                         (%sym-set-setf-fn (cadr fname) fn)
                         (%sym-set-fn fname fn))
                     fname))
                  (defmacro
                   (let ((mname (car args)))
                     (%install-macro mname (%interp-make-macro-expander mname (cadr args) (cddr args) vars fns blocks tags))
                     mname)))))

           ;; Standard CL macros fast-pathed when *macroexpand-hook* is #'funcall
           (when (fast-macro (consp args)
                   (when (ev (car args)) (%feval-progn (cdr args) vars fns blocks tags))))

           (unless (fast-macro (consp args)
                     (unless (ev (car args)) (%feval-progn (cdr args) vars fns blocks tags))))

           (and (fast-macro t
                  (if (null args) t
                      (do ((p args (cdr p))) ((null (cdr p)) (ev (car p)))
                        (unless (ev (car p)) (return nil))))))

           (or (fast-macro t
                 (if (null args) nil
                     (do ((p args (cdr p))) ((null (cdr p)) (ev (car p)))
                       (let ((v (ev (car p)))) (when v (return v)))))))

           (cond (fast-macro (do ((p args (cdr p))) ((null p) t)
                               (unless (and (consp p) (consp (car p))) (return nil)))
                   (do ((p args (cdr p))) ((null p) nil)
                     (let* ((clause (car p)) (test (car clause)) (body (cdr clause)))
                       (cond
                         ((eq test t) (return (if body (%feval-progn body vars fns blocks tags) t)))
                         ((null body) (let ((v (ev test))) (when v (return v))))
                         ((ev test) (return (%feval-progn body vars fns blocks tags))))))))

           (case (fast-macro (and (consp args)
                                  (do ((p (cdr args) (cdr p))) ((null p) t)
                                    (unless (and (consp p) (consp (car p))
                                                 (or (null (cdr p))
                                                     (not (or (eq (caar p) t) (eq (caar p) 'otherwise)))))
                                      (return nil))))
                   (let ((key (ev (car args))))
                     (do ((p (cdr args) (cdr p))) ((null p) nil)
                       (let* ((clause (car p)) (keys (car clause)) (body (cdr clause)))
                         (when (cond ((or (eq keys t) (eq keys 'otherwise)) t)
                                     ((null keys) nil)
                                     ((consp keys) (member key keys :test #'eql))
                                     (t (eql key keys)))
                           (return (%feval-progn body vars fns blocks tags))))))))

           ((typecase etypecase)
            (fast-macro (consp args)
              (let ((val (ev (car args))))
                (do ((p (cdr args) (cdr p)))
                    ((null p)
                     (when (eq op 'etypecase)
                       (%type-error val (cons 'or (mapcar #'car (cdr args))))))
                  (let* ((clause (car p)) (tspec (car clause)) (body (cdr clause)))
                    (when (case tspec
                            ((t) t)
                            (fixnum (%fixnump val)) (cons (consp val)) (string (stringp val))
                            (symbol (symbolp val)) (null (null val)) (list (listp val))
                            (integer (integerp val)) (character (characterp val))
                            (number (numberp val)) (float (floatp val))
                            (double-float (double-float-p val)) (single-float (single-float-p val))
                            (vector (vectorp val)) (simple-vector (simple-vector-p val))
                            (array (arrayp val)) (function (functionp val)) (hash-table (hash-table-p val))
                            (otherwise (if (and (eq op 'typecase) (eq tspec 'otherwise) (null (cdr p)))
                                           t (typep val tspec))))
                      (return (%feval-progn body vars fns blocks tags))))))))

           (setf
            (if (eq *macroexpand-hook* #'funcall)
                (let ((res nil))
                  (do ((p args (cddr p))) ((null p) res)
                    (when (null (cdr p)) (return-from %feval (ev-mexp form)))
                    (let ((place (car p)) (val-form (cadr p)))
                      (macrolet ((fallback () `(setq res (ev-mexp (list 'setf place val-form))))
                                 (setf-1 (setter &optional check)
                                   `(if (and (consp pargs) (null (cdr pargs)))
                                        (let ((a (ev (car pargs))) (val (ev val-form)))
                                          ,@(when check (list check))
                                          (setq res (locally (declare (optimize (safety 1))) (setf (,setter a) val))))
                                        (fallback)))
                                 (setf-2 (setter)
                                   `(if (and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                        (let ((a (ev (car pargs))) (b (ev (cadr pargs))) (val (ev val-form)))
                                          (setq res (locally (declare (optimize (safety 1))) (setf (,setter a b) val))))
                                        (fallback)))
                                 (setf-2or3 (setter)
                                   `(cond
                                      ((and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                       (let ((a (ev (car pargs))) (b (ev (cadr pargs))) (val (ev val-form)))
                                         (setq res (locally (declare (optimize (safety 1))) (setf (,setter a b) val)))))
                                      ((and (consp pargs) (consp (cdr pargs)) (consp (cddr pargs)) (null (cdddr pargs)))
                                       (let ((a (ev (car pargs))) (b (ev (cadr pargs))))
                                         (ev (caddr pargs))
                                         (let ((val (ev val-form)))
                                           (setq res (locally (declare (optimize (safety 1))) (setf (,setter a b) val))))))
                                      (t (fallback)))))
                        (cond
                          ((symbolp place)
                           (let ((cell (and vars (assoc place vars :test #'eq))))
                             (cond
                               ((and cell (smac-entry-p (cdr cell)))
                                (setq res (ev `(setf ,(cddr cell) ,val-form))))
                               ((and cell (not (eq (cdr cell) *%feval-special-marker*)))
                                (let ((val (ev val-form))) (rplacd cell val) (setq res val)))
                               ((and (%global-symbol-macros-p) (nth-value 1 (%symbol-macro-expansion place)))
                                (fallback))
                               (t (let ((val (ev val-form))) (write-sym-place place nil val) (setq res val))))))
                          ((and (consp place) (symbolp (car place))
                                (not (and fns (or (assoc (car place) fns :test #'eq)
                                                  (assoc (list 'setf (car place)) fns :test #'equal)))))
                           (let ((pop (car place)) (pargs (cdr place)))
                             (case pop
                               (svref (setf-2 svref))
                               (aref
                                (cond
                                  ((and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                   (let ((a (ev (car pargs))) (i (ev (cadr pargs))) (val (ev val-form)))
                                     (setq res (locally (declare (optimize (safety 1))) (setf (aref a i) val)))))
                                  ((and (consp pargs) (consp (cdr pargs)) (consp (cddr pargs)) (null (cdddr pargs)))
                                   (let ((a (ev (car pargs))) (i (ev (cadr pargs))) (j (ev (caddr pargs))) (val (ev val-form)))
                                     (setq res (locally (declare (optimize (safety 1))) (setf (aref a i j) val)))))
                                  (t (fallback))))
                               ((car first) (setf-1 car (unless (consp a) (%type-error a 'cons))))
                               ((cdr rest) (setf-1 cdr (unless (consp a) (%type-error a 'cons))))
                               ((cadr second)
                                (setf-1 cadr (unless (and (consp a) (consp (cdr a)))
                                               (%type-error (if (consp a) (cdr a) a) 'cons))))
                               ((caddr third) (setf-1 third))
                               ((cadddr fourth) (setf-1 fourth))
                               (fifth (setf-1 fifth))
                               (sixth (setf-1 sixth))
                               (seventh (setf-1 seventh))
                               (eighth (setf-1 eighth))
                               (ninth (setf-1 ninth))
                               (tenth (setf-1 tenth))
                               (caar (setf-1 caar))
                               (cdar (setf-1 cdar))
                               (cddr (setf-1 cddr))
                               (fill-pointer (setf-1 fill-pointer))
                               (symbol-value (setf-1 symbol-value))
                               (slot-value (setf-2 slot-value))
                               (char (setf-2 char))
                               (schar (setf-2 schar))
                               (bit (setf-2 bit))
                               (sbit (setf-2 sbit))
                               (elt (setf-2 elt))
                               (nth (setf-2 nth))
                               (get (setf-2or3 get))
                               (values
                                (if (do ((vp pargs (cdr vp))) ((atom vp) (null vp))
                                      (unless (plain-sym-place-p (car vp)) (return nil)))
                                    (macrolet ((setf-vals (n)
                                                 (let ((ss (loop for i below n collect (gensym "S")))
                                                       (vs (loop for i below n collect (gensym "V"))))
                                                   `(let ,(loop for i below n for s in ss collect `(,s (nth ,i pargs)))
                                                      (multiple-value-bind ,vs (ev val-form)
                                                        ,@(loop for s in ss for v in vs collect `(write-sym-place ,s (lex-cell ,s) ,v))
                                                        (if (null (cddr p)) (return-from %feval (values ,@vs)) (setq res ,(car vs))))))))
                                      (cond
                                        ((null pargs)
                                         (ev val-form)
                                         (if (null (cddr p)) (return-from %feval (values)) (setq res nil)))
                                        ((null (cdr pargs)) (setf-vals 1))
                                        ((null (cddr pargs)) (setf-vals 2))
                                        ((null (cdddr pargs)) (setf-vals 3))
                                        (t
                                         (let ((vals (multiple-value-list (ev val-form))) (out nil))
                                           (dolist (s pargs)
                                             (let ((v (if vals (pop vals) nil)))
                                               (write-sym-place s (lex-cell s) v)
                                               (push v out)))
                                           (let ((assigned (nreverse out)))
                                             (if (null (cddr p))
                                                 (return-from %feval (values-list assigned))
                                                 (setq res (car assigned))))))))
                                    (fallback)))
                               (gethash (setf-2or3 gethash))
                               (getf
                                (if (and (consp pargs) (consp (cdr pargs))
                                         (or (null (cddr pargs)) (and (consp (cddr pargs)) (null (cdddr pargs))))
                                         (plain-sym-place-p (car pargs)))
                                    (let* ((psym (car pargs))
                                           (l (lex-cell psym))
                                           (ind (ev (cadr pargs))))
                                      (when (cddr pargs) (ev (caddr pargs)))
                                      (let ((val (ev val-form))
                                            (plist (if l (cdr l) (symbol-value psym))))
                                        (when (and (null l) (/= (%fixnum-logand (%sym-flags psym) 2) 0))
                                          (error 'program-error))
                                        (let ((found nil))
                                          (do ((cur plist (cddr cur))) ((null cur))
                                            (unless (and (consp cur) (consp (cdr cur)))
                                              (error 'type-error :datum plist :expected-type 'list))
                                            (when (eq (car cur) ind)
                                              (rplaca (cdr cur) val)
                                              (setq found t)
                                              (return)))
                                          (unless found
                                            (let ((new-plist (cons ind (cons val plist))))
                                              (if l (rplacd l new-plist) (%sym-set-val psym new-plist)))))
                                        (setq res val)))
                                    (fallback)))
                               (otherwise (fallback)))))
                          (t (fallback)))))))
                (ev-mexp form)))

           ((incf decf)
            (fast-macro (and (consp args) (plain-sym-place-p (car args))
                             (or (null (cdr args)) (and (consp (cdr args)) (null (cddr args)))))
              (let* ((sym (car args))
                     (l (lex-cell sym))
                     (delta (if (cdr args) (ev (cadr args)) 1))
                     (cur (if l (cdr l) (symbol-value sym)))
                     (nv (if (eq op 'incf) (+ cur delta) (- cur delta))))
                (write-sym-place sym l nv)
                nv)))

           ((rotatef shiftf)
            (let ((is-rot (eq op 'rotatef)))
              (fast-macro (and (or is-rot (and (consp args) (consp (cdr args))))
                               (do ((p args (cdr p))) ((if is-rot (null p) (null (cdr p))) t)
                                 (unless (and (consp p) (plain-sym-place-p (car p))) (return nil))))
                (cond
                  ((null args) nil)
                  ((and is-rot (null (cdr args)))
                   (let* ((s1 (car args)) (l1 (lex-cell s1)))
                     (unless l1
                       (symbol-value s1)
                       (when (/= (%fixnum-logand (%sym-flags s1) 2) 0) (error 'program-error)))
                     nil))
                  (t
                   (let ((cells nil) (vals nil) (last-val nil))
                     (do ((p args (cdr p)))
                         ((if is-rot (null p) (null (cdr p)))
                          (unless is-rot (setq last-val (ev (car p)))))
                       (let* ((s (car p)) (l (lex-cell s)))
                         (push (cons s l) cells)
                         (push (if l (cdr l) (symbol-value s)) vals)))
                     (setq cells (nreverse cells) vals (nreverse vals))
                     (let ((first-val (car vals)) (vp (cdr vals)))
                       (dolist (entry cells (if is-rot nil first-val))
                         (write-sym-place (car entry) (cdr entry)
                                          (if vp (prog1 (car vp) (setq vp (cdr vp)))
                                              (if is-rot first-val last-val)))))))))))

           ((psetq psetf)
            (fast-macro (do ((p args (cddr p))) ((null p) t)
                          (unless (and (consp p) (consp (cdr p)) (plain-sym-place-p (car p))) (return nil)))
              (let ((pairs nil))
                (do ((p args (cddr p))) ((null p)) (push (cons (car p) (ev (cadr p))) pairs))
                (dolist (pair (nreverse pairs) nil)
                  (write-sym-place (car pair) (lex-cell (car pair)) (cdr pair))))))

           (ignore-errors
            (fast-macro t
              (handler-case (%feval-progn args vars fns blocks tags)
                (error (c) (values nil c)))))

           (handler-bind
            (fast-macro (and (consp args) (listp (car args))
                             (do ((bs (car args) (cdr bs))) ((null bs) t)
                               (unless (and (consp bs) (consp (car bs)) (consp (cdar bs)) (null (cddar bs)))
                                 (return nil))))
              (let ((bindings (car args)) (body (cdr args)))
                (if (null bindings)
                    (%feval-progn body vars fns blocks tags)
                    (let ((entries nil))
                      (dolist (b bindings)
                        (let* ((tspec (car b))
                               (hform (cadr b))
                               (hfn (cond
                                      ((and (consp hform) (eq (car hform) 'lambda))
                                       (%feval-materialize-fn
                                        (%feval-make-fn nil (cadr hform) (cddr hform) vars fns blocks tags nil)))
                                      ((and (consp hform) (eq (car hform) 'function)
                                            (consp (cdr hform)) (null (cddr hform))
                                            (consp (cadr hform)) (eq (caadr hform) 'lambda))
                                       (%feval-materialize-fn
                                        (%feval-make-fn nil (cadadr hform) (cddadr hform) vars fns blocks tags nil)))
                                      (t (ev hform)))))
                          (push (cons tspec hfn) entries)))
                      (let ((*%handler-clusters* (cons (nreverse entries) *%handler-clusters*)))
                        (%feval-progn body vars fns blocks tags)))))))

           (handler-case
            (fast-macro (and (consp args)
                             (let ((seen-ne nil))
                               (do ((cs (cdr args) (cdr cs))) ((null cs) t)
                                 (unless (consp cs) (return nil))
                                 (let ((c (car cs)))
                                   (unless
                                       (and (consp c) (consp (cdr c)) (listp (cadr c))
                                            (if (eq (car c) :no-error)
                                                (and (not seen-ne) (progn (setq seen-ne t) t))
                                                (or (null (cadr c))
                                                    (and (null (cddr (cadr c)))
                                                         (symbolp (caadr c)) (caadr c)
                                                         (= (%fixnum-logand (%sym-flags (caadr c)) 2) 0)))))
                                     (return nil))))))
              (let ((expr (car args))
                    (clauses nil)
                    (no-err nil))
                (dolist (c (cdr args))
                  (if (eq (car c) :no-error)
                      (setq no-err c)
                      (push c clauses)))
                (setq clauses (nreverse clauses))
                (macrolet ((run-normal (protected-expr)
                             `(if (null no-err)
                                  ,protected-expr
                                  (let ((ne-ll (cadr no-err)) (ne-body (cddr no-err)))
                                    (multiple-value-bind (ne-forms ne-sp) (%feval-skip-decls ne-body)
                                      (multiple-value-bind (plain arity) (%feval-plain-ll-p ne-ll)
                                        (macrolet ((ne-mvc (n)
                                                     (let* ((vs (loop for i below n collect (gensym "V")))
                                                            (env 'vars))
                                                       (loop for i below n for v in vs do
                                                         (setq env `(cons (cons (nth ,i ne-ll) ,v) ,env)))
                                                       `(multiple-value-call
                                                            (lambda ,vs
                                                              (declare (optimize (safety 1)))
                                                              (%feval-progn ne-forms ,env fns blocks tags))
                                                          ,',protected-expr))))
                                          (cond
                                            ((and plain (null ne-sp) (= arity 0)) (ne-mvc 0))
                                            ((and plain (null ne-sp) (= arity 1)) (ne-mvc 1))
                                            ((and plain (null ne-sp) (= arity 2)) (ne-mvc 2))
                                            (t
                                             (let ((vals (multiple-value-list ,protected-expr)))
                                               (%feval-apply-fast-fn-list
                                                (%feval-make-fn nil ne-ll ne-body vars fns blocks tags nil) vals)))))))))))
                  (cond
                    ((null clauses) (run-normal (ev expr)))
                    ((null (cdr clauses))
                     (let* ((cl (car clauses))
                            (tspec (car cl))
                            (cvars (cadr cl))
                            (cbody (cddr cl)))
                       (block hc-done
                         (let* ((cluster (cons (list (cons tspec nil)) *%handler-clusters*))
                                (cond-obj (catch cluster
                                            (return-from hc-done
                                              (run-normal (let ((*%handler-clusters* cluster)) (ev expr)))))))
                           (bind-1-var-body (car cvars) cond-obj cbody)))))
                    (t
                     (let ((entries nil) (idx 0))
                       (declare (fixnum idx))
                       (dolist (cl clauses)
                         (push (cons (car cl) idx) entries)
                         (incf idx))
                       (block hc-done
                         (let* ((cluster (cons (nreverse entries) *%handler-clusters*))
                                (caught (catch cluster
                                          (return-from hc-done
                                            (run-normal (let ((*%handler-clusters* cluster)) (ev expr))))))
                                (cl (nth (car caught) clauses)))
                           (bind-1-var-body (car (cadr cl)) (cdr caught) (cddr cl)))))))))))

           (restart-case
            (fast-macro (and (consp args)
                             (not (and (consp (car args))
                                       (member (caar args) '(error signal warn cerror) :test #'eq)))
                             (do ((cs (cdr args) (cdr cs))) ((null cs) t)
                               (unless (and (consp cs) (consp (car cs)) (symbolp (caar cs))
                                            (consp (cdar cs)) (listp (cadar cs)))
                                 (return nil))))
              (let ((expr (car args)) (clauses (cdr args)))
                (if (null clauses)
                    (ev expr)
                    (labels ((opt-fn (v allow-str)
                               (cond
                                 ((and allow-str (stringp v))
                                  (let ((s v)) (lambda (st) (write-string s st))))
                                 ((symbolp v)
                                  (let ((lf (and fns (assoc v fns :test #'eq))))
                                    (if (and lf (not (and (consp (cdr lf)) (eq (cadr lf) *%feval-macro-tag*))))
                                        (%feval-materialize-fn (cdr lf))
                                        (fdefinition v))))
                                 ((and (consp v) (eq (car v) 'lambda))
                                  (%feval-materialize-fn (%feval-make-fn nil (cadr v) (cddr v) vars fns blocks tags nil)))
                                 (t (error 'program-error))))
                             (parse-clause (c)
                               (let ((rname (car c)) (ll (cadr c)) (rest (cddr c))
                                     (rep nil) (inter nil) (test nil))
                                 (do () ((not (and (consp rest)
                                                   (member (car rest) '(:report :interactive :test) :test #'eq))))
                                   (unless (consp (cdr rest)) (error 'program-error))
                                   (let ((k (car rest)) (v (cadr rest)))
                                     (case k
                                       (:report (setq rep (opt-fn v t)))
                                       (:interactive (setq inter (opt-fn v nil)))
                                       (:test (setq test (opt-fn v nil)))))
                                   (setq rest (cddr rest)))
                                 (values rname ll rest rep inter test))))
                      (let ((ctag (cons nil nil)))
                        (if (null (cdr clauses))
                            (multiple-value-bind (rname ll cbody rep inter test) (parse-clause (car clauses))
                              (multiple-value-bind (plain arity) (%feval-plain-ll-p ll)
                                (if (and plain (<= arity 1))
                                    (let* ((rfn (if (= arity 1)
                                                    (lambda (v) (throw ctag v))
                                                    (lambda () (throw ctag nil))))
                                           (robj (%allocate-restart rname rfn rep inter test)))
                                      (block rc-done
                                        (let ((res (catch ctag
                                                     (return-from rc-done
                                                       (let ((*%restart-clusters* (cons (list robj) *%restart-clusters*)))
                                                         (ev expr))))))
                                          (bind-1-var-body (when (= arity 1) (car ll)) res cbody))))
                                    (let ((robj (%allocate-restart rname (lambda (&rest ra) (throw ctag ra)) rep inter test)))
                                      (block rc-done
                                        (let ((ra (catch ctag
                                                    (return-from rc-done
                                                      (let ((*%restart-clusters* (cons (list robj) *%restart-clusters*)))
                                                        (ev expr))))))
                                          (%feval-apply-fast-fn-list
                                           (%feval-make-fn nil ll cbody vars fns blocks tags nil) ra)))))))
                            (let ((robjs nil) (parsed nil) (idx 0))
                              (declare (fixnum idx))
                              (dolist (c clauses)
                                (multiple-value-bind (rname ll cbody rep inter test) (parse-clause c)
                                  (let ((my-idx idx))
                                    (push (%allocate-restart rname (lambda (&rest ra) (throw ctag (cons my-idx ra)))
                                                             rep inter test)
                                          robjs)
                                    (push (cons ll cbody) parsed)
                                    (incf idx))))
                              (setq robjs (nreverse robjs) parsed (nreverse parsed))
                              (block rc-done
                                (let* ((caught (catch ctag
                                                 (return-from rc-done
                                                   (let ((*%restart-clusters* (cons robjs *%restart-clusters*)))
                                                     (ev expr)))))
                                       (entry (nth (car caught) parsed)))
                                  (%feval-apply-fast-fn-list
                                   (%feval-make-fn nil (car entry) (cdr entry) vars fns blocks tags nil)
                                   (cdr caught))))))))))))

           (with-input-from-string
            (fast-macro (and (consp args) (consp (car args))
                             (let ((spec (car args)))
                               (and (symbolp (car spec)) (car spec)
                                    (= (%fixnum-logand (%sym-flags (car spec)) 2) 0)
                                    (consp (cdr spec))
                                    (do ((p (cddr spec) (cddr p))) ((null p) t)
                                      (unless (and (consp p) (consp (cdr p))
                                                   (case (car p)
                                                     (:index (plain-sym-place-p (cadr p)))
                                                     ((:start :end) t)
                                                     (otherwise nil)))
                                        (return nil))))))
              (let* ((spec (car args))
                     (var (car spec))
                     (str-form (cadr spec))
                     (start-form 0) (has-start nil)
                     (end-form nil) (has-end nil)
                     (idx-place nil))
                (do ((p (cddr spec) (cddr p))) ((null p))
                  (case (car p)
                    (:start (unless has-start (setq start-form (cadr p) has-start t)))
                    (:end (unless has-end (setq end-form (cadr p) has-end t)))
                    (:index (unless idx-place (setq idx-place (cadr p))))))
                (let* ((str-val (ev str-form))
                       (start-val (if has-start (ev start-form) 0))
                       (end-val (if has-end (ev end-form) nil))
                       (stream (make-string-input-stream str-val start-val end-val)))
                  (macrolet ((run-wifs (env-vars)
                               `(unwind-protect
                                     (if idx-place
                                         (multiple-value-prog1 (%feval-progn cforms ,env-vars fns blocks tags)
                                           (write-sym-place idx-place (lex-cell idx-place) (file-position stream)))
                                         (%feval-progn cforms ,env-vars fns blocks tags))
                                  (%set-stream-open-p stream nil))))
                    (bind-1-var-body var stream (cdr args) run-wifs))))))

           (with-output-to-string
            (fast-macro (and (consp args) (consp (car args))
                             (let ((spec (car args)))
                               (and (symbolp (car spec)) (car spec)
                                    (= (%fixnum-logand (%sym-flags (car spec)) 2) 0)
                                    (or (null (cdr spec))
                                        (and (consp (cdr spec))
                                             (or (null (cddr spec))
                                                 (and (consp (cddr spec))
                                                      (eq (caddr spec) :element-type)
                                                      (consp (cdddr spec))
                                                      (null (cddddr spec)))))))))
              (let* ((spec (car args))
                     (var (car spec))
                     (has-str (consp (cdr spec)))
                     (str-form (and has-str (cadr spec)))
                     (kw-tail (and has-str (cddr spec)))
                     (et-form (and kw-tail (cadr kw-tail)))
                     (str-val (when str-form (ev str-form)))
                     (et-val (when (and et-form (not (and (null str-val) (equal et-form ''character))))
                               (ev et-form)))
                     (stream (cond
                               (str-val
                                (%alloc-stream :string-out :output (array-element-type str-val)
                                               nil str-val 0 0 nil :target-output))
                               ((or (null et-form) (equal et-form ''character))
                                (%alloc-stream :string-out :output 'character nil
                                               (%alloc-base-string-for-overwrite 32) 0 32 nil :narrow-output))
                               (t (make-string-output-stream :element-type et-val)))))
                (macrolet ((run-wots (env-vars)
                             `(unwind-protect
                                   (if str-val
                                       (%feval-progn cforms ,env-vars fns blocks tags)
                                       (progn (%feval-progn cforms ,env-vars fns blocks tags)
                                              (get-output-stream-string stream)))
                                (%set-stream-open-p stream nil))))
                  (bind-1-var-body var stream (cdr args) run-wots)))))

           (pushnew
            (fast-macro (and (consp args) (consp (cdr args)) (plain-sym-place-p (cadr args)))
              (let* ((psym (cadr args)) (l (lex-cell psym))
                     (item (ev (car args))) (rest-kw (cddr args)) (ev-kw nil))
                (dolist (k rest-kw) (push (ev k) ev-kw))
                (let ((lst (if l (cdr l) (symbol-value psym))))
                  (when (and (null l) (/= (%fixnum-logand (%sym-flags psym) 2) 0)) (error 'program-error))
                  (let ((nlst (if (null rest-kw)
                                  (if (locally (declare (optimize (safety 1))) (member item lst))
                                      lst (cons item lst))
                                  (locally (declare (optimize (safety 1)))
                                    (apply #'adjoin item lst (nreverse ev-kw))))))
                    (unless (eq nlst lst) (if l (rplacd l nlst) (%sym-set-val psym nlst)))
                    nlst)))))

           (remf
            (fast-macro (and (consp args) (consp (cdr args)) (null (cddr args)) (plain-sym-place-p (car args)))
              (let* ((psym (car args)) (l (lex-cell psym)) (ind (ev (cadr args)))
                     (plist (if l (cdr l) (symbol-value psym))))
                (when (and (null l) (/= (%fixnum-logand (%sym-flags psym) 2) 0)) (error 'program-error))
                (cond
                  ((null plist) nil)
                  ((not (and (consp plist) (consp (cdr plist))))
                   (error 'type-error :datum plist :expected-type 'list))
                  ((eq (car plist) ind)
                   (let ((tail (cddr plist))) (if l (rplacd l tail) (%sym-set-val psym tail)))
                   t)
                  (t
                   (do ((prev (cdr plist) (cdr cur)) (cur (cddr plist) (cddr cur))) ((null cur) nil)
                     (unless (and (consp cur) (consp (cdr cur)))
                       (error 'type-error :datum plist :expected-type 'list))
                     (when (eq (car cur) ind) (rplacd prev (cddr cur)) (return t))))))))

           (destructuring-bind
            (fast-macro (and (consp args) (consp (cdr args)))
              (let ((ll (car args)) (expr (cadr args)) (body (cddr args)))
                (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
                  (if (and (null decl-sp)
                           (labels ((simple-pat-p (pat)
                                      (cond ((null pat) t)
                                            ((symbolp pat) (%feval-plain-var-p pat))
                                            ((consp pat) (and (simple-pat-p (car pat)) (simple-pat-p (cdr pat)))))))
                             (simple-pat-p ll)))
                      (let ((val (ev expr)) (new-vars vars))
                        (labels ((bind-pat (pat v)
                                   (cond ((null pat) (unless (null v) (error 'program-error)))
                                         ((symbolp pat) (push (cons pat v) new-vars))
                                         ((consp pat)
                                          (unless (consp v) (error 'program-error))
                                          (bind-pat (car pat) (car v)) (bind-pat (cdr pat) (cdr v))))))
                          (bind-pat ll val))
                        (%feval-progn forms new-vars fns blocks tags))
                      (ev-mexp form))))))

           (return (fast-macro t
                     (let ((tag (assoc nil blocks :test #'eq)))
                       (unless tag (error "RETURN: unknown block NIL"))
                       (throw tag (if args (ev (car args)) nil)))))

           (prog1 (fast-macro t (prog1 (ev (car args)) (%feval-progn (cdr args) vars fns blocks tags))))

           (prog2 (fast-macro t
                    (ev (car args))
                    (prog1 (ev (cadr args)) (%feval-progn (cddr args) vars fns blocks tags))))

           ((prog prog*)
            (fast-macro (and (consp args) (listp (car args)))
              (let* ((bindings (car args)) (body (cdr args))
                     (btag (cons nil nil)) (pblocks (cons btag blocks)))
                (catch btag
                  (if (eq op 'prog)
                      (eval-let-parallel bindings body pblocks %feval-tagbody)
                      (eval-let-serial bindings body pblocks %feval-tagbody))))))

           (multiple-value-bind
            (fast-macro (and (consp args) (consp (cdr args)))
              (let ((mv-vars (car args)) (val-form (cadr args)) (body (cddr args)))
                (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
                  (multiple-value-bind (plain arity) (%feval-plain-ll-p mv-vars)
                    (if (and plain (null decl-sp))
                        (macrolet ((mvb-arm (n)
                                     (let* ((rs (loop for i below n collect (gensym "R")))
                                            (acc 'vars))
                                       (loop for i below n for r in rs do
                                         (setq acc `(cons (cons (nth ,i mv-vars) ,r) ,acc)))
                                       `(multiple-value-bind ,rs (ev val-form)
                                          (%feval-progn forms ,acc fns blocks tags)))))
                          (case arity
                            (0 (ev val-form) (%feval-progn forms vars fns blocks tags))
                            (1 (mvb-arm 1)) (2 (mvb-arm 2)) (3 (mvb-arm 3)) (4 (mvb-arm 4))
                            (otherwise
                             (let ((vals (multiple-value-list (ev val-form))) (new-vars vars))
                               (dolist (v mv-vars) (push (cons v (if vals (pop vals) nil)) new-vars))
                               (%feval-progn forms new-vars fns blocks tags)))))
                        (ev-mexp form)))))))

           ((dotimes dolist)
            (fast-macro (and (consp args) (consp (car args)) (consp (cdar args))
                             (or (null (cddar args)) (null (cdddar args))))
              (let* ((spec (car args)) (var (car spec)) (seq-form (cadr spec))
                     (has-res (consp (cddr spec))) (res-form (and has-res (caddr spec))))
                (multiple-value-bind (forms decl-sp) (%feval-skip-decls (cdr args))
                  (if (and (%feval-plain-var-p var) (null decl-sp)
                           (do ((p forms (cdr p))) ((null p) t) (when (atom (car p)) (return nil))))
                      (let* ((btag (cons nil nil)) (loop-blocks (cons btag blocks)))
                        (catch btag
                          (let* ((bound (%feval seq-form vars fns loop-blocks tags))
                                 (cell (cons var nil)) (loop-vars (cons cell vars))
                                 (native nil) (hot-start *%feval-ticks*))
                            (if (eq op 'dotimes)
                                (progn
                                  (unless (integerp bound) (%type-error bound 'integer))
                                  (if (fixnump bound)
                                      (let ((n (the fixnum bound)))
                                        (do ((k 0 (+ k 1))) ((>= k n))
                                          (declare (fixnum k))
                                          (when (%feval-hot-p hot-start)
                                            (setq hot-start (%feval-restart-tick)
                                                  native (%feval-compile
                                                          (%feval-rest-of-loop :do (cons 'progn forms) var k t n 1 nil)
                                                          loop-vars fns loop-blocks tags))
                                            (when native (return (funcall (the function native)))))
                                          (rplacd cell k) (%feval-progn forms loop-vars fns loop-blocks tags))
                                        (rplacd cell (if (> n 0) n 0)))
                                      (progn
                                        (do ((k 0 (+ k 1))) ((>= k bound))
                                          (rplacd cell k) (%feval-hot-step native hot-start forms loop-vars fns loop-blocks tags))
                                        (rplacd cell (if (> bound 0) bound 0)))))
                                (progn
                                  (do ((p bound (cdr p))) ((null p))
                                    (unless (consp p) (%type-error p 'list))
                                    (rplacd cell (car p)) (%feval-hot-step native hot-start forms loop-vars fns loop-blocks tags))
                                  (rplacd cell nil)))
                            (if has-res (%feval res-form loop-vars fns loop-blocks tags) nil))))
                      (ev-mexp form))))))

           (otherwise
            (let ((flags (%sym-flags op)))
              (cond
                ((= (%fixnum-logand flags 12) 0)
                 (let ((fn (%sym-fn op)))
                   (%feval-call-global (if (%unboundp fn) (symbol-function op) fn)
                                       args vars fns blocks tags)))
                ((/= (%fixnum-logand flags 4) 0)
                 (multiple-value-bind (exp expanded) (%feval-macroexpand-1 form vars fns blocks tags)
                   (if expanded
                       (ev exp)
                       (error 'simple-program-error :format-control "Cannot evaluate form ~S" :format-arguments (list form)))))
                (t (error 'simple-program-error :format-control "Unsupported special form ~S" :format-arguments (list op))))))))))))

;;; ============================================================================
;;; Public EVAL, COMPILE, COMPILE-FILE, LOAD, DISASSEMBLE
;;; ============================================================================

(defun %plain-binding-name-p (name)
  (and name (symbolp name) (not (constantp name))
       (not (member name lambda-list-keywords))))

(defun eval (form)
  (cond
    ((null *jit-eval-hook*) (%feval form nil nil nil nil))
    ;; Top-level forms can change how later forms are expanded.
    ((and (consp form) (eq (car form) 'progn))
     (do ((tail (cdr form) (cdr tail)))
         ((null tail) nil)
       (when (null (cdr tail)) (return (eval (car tail))))
       (eval (car tail))))
    (t (funcall *jit-eval-hook* form))))

(defun compile (name &optional definition)
  (let* ((def (or definition (when name (fdefinition name))))
         (fn (cond ((functionp def) def)
                   ((and (consp def) (eq (car def) 'lambda))
                    (if *jit-compile-hook*
                        (funcall *jit-compile-hook* name def)
                        (%interp-make-closure (second def) (cddr def) nil nil nil nil name)))
                   (t (error "COMPILE: invalid definition ~S" def)))))
    (when (and name definition)
      (if (and (symbolp name) (macro-function name))
          (setf (macro-function name) fn)
          (setf (fdefinition name) fn)))
    (values (or name fn) nil nil)))

(defconstant +fasl-pathname-type+ "cfasl6")

(defun compile-file-pathname (input-file &key output-file &allow-other-keys)
  (let ((in (merge-pathnames input-file)))
    (if output-file
        (merge-pathnames output-file (make-pathname :type +fasl-pathname-type+ :defaults in))
        (make-pathname :type +fasl-pathname-type+ :defaults in))))

(defvar *%in-compilation-unit* nil)

(defmacro with-compilation-unit ((&key override) &body body)
  (declare (ignore override))
  `(let ((*%in-compilation-unit* t))
     ,@body))

(defun compile-file (input-file &rest keys)
  (if *jit-compile-file-hook*
      (apply *jit-compile-file-hook* input-file keys)
      (error "COMPILE-FILE: native compiler not yet loaded")))

(defun disassemble (fn)
  (if *jit-disassemble-hook*
      (funcall *jit-disassemble-hook* fn)
      (format t "~&DISASSEMBLE: ~S~%" fn))
  nil)

(defun %fasl-file-p (path)
  "Check if PATH starts with the 8-byte COLFASL6 magic header."
  (let ((magic #(67 79 76 70 65 83 76 54))) ; "COLFASL6"
    (handler-case
        (with-open-file (s path :direction :input :element-type '(unsigned-byte 8))
          (dotimes (i 8 t)
            (let ((b (read-byte s nil nil)))
              (when (or (null b) (/= b (svref magic i)))
                (return nil)))))
      (error () nil))))

(defun load (filespec &key (verbose *load-verbose*) (print *load-print*)
                           (if-does-not-exist t) (external-format :default))
  (declare (ignore external-format))
  (when (streamp filespec)
    (when verbose (format t "~&; Loading ~S~%" filespec))
    (let ((*package* *package*)
          (*readtable* *readtable*)
          (*load-pathname* (ignore-errors (pathname filespec)))
          (*load-truename* (ignore-errors (truename filespec))))
      (let ((eof (gensym "EOF-")))
        (tagbody
         lp
           (let ((form (read filespec nil eof)))
             (when (eq form eof) (go dn))
             (let ((res (eval form)))
               (when print (format t "~&; ~S~%" res)))
             (go lp))
         dn))
      (return-from load t)))
  (let* ((p (merge-pathnames filespec))
         (found (or (probe-file p)
                    (when (null (pathname-type p))
                      (or (probe-file (make-pathname :type +fasl-pathname-type+ :defaults p))
                          (probe-file (make-pathname :type "lisp" :defaults p)))))))
    (unless found
      (if if-does-not-exist
          (error 'file-error :pathname p)
          (return-from load nil)))
    (let ((*package* *package*)
          (*readtable* *readtable*)
          (*load-pathname* p)
          (*load-truename* found))
      (when verbose
        (format t "~&; Loading ~A~%" (namestring found)))
      (cond
        ((and *jit-load-fasl-hook* (%fasl-file-p found))
         (funcall *jit-load-fasl-hook* found :verbose verbose :print print))
        ((member (pathname-type found) (list +fasl-pathname-type+ "cfasl" "cfasl2" "cfasl3" "cfasl4" "cfasl5") :test #'equal) (error 'file-error :pathname found))
        (t (with-open-file (in found :direction :input)
            (let ((eof (gensym "EOF-")))
              (tagbody
               lp
                 (let ((form (read in nil eof)))
                   (when (eq form eof) (go dn))
                   (let ((res (eval form)))
                     (when print (format t "~&; ~S~%" res)))
                   (go lp))
               dn)))))
      t)))

(defun provide (module-name)
  (let ((name (string module-name)))
    (unless (member name *modules* :test #'string=)
      (push name *modules*)))
  t)

(defun require (module-name &optional pathname-list)
  (let ((name (string module-name)))
    (unless (member name *modules* :test #'string=)
      (when (null pathname-list)
        (error 'simple-error
               :format-control "REQUIRE: don't know how to load module ~S"
               :format-arguments (list name)))
      (dolist (p (if (listp pathname-list) pathname-list (list pathname-list)))
        (when p (load p)))
      (provide name)))
  t)

(defvar *%documentation-table* (make-hash-table :test 'equal))

(defgeneric documentation (x doc-type))
(defmethod documentation (x doc-type)
  (values (gethash (cons x doc-type) *%documentation-table*)))

(defgeneric (setf documentation) (new-val x doc-type))
(defmethod (setf documentation) (new-val x doc-type)
  (setf (gethash (cons x doc-type) *%documentation-table*) new-val)
  new-val)

(defmethod documentation ((object col-mop::metaobject) (doc-type (eql t)))
  (values (gethash object *clos-documentation*)))

(defmethod (setf documentation) (value (object col-mop::metaobject) (doc-type (eql t)))
  (setf (gethash object *clos-documentation*) value))

(defmethod documentation ((class class) (doc-type (eql 'type)))
  (documentation class t))

(defmethod (setf documentation) (value (class class) (doc-type (eql 'type)))
  (setf (documentation class t) value))

(defmethod documentation ((name symbol) (doc-type (eql 'type)))
  (let ((class (find-class name nil)))
    (if class (documentation class t) (call-next-method))))

(defmethod (setf documentation) (value (name symbol) (doc-type (eql 'type)))
  (let ((class (find-class name nil)))
    (if class (setf (documentation class t) value) (call-next-method))))

(defmethod documentation ((slot col-mop::slot-definition) (doc-type (eql t)))
  (%sd-doc slot))

(defmethod (setf documentation) (value (slot col-mop::slot-definition) (doc-type (eql t)))
  (if (%slot-def-p slot) (%svset slot 11 value) (%raw-set-slot-value value slot 'col-mop::%documentation))
  value)

(defmethod documentation ((fn function) (doc-type (eql t)))
  (multiple-value-bind (doc present) (gethash (cons fn t) *%documentation-table*)
    (if present doc
        (let ((info (%obj-ref (%obj-ref fn 1) 2)))
          (when (simple-vector-p info) (svref info 1))))))

(defmethod documentation ((fn function) (doc-type (eql 'function)))
  (documentation fn t))

(defmethod (setf documentation) (value (fn function) (doc-type (eql 'function)))
  (setf (documentation fn t) value))

(defmethod documentation ((gf generic-function) (doc-type (eql 'function)))
  (documentation gf t))

(defmethod (setf documentation) (value (gf generic-function) (doc-type (eql 'function)))
  (setf (documentation gf t) value))

(defun %documented-function (name)
  (let ((gf (gethash name *clos-generic-functions*)))
    (cond (gf (svref gf 8))
          ((and (fboundp name) (not (special-operator-p name))) (fdefinition name)))))

(defmethod documentation ((name symbol) (doc-type (eql 'function)))
  (let ((fn (%documented-function name)))
    (if fn (documentation fn t) (call-next-method))))

(defmethod (setf documentation) (value (name symbol) (doc-type (eql 'function)))
  (let ((fn (%documented-function name)))
    (if fn (setf (documentation fn t) value) (call-next-method))))

(defgeneric describe-object (object stream))
(defmethod describe-object (obj stream)
  (format stream "~&~S~%  [type: ~S]~%" obj (type-of obj))
  (values))

(defun describe (obj &optional (stream *standard-output*))
  (let ((s (cond ((eq stream t) *terminal-io*)
                 ((null stream) *standard-output*)
                 (t stream))))
    (describe-object obj s))
  (values))

(defun %query-yes-no (control args prompt yes-str no-str single-char-p)
  (do () (nil)
    (when control
      (fresh-line *query-io*)
      (apply #'format *query-io* control args)
      (write-string prompt *query-io*)
      (finish-output *query-io*))
    (let ((trimmed (string-trim '(#\Space #\Tab #\Return #\Newline) (read-line *query-io* nil ""))))
      (if single-char-p
          (when (> (length trimmed) 0)
            (let ((c (char-upcase (char trimmed 0))))
              (when (char= c #\Y) (return t))
              (when (char= c #\N) (return nil))))
          (progn
            (when (string-equal trimmed yes-str) (return t))
            (when (string-equal trimmed no-str) (return nil)))))
    (format *query-io* "~&Please answer ~A or ~A.~%" yes-str no-str)))

(defun y-or-n-p (&optional control &rest args)
  (%query-yes-no control args " (y or n) " "y" "n" t))

(defun yes-or-no-p (&optional control &rest args)
  (%query-yes-no control args " (yes or no) " "yes" "no" nil))

(defun ed (&optional x)
  (declare (ignore x))
  nil)

(defun dribble (&optional pathname)
  (declare (ignore pathname))
  nil)

(defun inspect (object)
  (describe object *query-io*)
  object)

(defvar *%traced-functions* (make-hash-table :test 'equal))

(defmacro trace (&rest function-names)
  (if (null function-names)
      '(let ((res nil))
         (maphash (lambda (k v) (declare (ignore v)) (push k res)) *%traced-functions*)
         res)
      `(progn
         ,@(mapcar (lambda (fn)
                     `(unless (gethash ',fn *%traced-functions*)
                        (let ((orig (fdefinition ',fn)))
                          (setf (gethash ',fn *%traced-functions*) orig)
                          (setf (fdefinition ',fn)
                                (lambda (&rest args)
                                  (format *trace-output* "~&TRACE: calling ~S with ~S~%" ',fn args)
                                  (let ((vals (multiple-value-list (apply orig args))))
                                    (format *trace-output* "~&TRACE: ~S returned ~{~S~^, ~}~%" ',fn vals)
                                    (values-list vals)))))))
                   function-names)
         ',function-names)))

(defmacro untrace (&rest function-names)
  (if (null function-names)
      '(let ((res nil))
         (maphash (lambda (k v)
                    (setf (fdefinition k) v)
                    (push k res))
                  *%traced-functions*)
         (clrhash *%traced-functions*)
         res)
      `(progn
         ,@(mapcar (lambda (fn)
                     `(let ((orig (gethash ',fn *%traced-functions*)))
                        (when orig
                          (setf (fdefinition ',fn) orig)
                          (remhash ',fn *%traced-functions*))))
                   function-names)
         ',function-names)))

(defmacro step (form)
  form)

(defun %apropos-name-match-p (target tlen twt name)
  (declare (optimize (speed 3) (safety 0)) (fixnum tlen twt))
  (when (= tlen 0) (return-from %apropos-name-match-p t))
  (if (and (%otherp name)
           (let ((nwt (%widetag-of name)))
             (or (= nwt 9) (= nwt 10))))
      (let* ((nwt (%widetag-of name))
             (nlen (%hdr-data name))
             (last-pos (- nlen tlen)))
        (declare (fixnum nwt nlen last-pos))
        (and (>= last-pos 0)
             (not (null (%search-simple-strings-ci target name 0 0 tlen last-pos nil twt nwt)))))
      (not (null (search target name :test #'char-equal)))))

(defun apropos-list (string &optional package)
  (declare (optimize (speed 3) (safety 1)))
  (let* ((raw (string string))
         (target (if (or (%otherp-wt raw 9) (%otherp-wt raw 10)) raw (string-upcase raw)))
         (twt (%widetag-of target))
         (tlen (%hdr-data target))
         (res nil))
    (declare (fixnum twt tlen))
    (let ((seen nil))
      (flet ((collect-unique (v)
               (unless seen (setq seen (make-hash-table :test 'eq)))
               (unless (gethash v seen)
                 (setf (gethash v seen) t)
                 (push v res))))
        (if package
            (let* ((p (%pkg-designator package))
                   (ext (%obj-ref p 3)) (int (%obj-ref p 2))
                   (uses (%obj-ref p 4)) (multi-use (and uses (cdr uses)))
                   (has-ext (not (eq (%obj-ref ext 1) 0)))
                   (has-int (not (eq (%obj-ref int 1) 0))))
              (dolist (tbl (list ext int))
                (maphash (lambda (k v) (when (%apropos-name-match-p target tlen twt k) (push v res))) tbl))
              (dolist (up uses)
                (maphash (lambda (k v)
                           (when (%apropos-name-match-p target tlen twt k)
                             (unless (or (and has-ext (nth-value 1 (col::%gethash3 k ext nil)))
                                         (and has-int (nth-value 1 (col::%gethash3 k int nil))))
                               (if multi-use (collect-unique v) (push v res)))))
                         (%obj-ref up 3))))
            (dolist (p *all-packages*)
              (dolist (tbl (list (%obj-ref p 3) (%obj-ref p 2)))
                (maphash (lambda (k v) (when (%apropos-name-match-p target tlen twt k) (collect-unique v))) tbl))))))
    res))

(defun apropos (string &optional package)
  (dolist (s (apropos-list string package))
    (format t "~&~S~A~A~%"
            s
            (if (fboundp s) " (fbound)" "")
            (if (boundp s) " (bound)" "")))
  (values))

;;; ============================================================================
;;; Interactive REPL & Command-Line Driver (%col-main)
;;; ============================================================================

(defun %repl-loop ()
  (let ((eof (gensym "EOF-")))
    (tagbody
     lp
       (restart-case
           (progn
             (format *standard-output* "~&~A> " (package-name *package*))
             (finish-output *standard-output*)
             (let ((form (read *standard-input* nil eof)))
               (when (eq form eof)
                 (terpri *standard-output*)
                 (return-from %repl-loop nil))
               (setq +++ ++ ++ + + - - form)
               (let ((vals (multiple-value-list (eval form))))
                 (setq /// // // / / vals)
                 (setq *** ** ** * * (car vals))
                 (if (null vals)
                     (format *standard-output* "; No value~%")
                     (dolist (v vals)
                       (prin1 v *standard-output*)
                       (terpri *standard-output*)))
                 (finish-output *standard-output*))))
         (abort ()
           :report "Return to COL top-level REPL"
           (format *error-output* "~&; Back to top-level.~%")
           (finish-output *error-output*)))
       (go lp))))

(defun %col-main ()
  ;; Ensure packages, CWD, and standard streams are ready
  (when (null *package*)
    (setq *package* *cl-user-package*))
  (setq *default-pathname-defaults* (%getcwd-pathname))
  (let ((args (cdr (command-line-arguments))) ; skip argv[0]
        (noinform nil)
        (non-interactive nil)
        (actions nil))
    ;; Parse CLI flags
    (let ((p args))
      (tagbody
       alp
         (when (null p) (go adn))
         (let ((a (car p)))
           (cond
             ((or (string= a "--core") (string= a "--heap-mb"))
              (setq p (cddr p))) ; already handled by C main()
             ((string= a "--noinform")
              (setq noinform t p (cdr p)))
             ((or (string= a "--non-interactive") (string= a "--batch"))
              (setq non-interactive t p (cdr p)))
             ((string= a "--quit")
              (push (cons :quit nil) actions)
              (setq p (cdr p)))
             ((string= a "--eval")
              (when (cdr p)
                (push (cons :eval (cadr p)) actions)
                (setq p (cddr p))))
             ((string= a "--load")
              (when (cdr p)
                (push (cons :load (cadr p)) actions)
                (setq p (cddr p))))
             ((string= a "--script")
              (when (cdr p)
                (setq noinform t non-interactive t)
                (push (cons :load (cadr p)) actions)
                (setq p (cddr p))))
             ((and (> (length a) 0) (not (char= (char a 0) #\-)))
              (setq noinform t non-interactive t)
              (push (cons :load a) actions)
              (setq p (cdr p)))
             (t (setq p (cdr p)))))
         (go alp)
       adn))
    (setq actions (nreverse actions))
    (unless (or noinform non-interactive)
      (format t "Come On Lisp ~A (ARM64)~%" (lisp-implementation-version))
      (finish-output))
    (dolist (act actions)
      (case (car act)
        (:eval
         (let ((s (make-string-input-stream (cdr act)))
               (eof (gensym "EOF-")))
           (tagbody
            elp
              (let ((form (read s nil eof)))
                (when (eq form eof) (go edn))
                (eval form)
                (go elp))
            edn)))
        (:load
         (load (cdr act)))
        (:quit
         (quit 0))))
    (unless non-interactive
      (%repl-loop))
    (finish-output *standard-output*)
    (finish-output *error-output*)
    (quit 0)))
