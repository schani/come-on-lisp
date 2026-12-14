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
(defun lisp-implementation-version () "0.1.2")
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
;;; Full Metacircular Bootstrap Interpreter (Used in cold.core before JIT loads!)
;;; Environment representation:
;;;   (list var-alist fn-alist block-alist tag-alist macro-alist sym-macro-alist)
;;;   var-alist entry: (sym . (cell-cons)) so SETQ mutates (car cell)!
;;; ============================================================================

(defvar *%interp-specials* (make-hash-table :test 'eq))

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
(defun %env-macros (e) (svref e 4))
(defun %env-smacs (e)  (svref e 5))

(defun %make-env (&optional vars fns blocks tags macros smacs)
  (let ((e (%alloc-vec 8 6 8)))
    (%svset e 0 vars)
    (%svset e 1 fns)
    (%svset e 2 blocks)
    (%svset e 3 tags)
    (%svset e 4 macros)
    (%svset e 5 smacs)
    e))

(defun %env-copy (e &key (vars (%env-vars e)) (fns (%env-fns e))
                         (blocks (%env-blocks e)) (tags (%env-tags e))
                         (macros (%env-macros e)) (smacs (%env-smacs e)))
  (%make-env vars fns blocks tags macros smacs))

(defun %interp-extract-special-decls (decls)
  (let ((sp nil))
    (dolist (df decls sp)
      (dolist (d (cdr df))
        (when (and (consp d) (eq (car d) 'special))
          (dolist (s (cdr d)) (push s sp)))))))

(defun %interp-macroexpand-1 (form env)
  (cond
    ((symbolp form)
     (let ((sm (assoc form (%env-smacs env) :test #'eq)))
       (if sm
           (values (cdr sm) t)
           (if (assoc form (%env-vars env) :test #'eq)
               (values form nil)
               (multiple-value-bind (gexp found) (%symbol-macro-expansion form)
                 (if found (values gexp t) (values form nil)))))))
    ((and (consp form) (symbolp (car form)))
     (let* ((op (car form))
            (lm (assoc op (%env-macros env) :test #'eq)))
       (if lm
           (values (funcall (cdr lm) form env) t)
           (let ((gm (macro-function op)))
             (if gm
                 (values (funcall gm form env) t)
                 (values form nil))))))
    (t (values form nil))))

(defun %interp-progn (forms env)
  (if (null forms)
      nil
      (let ((cur forms))
        (tagbody
         lp
           (when (null (cdr cur))
             (return-from %interp-progn (%interp-eval (car cur) env)))
           (%interp-eval (car cur) env)
           (setq cur (cdr cur))
           (go lp)))))

(defun %interp-eval-with-dyn-bindings (dyn-pairs thunk)
  (if dyn-pairs
      (progv (mapcar #'car dyn-pairs) (mapcar #'cdr dyn-pairs) (funcall thunk))
      (funcall thunk)))

(defvar *%feval-special-marker* (cons :feval-special nil))
(defvar *%feval-done-sentinel* (cons :feval-done nil))
(defvar *%feval-fn-tag* (cons :feval-fn nil))

(defun %interp-make-closure (ll body env &optional name)
  (multiple-value-bind (decls doc forms) (%split-decls body t)
    (declare (ignore doc))
    (let ((decl-specials (%interp-extract-special-decls decls))
          ;; Pre-parse lambda list structure once at closure creation time!
          (req nil) (opt nil) (rest-var nil) (keys nil) (keyp nil) (allow-others nil) (aux nil)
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
             (:opt
              (if (consp item)
                  (push (list (first item) (second item) (third item)) opt)
                  (push (list item nil nil) opt)))
             (:rest (setq rest-var item))
             (:key
              (let* ((vspec (if (consp item) (first item) item))
                     (init  (if (consp item) (second item) nil))
                     (supp  (if (consp item) (third item) nil))
                     (kw    (if (consp vspec) (first vspec)
                                (intern (symbol-name vspec) *keyword-package*)))
                     (var   (if (consp vspec) (second vspec) vspec)))
                (push (list kw var init supp) keys)))
             (:aux
              (if (consp item)
                  (push (list (first item) (second item)) aux)
                  (push (list item nil) aux)))))))
      (setq req (nreverse req)
            opt (nreverse opt)
            keys (nreverse keys)
            aux (nreverse aux))
      (let ((allowed (mapcar #'car keys))
            (wrapped-forms (if name
                               (list `(block ,(if (consp name) (second name) name) ,@forms))
                               forms)))
        (lambda (&rest args)
          (let ((vars (%env-vars env))
                (dyn-bindings nil)
                (cur-args args))
            (flet ((bind-var (sym val)
                     (if (or (%interp-special-p sym) (member sym decl-specials :test #'eq))
                         (progn
                           (push (cons sym val) dyn-bindings)
                           (push (cons sym *%feval-special-marker*) vars))
                         (push (cons sym val) vars))))
              ;; Required params
              (dolist (r req)
                (when (null cur-args)
                  (error 'simple-program-error :format-control "Too few arguments to ~S" :format-arguments (list name)))
                (bind-var r (car cur-args))
                (setq cur-args (cdr cur-args)))
              ;; Optional params
              (dolist (o opt)
                (let ((ov (first o)) (oinit (second o)) (osupp (third o)))
                  (if cur-args
                      (progn
                        (bind-var ov (car cur-args))
                        (when osupp (bind-var osupp t))
                        (setq cur-args (cdr cur-args)))
                      (let ((iv (%interp-eval-with-dyn-bindings
                                 (reverse dyn-bindings)
                                 (lambda () (%interp-eval oinit (%env-copy env :vars vars))))))
                        (bind-var ov iv)
                        (when osupp (bind-var osupp nil))))))
              (when (and cur-args (not rest-var) (not keyp))
                (error 'simple-program-error :format-control "Too many arguments to ~S" :format-arguments (list name)))
              ;; Rest param
              (when rest-var
                (bind-var rest-var cur-args))
              ;; Key params
              (when keyp
                (%check-keyword-arguments cur-args allowed name allow-others)
                (dolist (k keys)
                  (let ((kw (first k)) (kv (second k)) (kinit (third k)) (ksupp (fourth k))
                        (found nil) (kval nil) (p cur-args))
                    (tagbody
                     klp
                       (when (null p) (go kdn))
                       (when (eq (car p) kw)
                         (setq found t kval (cadr p))
                         (go kdn))
                       (setq p (cddr p))
                       (go klp)
                     kdn)
                    (if found
                        (progn
                          (bind-var kv kval)
                          (when ksupp (bind-var ksupp t)))
                        (let ((iv (%interp-eval-with-dyn-bindings
                                   (reverse dyn-bindings)
                                   (lambda () (%interp-eval kinit (%env-copy env :vars vars))))))
                          (bind-var kv iv)
                          (when ksupp (bind-var ksupp nil)))))))
              ;; Aux params
              (dolist (a aux)
                (let ((av (first a)) (ainit (second a)))
                  (let ((iv (%interp-eval-with-dyn-bindings
                             (reverse dyn-bindings)
                             (lambda () (%interp-eval ainit (%env-copy env :vars vars))))))
                    (bind-var av iv))))
              (dolist (sp decl-specials)
                (unless (assoc sp dyn-bindings :test #'eq)
                  (push (cons sp *%feval-special-marker*) vars)))
              (let ((body-env (%env-copy env :vars vars)))
                (%interp-eval-with-dyn-bindings
                 (nreverse dyn-bindings)
                 (lambda () (%interp-progn wrapped-forms body-env)))))))))))

(defun %interp-make-macro-expander (mname mll mbody env)
  (let ((whole-var nil) (env-var nil) (clean-ll nil) (tail mll))
    (when (and (consp tail) (eq (car tail) '&whole))
      (setq whole-var (second tail) tail (cddr tail)))
    (tagbody
     lp
       (when (null tail) (go dn))
       (cond
         ((not (consp tail))
          (push '&rest clean-ll) (push tail clean-ll) (setq tail nil))
         ((eq (car tail) '&environment)
          (setq env-var (second tail) tail (cddr tail)))
         (t (push (car tail) clean-ll) (setq tail (cdr tail))))
       (go lp)
     dn)
    (setq clean-ll (nreverse clean-ll))
    (multiple-value-bind (decls doc forms) (%split-decls mbody t)
      (declare (ignore doc))
      (let ((fs (gensym "MFORM-"))
            (es (gensym "MENV-")))
        (%interp-make-closure
         (list fs es)
         (list `(let (,@(when (and whole-var (symbolp whole-var)) `((,whole-var ,fs)))
                      ,@(when env-var `((,env-var ,es))))
                  (destructuring-bind ,(if (consp whole-var) (cons whole-var clean-ll) clean-ll)
               ,(if (consp whole-var) `(cons ,fs (cdr ,fs)) `(cdr ,fs))
                    ,@decls
                    (block ,mname ,@forms))))
         env)))))

(defun %interp-eval (form env)
  ;; Expand symbol-macros
  (when (symbolp form)
    (let ((sm (assoc form (%env-smacs env) :test #'eq)))
      (when sm (return-from %interp-eval (%interp-eval (cdr sm) env))))
    (cond
      ((or (null form) (eq form t) (keywordp form))
       (return-from %interp-eval form))
      (t
       (let ((cell (assoc form (%env-vars env) :test #'eq)))
         (if (and cell (not (eq (cdr cell) *%feval-special-marker*)))
             (return-from %interp-eval (cdr cell))
             (multiple-value-bind (gexp found) (%symbol-macro-expansion form)
               (if found
                   (return-from %interp-eval (%interp-eval gexp env))
                   (return-from %interp-eval (symbol-value form)))))))))

  ;; Self-evaluating atoms
  (when (atom form)
    (return-from %interp-eval form))

  ;; Special forms & macroexpansion
  (let ((op (car form))
        (args (cdr form)))
    ;; ((lambda (...) ...) args...)
    (when (and (consp op) (eq (car op) 'lambda))
      (let ((fn (%interp-make-closure (second op) (cddr op) env))
            (ev-args (mapcar (lambda (a) (%interp-eval a env)) args)))
        (return-from %interp-eval (apply fn ev-args))))

    (case op
      (quote (first args))

      (progn (%interp-progn args env))

      (if (if (%interp-eval (first args) env)
              (%interp-eval (second args) env)
              (when (cddr args) (%interp-eval (third args) env))))

      (let
       (let ((bindings (first args))
             (body (cdr args)))
         (multiple-value-bind (decls doc forms) (%split-decls body)
           (declare (ignore doc))
           (let ((decl-sp (%interp-extract-special-decls decls))
                 (evaled nil))
             (dolist (b bindings)
               (let ((v (if (consp b) (first b) b))
                     (init (if (consp b) (second b) nil)))
                 (push (cons v (%interp-eval init env)) evaled)))
             (setq evaled (nreverse evaled))
             (let ((vars (%env-vars env))
                   (dyns nil))
               (dolist (ev evaled)
                 (if (or (%interp-special-p (car ev)) (member (car ev) decl-sp :test #'eq))
                     (progn
                       (push ev dyns)
                       (push (cons (car ev) *%feval-special-marker*) vars))
                     (push ev vars)))
               (dolist (sp decl-sp)
                 (unless (assoc sp dyns :test #'eq)
                   (push (cons sp *%feval-special-marker*) vars)))
               (%interp-eval-with-dyn-bindings
                (nreverse dyns)
                (lambda () (%interp-progn forms (%env-copy env :vars vars)))))))))

      (let*
       (let ((bindings (first args))
             (body (cdr args)))
         (multiple-value-bind (decls doc forms) (%split-decls body)
           (declare (ignore doc))
           (let ((decl-sp (%interp-extract-special-decls decls)))
             (labels ((let*-step (rem cur-env)
                        (if (null rem)
                            (let ((fvars (%env-vars cur-env)))
                              (dolist (sp decl-sp)
                                (push (cons sp *%feval-special-marker*) fvars))
                              (%interp-progn forms (%env-copy cur-env :vars fvars)))
                            (let* ((b (car rem))
                                   (v (if (consp b) (first b) b))
                                   (init (if (consp b) (second b) nil))
                                   (val (%interp-eval init cur-env)))
                              (if (or (%interp-special-p v) (member v decl-sp :test #'eq))
                                  (%interp-eval-with-dyn-bindings
                                   (list (cons v val))
                                   (lambda ()
                                     (let*-step (cdr rem)
                                                (%env-copy cur-env
                                                           :vars (cons (cons v *%feval-special-marker*)
                                                                       (%env-vars cur-env))))))
                                  (let*-step (cdr rem)
                                             (%env-copy cur-env
                                                        :vars (cons (cons v val)
                                                                    (%env-vars cur-env)))))))))
               (let*-step bindings env))))))

      (setq
       (let ((res nil)
             (p args))
         (tagbody
          lp
            (when (null p) (return-from %interp-eval res))
            (let ((sym (car p))
                  (val-form (cadr p)))
              (let ((sm (assoc sym (%env-smacs env) :test #'eq)))
                (if sm
                    (setq res (%interp-eval `(setf ,(cdr sm) ,val-form) env))
                    (let ((cell (assoc sym (%env-vars env) :test #'eq)))
                      (if (and cell (not (eq (cdr cell) *%feval-special-marker*)))
                          (let ((val (%interp-eval val-form env)))
                            (rplacd cell val)
                            (setq res val))
                          (multiple-value-bind (gexp found) (%symbol-macro-expansion sym)
                            (if found
                                (setq res (%interp-eval `(setf ,gexp ,val-form) env))
                                (let ((val (%interp-eval val-form env)))
                                  (%sym-set-val sym val)
                                  (setq res val)))))))))
            (setq p (cddr p))
            (go lp))))

      (function
       (let ((fn-spec (first args)))
         (cond
           ((and (consp fn-spec) (eq (car fn-spec) 'lambda))
            (%interp-make-closure (second fn-spec) (cddr fn-spec) env))
           (t
            (let ((lf (assoc fn-spec (%env-fns env) :test #'equal)))
              (if lf (cdr lf) (fdefinition fn-spec)))))))

      (lambda
       (%interp-make-closure (first args) (cdr args) env))

      (flet
       (let ((defs (first args))
             (body (cdr args))
             (new-fns (%env-fns env)))
         (dolist (d defs)
           (push (cons (first d) (%interp-make-closure (second d) (cddr d) env (first d)))
                 new-fns))
         (multiple-value-bind (decls doc forms) (%split-decls body)
           (declare (ignore decls doc))
           (%interp-progn forms (%env-copy env :fns new-fns)))))

      (labels
       (let ((defs (first args))
             (body (cdr args))
             (cells nil)
             (new-fns (%env-fns env)))
         (dolist (d defs)
           (let ((cell (cons (first d) nil)))
             (push cell cells)
             (push cell new-fns)))
         (let ((rec-env (%env-copy env :fns new-fns)))
           (dolist (d defs)
             (let ((cell (assoc (first d) new-fns :test #'equal)))
               (rplacd cell (%interp-make-closure (second d) (cddr d) rec-env (first d)))))
           (multiple-value-bind (decls doc forms) (%split-decls body)
             (declare (ignore decls doc))
             (%interp-progn forms rec-env)))))

      (macrolet
       (let ((defs (first args))
             (body (cdr args))
             (new-macs (%env-macros env)))
         (dolist (d defs)
           (push (cons (first d) (%interp-make-macro-expander (first d) (second d) (cddr d) env))
                 new-macs))
         (multiple-value-bind (decls doc forms) (%split-decls body)
           (declare (ignore decls doc))
           (%interp-progn forms (%env-copy env :macros new-macs)))))

      (symbol-macrolet
       (let ((defs (first args))
             (body (cdr args))
             (new-sm (%env-smacs env)))
         (dolist (d defs)
           (push (cons (first d) (second d)) new-sm))
         (multiple-value-bind (decls doc forms) (%split-decls body)
           (declare (ignore decls doc))
           (%interp-progn forms (%env-copy env :smacs new-sm)))))

      (block
       (let* ((bname (first args))
              (body (cdr args))
              (tag (cons bname nil))
              (new-env (%env-copy env :blocks (cons tag (%env-blocks env)))))
         (catch tag (%interp-progn body new-env))))

      (return-from
       (let* ((bname (first args))
              (tag (assoc bname (%env-blocks env) :test #'eq)))
         (unless tag (error "RETURN-FROM: unknown block ~S" bname))
         (if (cdr args)
             (throw tag (%interp-eval (second args) env))
             (throw tag nil))))

      (tagbody
       (let* ((tag (cons 'tagbody nil))
              (done-sentinel (cons 'done nil))
              (seg-alist nil)
              (p args))
         ;; Collect (label . tail-of-body) for every atomic tag
         (tagbody
          slp
            (when (null p) (go sdn))
            (when (atom (car p))
              (push (cons (car p) (cdr p)) seg-alist))
            (setq p (cdr p))
            (go slp)
          sdn)
         (let ((new-tags (%env-tags env)))
           (dolist (seg seg-alist)
             (push (cons (car seg) (cons tag (cdr seg))) new-tags))
           (let ((tb-env (%env-copy env :tags new-tags))
                 (cur args))
             (tagbody
              tlp
                (let ((jumped
                        (catch tag
                          (tagbody
                           flp
                             (when (null cur) (go fdn))
                             (unless (atom (car cur))
                               (%interp-eval (car cur) tb-env))
                             (setq cur (cdr cur))
                             (go flp)
                           fdn)
                          done-sentinel)))
                  (when (eq jumped done-sentinel) (go tdn))
                  ;; Caught a GO jump: jumped is the new tail list!
                  (setq cur jumped)
                  (go tlp))
              tdn)
             nil))))

      (go
       (let* ((lbl (first args))
              (entry (assoc lbl (%env-tags env) :test #'eql)))
         (unless entry (error "GO: unknown tag ~S" lbl))
         (throw (cadr entry) (cddr entry))))

      (catch
       (let ((tag (%interp-eval (first args) env)))
         (catch tag (%interp-progn (cdr args) env))))

      (throw
       (let ((tag (%interp-eval (first args) env)))
         (throw tag (%interp-eval (second args) env))))

      (unwind-protect
       (unwind-protect (%interp-eval (first args) env)
         (%interp-progn (cdr args) env)))

      (multiple-value-call
       (let ((fn (%interp-eval (first args) env))
             (all-vals nil))
         (dolist (f (cdr args))
           (setq all-vals (nconc all-vals (multiple-value-list (%interp-eval f env)))))
         (apply fn all-vals)))

      (multiple-value-prog1
       (multiple-value-prog1 (%interp-eval (first args) env)
         (%interp-progn (cdr args) env)))

      (values
       (values-list (mapcar (lambda (a) (%interp-eval a env)) args)))

      (the
       (%interp-eval (second args) env))

      (locally
       (multiple-value-bind (decls doc forms) (%split-decls args)
         (declare (ignore doc))
         (let ((decl-sp (%interp-extract-special-decls decls)))
           (if decl-sp
               (let ((vars (%env-vars env)))
                 (dolist (sp decl-sp)
                   (push (cons sp *%feval-special-marker*) vars))
                 (%interp-progn forms (%env-copy env :vars vars)))
               (%interp-progn forms env)))))

      (eval-when
       (let ((sits (first args)))
         (when (or (member :execute sits) (member 'eval sits))
           (%interp-progn (cdr args) env))))

      (load-time-value
       (%interp-eval (first args) (%make-env)))

      (progv
       (progv (%interp-eval (first args) env) (%interp-eval (second args) env)
         (%interp-progn (cddr args) env)))

      (declaim
       (dolist (spec args)
         (when (and (consp spec) (eq (car spec) 'special))
           (dolist (s (cdr spec)) (%interp-mark-special s))))
       nil)

      (in-package
       (let ((pkg (find-package (first args))))
         (unless pkg (error "IN-PACKAGE: package ~S not found" (first args)))
         (setq *package* pkg)))

      (defvar
       (let ((sym (first args)))
         (%interp-mark-special sym)
         (when (and (cdr args) (%unboundp (%sym-val sym)))
           (%sym-set-val sym (%interp-eval (second args) env)))
         sym))

      (defparameter
       (let ((sym (first args)))
         (%interp-mark-special sym)
         (%sym-set-val sym (%interp-eval (second args) env))
         sym))

      (defconstant
       (let ((sym (first args)))
         (%interp-mark-special sym)
         (%sym-set-val sym (%interp-eval (second args) env))
         sym))

      (defun
       (let* ((fname (first args))
              (ll (second args))
              (body (cddr args))
              (fn (if *jit-compile-hook*
                      (funcall *jit-compile-hook* fname `(lambda ,ll ,@body))
                      (%interp-make-closure ll body env fname))))
         (if (and (consp fname) (eq (car fname) 'setf))
             (%sym-set-setf-fn (second fname) fn)
             (%sym-set-fn fname fn))
         fname))

      (defmacro
       (let* ((mname (first args))
              (mll (second args))
              (mbody (cddr args))
              (exp (%interp-make-macro-expander mname mll mbody env)))
         (%install-macro mname exp)
         mname))

      (otherwise
       ;; Check lexical macro, global macro, lexical function, global function
       (multiple-value-bind (exp expanded) (%interp-macroexpand-1 form env)
         (if expanded
             (%interp-eval exp env)
             (let* ((lf (assoc op (%env-fns env) :test #'eq))
                    (fn (if lf (cdr lf) (symbol-function op)))
                    (ev-args (mapcar (lambda (a) (%interp-eval a env)) args)))
               (apply fn ev-args))))))))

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

(defun %feval-apply-fast-fn-list (entry call-args)
  (declare (optimize (speed 3) (safety 0)))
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

(defun %feval-materialize-fn (entry)
  (if (and (%otherp-wt entry 8) (eq (%svref entry 0) *%feval-fn-tag*))
      (or (%svref entry 10)
          (let ((fn (lambda (&rest call-args) (%feval-apply-fast-fn-list entry call-args))))
            (%svset entry 10 fn)
            fn))
      entry))

(defun %feval-to-interp-env (vars fns blocks tags)
  (let ((mfns nil))
    (dolist (f fns)
      (push (cons (car f) (%feval-materialize-fn (cdr f))) mfns))
    (%make-env vars (nreverse mfns) blocks tags nil nil)))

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
         (p args))
    (tagbody
     slp
       (when (null p) (go sdn))
       (when (atom (car p))
         (let ((lbl (car p)) (tail (cdr p)))
           (push (cons lbl tail) local-segs)
           (push (cons lbl (cons tb-tag tail)) new-tags)))
       (setq p (cdr p))
       (go slp)
     sdn)
    (let ((cur args)
          (fast-macros (and (null fns) (eq *macroexpand-hook* #'funcall))))
      (tagbody
       tlp
         (let ((jumped
                 (catch tb-tag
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
                                   (setq cur (cdr seg))
                                   (go flp))))
                              ((and fast-macros (eq op 'when)
                                    (consp (cdr form)) (consp (cddr form)) (null (cdddr form))
                                    (consp (caddr form)) (eq (car (caddr form)) 'go)
                                    (consp (cdr (caddr form))) (null (cddr (caddr form))))
                               (let ((seg (assoc (cadr (caddr form)) local-segs :test #'eql)))
                                 (when seg
                                   (if (%feval (cadr form) vars fns blocks new-tags)
                                       (setq cur (cdr seg))
                                       (setq cur (cdr cur)))
                                   (go flp))))
                              ((and fast-macros (eq op 'unless)
                                    (consp (cdr form)) (consp (cddr form)) (null (cdddr form))
                                    (consp (caddr form)) (eq (car (caddr form)) 'go)
                                    (consp (cdr (caddr form))) (null (cddr (caddr form))))
                               (let ((seg (assoc (cadr (caddr form)) local-segs :test #'eql)))
                                 (when seg
                                   (if (%feval (cadr form) vars fns blocks new-tags)
                                       (setq cur (cdr cur))
                                       (setq cur (cdr seg)))
                                   (go flp))))
                              ((and (eq op 'if)
                                    (consp (cdr form)) (consp (cddr form))
                                    (consp (caddr form)) (eq (car (caddr form)) 'go)
                                    (null (cdddr form)))
                               (let ((seg (assoc (cadr (caddr form)) local-segs :test #'eql)))
                                 (when seg
                                   (if (%feval (cadr form) vars fns blocks new-tags)
                                       (setq cur (cdr seg))
                                       (setq cur (cdr cur)))
                                   (go flp))))))
                          (%feval form vars fns blocks new-tags)))
                      (setq cur (cdr cur))
                      (go flp))
                   done)))
           (when (eq jumped done) (return-from %feval-tagbody nil))
           (setq cur jumped)
           (go tlp))))))

(defun %feval-contains-sym-p (form sym)
  (cond
    ((eq form sym) t)
    ((atom form) nil)
    ((eq (car form) 'quote) nil)
    (t (or (%feval-contains-sym-p (car form) sym)
           (%feval-contains-sym-p (cdr form) sym)))))

(defun %feval-loop-kw-p (x name)
  (and (symbolp x) (string-equal (symbol-name x) name)))

(defun %feval-parse-simple-loop (args)
  "Match (FOR/AS var [FROM/UPFROM start] (BELOW|TO|UPTO) limit [BY step] (SUM|COUNT|COLLECT|DO) expr).
   Returns (values limit-kind var start-expr limit-expr step-expr action body-expr) or NIL."
  (when (and (consp args)
             (or (%feval-loop-kw-p (car args) "FOR") (%feval-loop-kw-p (car args) "AS"))
             (consp (cdr args)))
    (let ((var (cadr args))
          (cur (cddr args)))
      (when (and (%feval-plain-var-p var) (consp cur))
        (let ((start-expr 0)
              (limit-kind nil)
              (limit-expr nil)
              (step-expr 1)
              (action nil)
              (body-expr nil))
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
          (unless (and (consp cur) (consp (cdr cur)) (null (cddr cur)))
            (return-from %feval-parse-simple-loop nil))
          (let ((akw (car cur)))
            (setq action
                  (cond
                    ((or (%feval-loop-kw-p akw "SUM") (%feval-loop-kw-p akw "SUMMING")) :sum)
                    ((or (%feval-loop-kw-p akw "COUNT") (%feval-loop-kw-p akw "COUNTING")) :count)
                    ((or (%feval-loop-kw-p akw "COLLECT") (%feval-loop-kw-p akw "COLLECTING")) :collect)
                    ((or (%feval-loop-kw-p akw "DO") (%feval-loop-kw-p akw "DOING")) :do)
                    (t (return-from %feval-parse-simple-loop nil))))
            (setq body-expr (cadr cur))
            (when (and (eq action :do) (not (consp body-expr)))
              (return-from %feval-parse-simple-loop nil))
            (when (%feval-contains-sym-p body-expr 'loop-finish)
              (return-from %feval-parse-simple-loop nil))
            (values limit-kind var start-expr limit-expr step-expr action body-expr)))))))

(defun %feval-simple-loop (limit-kind var start-expr limit-expr step-expr action body-expr vars fns blocks tags)
  (declare (optimize (speed 3) (safety 1)))
  (let* ((start (%feval start-expr vars fns blocks tags))
         (limit (%feval limit-expr vars fns blocks tags))
         (step (if (eql step-expr 1) 1 (%feval step-expr vars fns blocks tags)))
         (btag (cons nil nil))
         (loop-blocks (cons btag blocks))
         (cell (cons var start))
         (loop-vars (cons cell vars)))
    (catch btag
      (if (and (fixnump start) (fixnump limit) (fixnump step) (> (the fixnum step) 0))
          (let ((j (the fixnum start))
                (lim (the fixnum limit))
                (stp (the fixnum step))
                (below-p (eq limit-kind :below)))
            (declare (fixnum j lim stp))
            (case action
              (:sum
               (let ((acc 0))
                 (do () ((if below-p (>= j lim) (> j lim)) acc)
                   (rplacd cell j)
                   (setq acc (+ acc (%feval body-expr loop-vars fns loop-blocks tags)))
                   (setq j (+ j stp)))))
              (:count
               (let ((acc 0))
                 (declare (fixnum acc))
                 (do () ((if below-p (>= j lim) (> j lim)) acc)
                   (rplacd cell j)
                   (when (%feval body-expr loop-vars fns loop-blocks tags)
                     (setq acc (+ acc 1)))
                   (setq j (+ j stp)))))
              (:collect
               (let* ((head (cons nil nil)) (tail head))
                 (do () ((if below-p (>= j lim) (> j lim)) (cdr head))
                   (rplacd cell j)
                   (let ((c (cons (%feval body-expr loop-vars fns loop-blocks tags) nil)))
                     (rplacd tail c)
                     (setq tail c))
                   (setq j (+ j stp)))))
              (otherwise
               (do () ((if below-p (>= j lim) (> j lim)) nil)
                 (rplacd cell j)
                 (%feval body-expr loop-vars fns loop-blocks tags)
                 (setq j (+ j stp))))))
          (let ((j start) (below-p (eq limit-kind :below)))
            (case action
              (:sum
               (let ((acc 0))
                 (do () ((if below-p (>= j limit) (> j limit)) acc)
                   (rplacd cell j)
                   (setq acc (+ acc (%feval body-expr loop-vars fns loop-blocks tags)))
                   (setq j (+ j step)))))
              (:count
               (let ((acc 0))
                 (do () ((if below-p (>= j limit) (> j limit)) acc)
                   (rplacd cell j)
                   (when (%feval body-expr loop-vars fns loop-blocks tags)
                     (setq acc (+ acc 1)))
                   (setq j (+ j step)))))
              (:collect
               (let* ((head (cons nil nil)) (tail head))
                 (do () ((if below-p (>= j limit) (> j limit)) (cdr head))
                   (rplacd cell j)
                   (let ((c (cons (%feval body-expr loop-vars fns loop-blocks tags) nil)))
                     (rplacd tail c)
                     (setq tail c))
                   (setq j (+ j step)))))
              (otherwise
               (do () ((if below-p (>= j limit) (> j limit)) nil)
                 (rplacd cell j)
                 (%feval body-expr loop-vars fns loop-blocks tags)
                 (setq j (+ j step))))))))))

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
       (if (and cell (not (eq (cdr cell) *%feval-special-marker*)))
           (cdr cell)
           (if (and (%global-symbol-macros-p)
                    (multiple-value-bind (gexp found) (%symbol-macro-expansion form)
                      (when found (return-from %feval (%feval gexp vars fns blocks tags)))))
               nil
               (symbol-value form)))))
    ((atom form) form)
    (t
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
                     (%interp-eval form (%feval-to-interp-env vars fns blocks tags)))))
             (error 'simple-program-error :format-control "Invalid function call operator ~S" :format-arguments (list op))))
       ;; Check lexical functions (flet / labels) first!
       (when fns
         (let ((lf (assoc op fns :test #'eq)))
           (when lf
             (let ((entry (cdr lf)))
               (return-from %feval
                 (if (and (%otherp-wt entry 8) (eq (%svref entry 0) *%feval-fn-tag*))
                     (%feval-call-fast-fn entry args vars fns blocks tags)
                     (%feval-call-global entry args vars fns blocks tags)))))))
       (case op
         (quote (car args))

         (progn (%feval-progn args vars fns blocks tags))

         (if
          (if (%feval (car args) vars fns blocks tags)
              (%feval (cadr args) vars fns blocks tags)
              (when (cddr args) (%feval (caddr args) vars fns blocks tags))))

         ;; Hot binary operators (direct native inline dispatch!)
         ((+ - * < > <= >= = /= eq eql floor truncate mod rem cons logand logior logxor ash svref aref char schar nth getf)
          (cond
            ((and (consp args) (consp (cdr args)) (null (cddr args)))
             (let ((a (%feval (car args) vars fns blocks tags))
                   (b (%feval (cadr args) vars fns blocks tags)))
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
             (let ((a (%feval (car args) vars fns blocks tags))
                   (b (%feval (cadr args) vars fns blocks tags))
                   (c (%feval (caddr args) vars fns blocks tags)))
               (locally (declare (optimize (safety 1))) (getf a b c))))
            ((and (or (eq op '+) (eq op '*))
                  (consp args) (consp (cdr args)) (consp (cddr args)) (null (cdddr args)))
             (let ((a (%feval (car args) vars fns blocks tags))
                   (b (%feval (cadr args) vars fns blocks tags))
                   (c (%feval (caddr args) vars fns blocks tags)))
               (if (eq op '+) (+ (+ a b) c) (* (* a b) c))))
            (t (%feval-call-global (symbol-function op) args vars fns blocks tags))))

         ;; Fast LIST constructor (0..4 args)
         (list
          (cond
            ((null args) nil)
            ((null (cdr args)) (cons (%feval (car args) vars fns blocks tags) nil))
            ((null (cddr args))
             (let ((a1 (%feval (car args) vars fns blocks tags))
                   (a2 (%feval (cadr args) vars fns blocks tags)))
               (cons a1 (cons a2 nil))))
            ((null (cdddr args))
             (let ((a1 (%feval (car args) vars fns blocks tags))
                   (a2 (%feval (cadr args) vars fns blocks tags))
                   (a3 (%feval (caddr args) vars fns blocks tags)))
               (cons a1 (cons a2 (cons a3 nil)))))
            ((null (cddddr args))
             (let ((a1 (%feval (car args) vars fns blocks tags))
                   (a2 (%feval (cadr args) vars fns blocks tags))
                   (a3 (%feval (caddr args) vars fns blocks tags))
                   (a4 (%feval (cadddr args) vars fns blocks tags)))
               (cons a1 (cons a2 (cons a3 (cons a4 nil))))))
            (t (%feval-call-global (symbol-function 'list) args vars fns blocks tags))))

         ;; Hot unary operators
         ((1+ 1- not null car cdr evenp oddp zerop plusp minusp abs length)
          (if (and (consp args) (null (cdr args)))
              (let ((a (%feval (car args) vars fns blocks tags)))
                (case op
                  (1+ (1+ a)) (1- (1- a)) (not (not a)) (null (null a))
                  (car (if (consp a) (car a) (if (null a) nil (%type-error a 'list))))
                  (cdr (if (consp a) (cdr a) (if (null a) nil (%type-error a 'list))))
                  (evenp (evenp a)) (oddp (oddp a))
                  (zerop (zerop a)) (plusp (plusp a)) (minusp (minusp a))
                  (abs (abs a)) (length (length a))))
              (%feval-call-global (symbol-function op) args vars fns blocks tags)))

         (setq
          (let ((res nil) (p args))
            (tagbody
             lp
               (when (null p) (return-from %feval res))
               (when (null (cdr p))
                 (error 'program-error))
               (let* ((sym (car p))
                      (val-form (cadr p))
                      (cell (and vars (assoc sym vars :test #'eq))))
                 (unless (symbolp sym)
                   (error 'program-error))
                 (if (and cell (not (eq (cdr cell) *%feval-special-marker*)))
                     (let ((val (%feval val-form vars fns blocks tags)))
                       (rplacd cell val)
                       (setq res val))
                     (if (%global-symbol-macros-p)
                         (multiple-value-bind (gexp found) (%symbol-macro-expansion sym)
                           (if found
                               (setq res (%feval `(setf ,gexp ,val-form) vars fns blocks tags))
                               (let ((val (%feval val-form vars fns blocks tags)))
                                 (when (/= (%fixnum-logand (%sym-flags sym) 2) 0)
                                   (error 'program-error))
                                 (%sym-set-val sym val)
                                 (setq res val))))
                         (let ((val (%feval val-form vars fns blocks tags)))
                           (when (/= (%fixnum-logand (%sym-flags sym) 2) 0)
                             (error 'program-error))
                           (%sym-set-val sym val)
                           (setq res val)))))
               (setq p (cddr p))
               (go lp))))

         (let
          (let ((bindings (car args)) (body (cdr args)))
            (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
              (if (and (null decl-sp)
                       (or (null bindings)
                           (and (consp bindings) (null (cdr bindings))
                                (let ((b (car bindings)))
                                  (let ((v (if (consp b) (car b) b)))
                                    (%feval-plain-var-p v))))))
                  ;; Super-fast 0- or 1-binding lexical LET!
                  (if (null bindings)
                      (%feval-progn forms vars fns blocks tags)
                      (let* ((b (car bindings))
                             (v (if (consp b) (car b) b))
                             (val (if (and (consp b) (consp (cdr b)))
                                      (%feval (cadr b) vars fns blocks tags)
                                      nil)))
                        (%feval-progn forms (cons (cons v val) vars) fns blocks tags)))
                  ;; General LET (multi-binding + optional dynamic specials)
                  (let ((new-vars vars) (dyns nil) (evaled nil))
                    (dolist (b bindings)
                      (let* ((v (if (consp b) (car b) b))
                             (val (if (and (consp b) (consp (cdr b)))
                                      (%feval (cadr b) vars fns blocks tags)
                                      nil)))
                        (when (or (not (symbolp v)) (null v) (/= (%fixnum-logand (%sym-flags v) 2) 0))
                          (error 'program-error))
                        (push (cons v val) evaled)))
                    (dolist (ev (nreverse evaled))
                      (let ((v (car ev)))
                        (if (or (/= (%fixnum-logand (%sym-flags v) 1) 0)
                                (and decl-sp (member v decl-sp :test #'eq)))
                            (progn
                              (push ev dyns)
                              (push (cons v *%feval-special-marker*) new-vars))
                            (push ev new-vars))))
                    (when decl-sp
                      (dolist (sp decl-sp)
                        (unless (assoc sp dyns :test #'eq)
                          (push (cons sp *%feval-special-marker*) new-vars))))
                    (if dyns
                        (let ((drev (nreverse dyns)))
                          (progv (mapcar #'car drev) (mapcar #'cdr drev)
                            (%feval-progn forms new-vars fns blocks tags)))
                        (%feval-progn forms new-vars fns blocks tags)))))))

         (let*
          (let ((bindings (car args)) (body (cdr args)))
            (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
              (labels ((const-init-p (e)
                         (or (null e) (eq e t) (fixnump e) (numberp e) (characterp e)
                             (stringp e) (keywordp e)
                             (and (consp e) (eq (car e) 'quote) (consp (cdr e)) (null (cddr e)))))
                       (const-init-val (e)
                         (if (consp e) (cadr e) e))
                       (let*-step (rem cur-vars)
                         (if (null rem)
                             (progn
                               (when decl-sp
                                 (dolist (sp decl-sp)
                                   (push (cons sp *%feval-special-marker*) cur-vars)))
                               (%feval-progn forms cur-vars fns blocks tags))
                             (let* ((b (car rem))
                                    (v (if (consp b) (car b) b))
                                    (val (if (and (consp b) (consp (cdr b)))
                                             (%feval (cadr b) cur-vars fns blocks tags)
                                             nil)))
                               (when (or (not (symbolp v)) (null v) (/= (%fixnum-logand (%sym-flags v) 2) 0))
                                 (error 'program-error))
                               (if (or (/= (%fixnum-logand (%sym-flags v) 1) 0)
                                       (and decl-sp (member v decl-sp :test #'eq)))
                                   ;; Batch consecutive special bindings with constant initforms into one PROGV
                                   (let ((psyms (list v))
                                         (pvals (list val))
                                         (nvars (cons (cons v *%feval-special-marker*) cur-vars))
                                         (tail (cdr rem)))
                                     (tagbody
                                      blp
                                        (when (consp tail)
                                          (let* ((nb (car tail))
                                                 (nv (if (consp nb) (car nb) nb))
                                                 (has-init (and (consp nb) (consp (cdr nb))))
                                                 (ninit (and has-init (cadr nb))))
                                            (when (and (symbolp nv) nv
                                                       (= (%fixnum-logand (%sym-flags nv) 2) 0)
                                                       (or (/= (%fixnum-logand (%sym-flags nv) 1) 0)
                                                           (and decl-sp (member nv decl-sp :test #'eq)))
                                                       (or (not has-init) (const-init-p ninit)))
                                              (push nv psyms)
                                              (push (if has-init (const-init-val ninit) nil) pvals)
                                              (push (cons nv *%feval-special-marker*) nvars)
                                              (setq tail (cdr tail))
                                              (go blp)))))
                                     (if (cdr psyms)
                                         (progv (nreverse psyms) (nreverse pvals)
                                           (let*-step tail nvars))
                                         (progv psyms pvals
                                           (let*-step tail nvars))))
                                   (let*-step (cdr rem) (cons (cons v val) cur-vars)))))))
                (let*-step bindings vars)))))

         (block
          (let* ((bname (car args))
                 (tag (cons bname nil)))
            (catch tag
              (%feval-progn (cdr args) vars fns (cons tag blocks) tags))))

         (return-from
          (let* ((bname (car args))
                 (tag (assoc bname blocks :test #'eq)))
            (unless tag (error "RETURN-FROM: unknown block ~S" bname))
            (if (cdr args)
                (throw tag (%feval (cadr args) vars fns blocks tags))
                (throw tag nil))))

         (tagbody
          (%feval-tagbody args vars fns blocks tags))

         (go
          (let* ((lbl (car args))
                 (entry (assoc lbl tags :test #'eql)))
            (unless entry (error "GO: unknown tag ~S" lbl))
            (throw (cadr entry) (cddr entry))))

         (catch
          (let ((tag (%feval (car args) vars fns blocks tags)))
            (catch tag (%feval-progn (cdr args) vars fns blocks tags))))

         (throw
          (let ((tag (%feval (car args) vars fns blocks tags)))
            (throw tag (%feval (cadr args) vars fns blocks tags))))

         (unwind-protect
          (unwind-protect (%feval (car args) vars fns blocks tags)
            (%feval-progn (cdr args) vars fns blocks tags)))

         (values
          (cond
            ((null args) (values))
            ((null (cdr args)) (values (%feval (car args) vars fns blocks tags)))
            ((null (cddr args))
             (let ((a1 (%feval (car args) vars fns blocks tags))
                   (a2 (%feval (cadr args) vars fns blocks tags)))
               (values a1 a2)))
            ((null (cdddr args))
             (let ((a1 (%feval (car args) vars fns blocks tags))
                   (a2 (%feval (cadr args) vars fns blocks tags))
                   (a3 (%feval (caddr args) vars fns blocks tags)))
               (values a1 a2 a3)))
            (t
             (let ((ev nil))
               (dolist (a args) (push (%feval a vars fns blocks tags) ev))
               (values-list (nreverse ev))))))

         (multiple-value-prog1
          (multiple-value-prog1 (%feval (car args) vars fns blocks tags)
            (%feval-progn (cdr args) vars fns blocks tags)))

         (multiple-value-call
          (let ((fn (%feval (car args) vars fns blocks tags))
                (all-vals nil))
            (dolist (f (cdr args))
              (setq all-vals (nconc all-vals (multiple-value-list (%feval f vars fns blocks tags)))))
            (apply fn all-vals)))

         (flet
          (let ((defs (car args)) (body (cdr args)) (new-fns fns))
            (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
              (let ((body-vars vars))
                (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) body-vars))
                (dolist (d defs)
                  (let ((fname (car d)) (ll (cadr d)) (fbody (cddr d)))
                    (multiple-value-bind (fforms fsp) (%feval-skip-decls fbody t)
                      (multiple-value-bind (plain arity) (%feval-plain-ll-p ll)
                        (if (and (symbolp fname) plain (null fsp))
                            (let ((entry (%alloc-vec 8 11 8)))
                              (%svset entry 0 *%feval-fn-tag*)
                              (%svset entry 1 fname)
                              (%svset entry 2 ll)
                              (%svset entry 3 fforms)
                              (%svset entry 4 vars)
                              (%svset entry 5 fns)
                              (%svset entry 6 blocks)
                              (%svset entry 7 tags)
                              (%svset entry 8 arity)
                              (%svset entry 9 (%feval-needs-block-p fforms fname))
                              (%svset entry 10 nil)
                              (push (cons fname entry) new-fns))
                            (return-from %feval
                              (%interp-eval form (%feval-to-interp-env vars fns blocks tags))))))))
                (%feval-progn forms body-vars new-fns blocks tags)))))

         (labels
          (let ((defs (car args)) (body (cdr args)) (new-fns fns) (entries nil))
            (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
              (let ((body-vars vars))
                (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) body-vars))
                (dolist (d defs)
                  (let ((fname (car d)) (ll (cadr d)) (fbody (cddr d)))
                    (multiple-value-bind (fforms fsp) (%feval-skip-decls fbody t)
                      (multiple-value-bind (plain arity) (%feval-plain-ll-p ll)
                        (if (and (symbolp fname) plain (null fsp))
                            (let ((entry (%alloc-vec 8 11 8)))
                              (%svset entry 0 *%feval-fn-tag*)
                              (%svset entry 1 fname)
                              (%svset entry 2 ll)
                              (%svset entry 3 fforms)
                              (%svset entry 4 vars)
                              (%svset entry 6 blocks)
                              (%svset entry 7 tags)
                              (%svset entry 8 arity)
                              (%svset entry 9 (%feval-needs-block-p fforms fname))
                              (%svset entry 10 nil)
                              (push entry entries)
                              (push (cons fname entry) new-fns))
                            (return-from %feval
                              (%interp-eval form (%feval-to-interp-env vars fns blocks tags))))))))
                (dolist (entry entries) (%svset entry 5 new-fns))
                (%feval-progn forms body-vars new-fns blocks tags)))))

         (funcall
          (let ((fn-form (car args)))
            (when (and (consp fn-form)
                       (or (and (eq (car fn-form) 'lambda) (eq *macroexpand-hook* #'funcall))
                           (and (eq (car fn-form) 'function) (consp (cdr fn-form)) (null (cddr fn-form))
                                (consp (cadr fn-form)) (eq (caadr fn-form) 'lambda))))
              (let ((lform (if (eq (car fn-form) 'lambda) fn-form (cadr fn-form))))
                (multiple-value-bind (ok fforms new-vars)
                    (%feval-inline-lambda-env (cadr lform) (cddr lform) (cdr args) vars fns blocks tags)
                  (when ok
                    (return-from %feval (%feval-progn fforms new-vars fns blocks tags))))))
            (%feval-call-global (symbol-function 'funcall) args vars fns blocks tags)))

         (lambda
          (if (eq *macroexpand-hook* #'funcall)
              (if (and (null vars) (null fns) (null blocks) (null tags) *jit-compile-hook*)
                  (funcall *jit-compile-hook* nil form)
                  (let ((ll (car args)) (fbody (cdr args)))
                    (multiple-value-bind (fforms fsp) (%feval-skip-decls fbody t)
                      (multiple-value-bind (plain arity) (%feval-plain-ll-p ll)
                        (if (and plain (null fsp))
                            (let ((entry (%alloc-vec 8 11 8)))
                              (%svset entry 0 *%feval-fn-tag*)
                              (%svset entry 1 nil)
                              (%svset entry 2 ll)
                              (%svset entry 3 fforms)
                              (%svset entry 4 vars)
                              (%svset entry 5 fns)
                              (%svset entry 6 blocks)
                              (%svset entry 7 tags)
                              (%svset entry 8 arity)
                              (%svset entry 9 nil)
                              (%svset entry 10 nil)
                              (%feval-materialize-fn entry))
                            (%interp-make-closure ll fbody
                                                  (%feval-to-interp-env vars fns blocks tags)))))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (loop
          (if (eq *macroexpand-hook* #'funcall)
              (multiple-value-bind (limit-kind var start-expr limit-expr step-expr action body-expr)
                  (%feval-parse-simple-loop args)
                (if limit-kind
                    (%feval-simple-loop limit-kind var start-expr limit-expr step-expr action body-expr
                                        vars fns blocks tags)
                    (%feval (macroexpand-1 form) vars fns blocks tags)))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (function
          (let ((fn-spec (car args)))
            (cond
              ((and (consp fn-spec) (eq (car fn-spec) 'lambda))
               (if (and (null vars) (null fns) (null blocks) (null tags) *jit-compile-hook*)
                   (funcall *jit-compile-hook* nil fn-spec)
                   (let ((ll (cadr fn-spec)) (fbody (cddr fn-spec)))
                     (multiple-value-bind (fforms fsp) (%feval-skip-decls fbody t)
                       (multiple-value-bind (plain arity) (%feval-plain-ll-p ll)
                         (if (and plain (null fsp))
                             (let ((entry (%alloc-vec 8 11 8)))
                               (%svset entry 0 *%feval-fn-tag*)
                               (%svset entry 1 nil)
                               (%svset entry 2 ll)
                               (%svset entry 3 fforms)
                               (%svset entry 4 vars)
                               (%svset entry 5 fns)
                               (%svset entry 6 blocks)
                               (%svset entry 7 tags)
                               (%svset entry 8 arity)
                               (%svset entry 9 nil)
                               (%svset entry 10 nil)
                               (%feval-materialize-fn entry))
                             (%interp-make-closure ll fbody
                                                   (%feval-to-interp-env vars fns blocks tags))))))))
              (t
               (let ((lf (and fns (assoc fn-spec fns :test #'equal))))
                 (if lf (%feval-materialize-fn (cdr lf)) (fdefinition fn-spec)))))))

         (the (%feval (cadr args) vars fns blocks tags))

         (locally
          (multiple-value-bind (forms decl-sp) (%feval-skip-decls args)
            (if decl-sp
                (let ((new-vars vars))
                  (dolist (sp decl-sp) (push (cons sp *%feval-special-marker*) new-vars))
                  (%feval-progn forms new-vars fns blocks tags))
                (%feval-progn forms vars fns blocks tags))))

         (progv
          (progv (%feval (car args) vars fns blocks tags)
                 (%feval (cadr args) vars fns blocks tags)
            (%feval-progn (cddr args) vars fns blocks tags)))

         (eval-when
          (let ((sits (car args)))
            (when (or (member :execute sits) (member 'eval sits))
              (%feval-progn (cdr args) vars fns blocks tags))))

         (load-time-value
          (%feval (car args) nil nil nil nil))

         ((macrolet symbol-macrolet)
          (%interp-eval form (%feval-to-interp-env vars fns blocks tags)))

         ;; Standard CL macros fast-pathed when *macroexpand-hook* is #'funcall
         (when
          (if (and (eq *macroexpand-hook* #'funcall) (consp args))
              (when (%feval (car args) vars fns blocks tags)
                (%feval-progn (cdr args) vars fns blocks tags))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (unless
          (if (and (eq *macroexpand-hook* #'funcall) (consp args))
              (unless (%feval (car args) vars fns blocks tags)
                (%feval-progn (cdr args) vars fns blocks tags))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (and
          (if (eq *macroexpand-hook* #'funcall)
              (if (null args)
                  t
                  (do ((p args (cdr p)))
                      ((null (cdr p)) (%feval (car p) vars fns blocks tags))
                    (unless (%feval (car p) vars fns blocks tags) (return nil))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (or
          (if (eq *macroexpand-hook* #'funcall)
              (if (null args)
                  nil
                  (do ((p args (cdr p)))
                      ((null (cdr p)) (%feval (car p) vars fns blocks tags))
                    (let ((v (%feval (car p) vars fns blocks tags)))
                      (when v (return v)))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (cond
          (if (eq *macroexpand-hook* #'funcall)
              (do ((p args (cdr p))) ((null p) nil)
                (let* ((clause (car p)) (test (car clause)) (body (cdr clause)))
                  (cond
                    ((eq test t) (return (if body (%feval-progn body vars fns blocks tags) t)))
                    ((null body) (let ((v (%feval test vars fns blocks tags))) (when v (return v))))
                    ((%feval test vars fns blocks tags) (return (%feval-progn body vars fns blocks tags))))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (case
          (if (eq *macroexpand-hook* #'funcall)
              (let ((key (%feval (car args) vars fns blocks tags)))
                (do ((p (cdr args) (cdr p))) ((null p) nil)
                  (let* ((clause (car p)) (keys (car clause)) (body (cdr clause)))
                    (when (cond
                            ((or (eq keys t) (eq keys 'otherwise)) t)
                            ((null keys) nil)
                            ((consp keys) (member key keys :test #'eql))
                            (t (eql key keys)))
                      (return (%feval-progn body vars fns blocks tags))))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         ((typecase etypecase)
          (if (and (eq *macroexpand-hook* #'funcall) (consp args))
              (let ((val (%feval (car args) vars fns blocks tags)))
                (do ((p (cdr args) (cdr p))) ((null p)
                                              (when (eq op 'etypecase)
                                                (%type-error val (cons 'or (mapcar #'car (cdr args))))))
                  (let* ((clause (car p)) (tspec (car clause)) (body (cdr clause)))
                    (when (cond
                            ((eq tspec t) t)
                            ((and (eq op 'typecase) (eq tspec 'otherwise) (null (cdr p))) t)
                            ((eq tspec 'fixnum) (%fixnump val))
                            ((eq tspec 'cons) (consp val))
                            ((eq tspec 'string) (stringp val))
                            ((eq tspec 'symbol) (symbolp val))
                            ((eq tspec 'null) (null val))
                            ((eq tspec 'list) (listp val))
                            ((eq tspec 'integer) (integerp val))
                            ((eq tspec 'character) (characterp val))
                            ((eq tspec 'number) (numberp val))
                            ((eq tspec 'float) (floatp val))
                            ((eq tspec 'double-float) (double-float-p val))
                            ((eq tspec 'single-float) (single-float-p val))
                            ((eq tspec 'vector) (vectorp val))
                            ((eq tspec 'simple-vector) (simple-vector-p val))
                            ((eq tspec 'array) (arrayp val))
                            ((eq tspec 'function) (functionp val))
                            ((eq tspec 'hash-table) (hash-table-p val))
                            (t (typep val tspec)))
                      (return (%feval-progn body vars fns blocks tags))))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (setf
          (if (eq *macroexpand-hook* #'funcall)
              (let ((res nil) (p args))
                (tagbody
                 slp
                   (when (null p) (return-from %feval res))
                   (when (null (cdr p))
                     (return-from %feval (%feval (macroexpand-1 form) vars fns blocks tags)))
                   (let ((place (car p)) (val-form (cadr p)))
                     (cond
                       ((symbolp place)
                        (let ((cell (and vars (assoc place vars :test #'eq))))
                          (if (and cell (not (eq (cdr cell) *%feval-special-marker*)))
                              (let ((val (%feval val-form vars fns blocks tags)))
                                (rplacd cell val)
                                (setq res val))
                              (if (and (%global-symbol-macros-p)
                                       (nth-value 1 (%symbol-macro-expansion place)))
                                  (setq res (%feval (macroexpand-1 (list 'setf place val-form))
                                                    vars fns blocks tags))
                                  (let ((val (%feval val-form vars fns blocks tags)))
                                    (when (/= (%fixnum-logand (%sym-flags place) 2) 0)
                                      (error 'program-error))
                                    (%sym-set-val place val)
                                    (setq res val))))))
                       ((and (consp place) (symbolp (car place))
                             (not (and fns (assoc (list 'setf (car place)) fns :test #'equal))))
                        (let ((pop (car place)) (pargs (cdr place)))
                          (case pop
                            (svref
                             (if (and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                 (let ((v (%feval (car pargs) vars fns blocks tags))
                                       (i (%feval (cadr pargs) vars fns blocks tags))
                                       (val (%feval val-form vars fns blocks tags)))
                                   (setq res (locally (declare (optimize (safety 1))) (setf (svref v i) val))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            (aref
                             (cond
                               ((and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                (let ((a (%feval (car pargs) vars fns blocks tags))
                                      (i (%feval (cadr pargs) vars fns blocks tags))
                                      (val (%feval val-form vars fns blocks tags)))
                                  (setq res (locally (declare (optimize (safety 1))) (setf (aref a i) val)))))
                               ((and (consp pargs) (consp (cdr pargs)) (consp (cddr pargs)) (null (cdddr pargs)))
                                (let ((a (%feval (car pargs) vars fns blocks tags))
                                      (i (%feval (cadr pargs) vars fns blocks tags))
                                      (j (%feval (caddr pargs) vars fns blocks tags))
                                      (val (%feval val-form vars fns blocks tags)))
                                  (setq res (locally (declare (optimize (safety 1))) (setf (aref a i j) val)))))
                               (t (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags)))))
                            ((car first)
                             (if (and (consp pargs) (null (cdr pargs)))
                                 (let ((c (%feval (car pargs) vars fns blocks tags))
                                       (val (%feval val-form vars fns blocks tags)))
                                   (unless (consp c) (%type-error c 'cons))
                                   (setq res (locally (declare (optimize (safety 1))) (setf (car c) val))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            ((cdr rest)
                             (if (and (consp pargs) (null (cdr pargs)))
                                 (let ((c (%feval (car pargs) vars fns blocks tags))
                                       (val (%feval val-form vars fns blocks tags)))
                                   (unless (consp c) (%type-error c 'cons))
                                   (setq res (locally (declare (optimize (safety 1))) (setf (cdr c) val))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            ((cadr second)
                             (if (and (consp pargs) (null (cdr pargs)))
                                 (let ((c (%feval (car pargs) vars fns blocks tags))
                                       (val (%feval val-form vars fns blocks tags)))
                                   (unless (and (consp c) (consp (cdr c)))
                                     (%type-error (if (consp c) (cdr c) c) 'cons))
                                   (setq res (locally (declare (optimize (safety 1))) (setf (cadr c) val))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            (getf
                             (if (and (consp pargs) (consp (cdr pargs))
                                      (or (null (cddr pargs)) (and (consp (cddr pargs)) (null (cdddr pargs))))
                                      (symbolp (car pargs)) (car pargs))
                                 (let* ((psym (car pargs))
                                        (cell (and vars (assoc psym vars :test #'eq)))
                                        (lex-cell (and cell (not (eq (cdr cell) *%feval-special-marker*)) cell)))
                                   (if (and (null lex-cell) (%global-symbol-macros-p)
                                            (nth-value 1 (%symbol-macro-expansion psym)))
                                       (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))
                                       (let ((ind (%feval (cadr pargs) vars fns blocks tags)))
                                         (when (cddr pargs) (%feval (caddr pargs) vars fns blocks tags))
                                         (let ((val (%feval val-form vars fns blocks tags))
                                               (plist (if lex-cell (cdr lex-cell) (symbol-value psym))))
                                           (when (and (null lex-cell) (/= (%fixnum-logand (%sym-flags psym) 2) 0))
                                             (error 'program-error))
                                           (let ((found nil) (cur plist))
                                             (tagbody
                                              glp
                                                (when (null cur) (go gdn))
                                                (unless (and (consp cur) (consp (cdr cur)))
                                                  (error 'type-error :datum plist :expected-type 'list))
                                                (when (eq (car cur) ind)
                                                  (rplaca (cdr cur) val)
                                                  (setq found t)
                                                  (go gdn))
                                                (setq cur (cddr cur))
                                                (go glp)
                                              gdn)
                                             (unless found
                                               (let ((new-plist (cons ind (cons val plist))))
                                                 (if lex-cell
                                                     (rplacd lex-cell new-plist)
                                                     (%sym-set-val psym new-plist)))))
                                           (setq res val)))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            (symbol-value
                             (if (and (consp pargs) (null (cdr pargs)))
                                 (let ((s (%feval (car pargs) vars fns blocks tags))
                                       (val (%feval val-form vars fns blocks tags)))
                                   (setq res (locally (declare (optimize (safety 1))) (setf (symbol-value s) val))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            (gethash
                             (cond
                               ((and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                (let ((k (%feval (car pargs) vars fns blocks tags))
                                      (ht (%feval (cadr pargs) vars fns blocks tags))
                                      (val (%feval val-form vars fns blocks tags)))
                                  (setq res (locally (declare (optimize (safety 1))) (setf (gethash k ht) val)))))
                               ((and (consp pargs) (consp (cdr pargs)) (consp (cddr pargs)) (null (cdddr pargs)))
                                (let ((k (%feval (car pargs) vars fns blocks tags))
                                      (ht (%feval (cadr pargs) vars fns blocks tags)))
                                  (%feval (caddr pargs) vars fns blocks tags)
                                  (let ((val (%feval val-form vars fns blocks tags)))
                                    (setq res (locally (declare (optimize (safety 1))) (setf (gethash k ht) val))))))
                               (t (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags)))))
                            (slot-value
                             (if (and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                 (let ((obj (%feval (car pargs) vars fns blocks tags))
                                       (sn (%feval (cadr pargs) vars fns blocks tags))
                                       (val (%feval val-form vars fns blocks tags)))
                                   (setq res (locally (declare (optimize (safety 1))) (setf (slot-value obj sn) val))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            ((char schar)
                             (if (and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                 (let ((str (%feval (car pargs) vars fns blocks tags))
                                       (i (%feval (cadr pargs) vars fns blocks tags))
                                       (val (%feval val-form vars fns blocks tags)))
                                   (setq res (locally (declare (optimize (safety 1)))
                                               (if (eq pop 'schar) (setf (schar str i) val) (setf (char str i) val)))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            (elt
                             (if (and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                 (let ((seq (%feval (car pargs) vars fns blocks tags))
                                       (i (%feval (cadr pargs) vars fns blocks tags))
                                       (val (%feval val-form vars fns blocks tags)))
                                   (setq res (locally (declare (optimize (safety 1))) (setf (elt seq i) val))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            (nth
                             (if (and (consp pargs) (consp (cdr pargs)) (null (cddr pargs)))
                                 (let ((n (%feval (car pargs) vars fns blocks tags))
                                       (lst (%feval (cadr pargs) vars fns blocks tags))
                                       (val (%feval val-form vars fns blocks tags)))
                                   (setq res (locally (declare (optimize (safety 1))) (setf (nth n lst) val))))
                                 (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))
                            (otherwise
                             (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags))))))
                       (t (setq res (%feval (macroexpand-1 (list 'setf place val-form)) vars fns blocks tags)))))
                   (setq p (cddr p))
                   (go slp)))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (rotatef
          (if (eq *macroexpand-hook* #'funcall)
              (cond
                ((null args) nil)
                ((and (consp args) (null (cdr args)) (symbolp (car args)) (car args))
                 (let* ((s1 (car args))
                        (c1 (and vars (assoc s1 vars :test #'eq)))
                        (l1 (and c1 (not (eq (cdr c1) *%feval-special-marker*)) c1)))
                   (if (and (null l1) (%global-symbol-macros-p) (nth-value 1 (%symbol-macro-expansion s1)))
                       (%feval (macroexpand-1 form) vars fns blocks tags)
                       (progn
                         (unless l1
                           (symbol-value s1)
                           (when (/= (%fixnum-logand (%sym-flags s1) 2) 0) (error 'program-error)))
                         nil))))
                ((and (consp args) (consp (cdr args)) (null (cddr args))
                      (symbolp (car args)) (car args) (symbolp (cadr args)) (cadr args))
                 (let* ((s1 (car args)) (s2 (cadr args))
                        (c1 (and vars (assoc s1 vars :test #'eq)))
                        (l1 (and c1 (not (eq (cdr c1) *%feval-special-marker*)) c1))
                        (c2 (and vars (assoc s2 vars :test #'eq)))
                        (l2 (and c2 (not (eq (cdr c2) *%feval-special-marker*)) c2)))
                   (if (or (and (null l1) (%global-symbol-macros-p) (nth-value 1 (%symbol-macro-expansion s1)))
                           (and (null l2) (%global-symbol-macros-p) (nth-value 1 (%symbol-macro-expansion s2))))
                       (%feval (macroexpand-1 form) vars fns blocks tags)
                       (let ((v1 (if l1 (cdr l1) (symbol-value s1)))
                             (v2 (if l2 (cdr l2) (symbol-value s2))))
                         (if l1 (rplacd l1 v2)
                             (progn (when (/= (%fixnum-logand (%sym-flags s1) 2) 0) (error 'program-error))
                                    (%sym-set-val s1 v2)))
                         (if l2 (rplacd l2 v1)
                             (progn (when (/= (%fixnum-logand (%sym-flags s2) 2) 0) (error 'program-error))
                                    (%sym-set-val s2 v1)))
                         nil))))
                ((do ((p args (cdr p))) ((null p) t)
                   (unless (and (consp p) (symbolp (car p)) (car p)
                                (let* ((s (car p))
                                       (c (and vars (assoc s vars :test #'eq))))
                                  (or (and c (not (eq (cdr c) *%feval-special-marker*)))
                                      (not (and (%global-symbol-macros-p)
                                                (nth-value 1 (%symbol-macro-expansion s)))))))
                     (return nil)))
                 (let ((cells nil) (vals nil))
                   (dolist (s args)
                     (let* ((c (and vars (assoc s vars :test #'eq)))
                            (l (and c (not (eq (cdr c) *%feval-special-marker*)) c)))
                       (push (cons s l) cells)
                       (push (if l (cdr l) (symbol-value s)) vals)))
                   (setq cells (nreverse cells) vals (nreverse vals))
                   (let ((v1 (car vals)) (vp (cdr vals)))
                     (do ((cp cells (cdr cp))) ((null cp) nil)
                       (let* ((entry (car cp)) (s (car entry)) (l (cdr entry))
                              (nv (if vp (prog1 (car vp) (setq vp (cdr vp))) v1)))
                         (if l (rplacd l nv)
                             (progn (when (/= (%fixnum-logand (%sym-flags s) 2) 0) (error 'program-error))
                                    (%sym-set-val s nv))))))))
                (t (%feval (macroexpand-1 form) vars fns blocks tags)))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (shiftf
          (if (and (eq *macroexpand-hook* #'funcall)
                   (consp args) (consp (cdr args))
                   (do ((p args (cdr p))) ((null (cdr p)) t)
                     (unless (and (consp p) (symbolp (car p)) (car p)
                                  (let* ((s (car p))
                                         (c (and vars (assoc s vars :test #'eq))))
                                    (or (and c (not (eq (cdr c) *%feval-special-marker*)))
                                        (not (and (%global-symbol-macros-p)
                                                  (nth-value 1 (%symbol-macro-expansion s)))))))
                       (return nil))))
              (let ((cells nil) (vals nil) (new-val nil))
                (do ((p args (cdr p))) ((null (cdr p)) (setq new-val (%feval (car p) vars fns blocks tags)))
                  (let* ((s (car p))
                         (c (and vars (assoc s vars :test #'eq)))
                         (l (and c (not (eq (cdr c) *%feval-special-marker*)) c)))
                    (push (cons s l) cells)
                    (push (if l (cdr l) (symbol-value s)) vals)))
                (setq cells (nreverse cells) vals (nreverse vals))
                (let ((first-val (car vals)) (vp (cdr vals)))
                  (do ((cp cells (cdr cp))) ((null cp) first-val)
                    (let* ((entry (car cp)) (s (car entry)) (l (cdr entry))
                           (nv (if vp (prog1 (car vp) (setq vp (cdr vp))) new-val)))
                      (if l (rplacd l nv)
                          (progn (when (/= (%fixnum-logand (%sym-flags s) 2) 0) (error 'program-error))
                                 (%sym-set-val s nv)))))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (psetq
          (if (and (eq *macroexpand-hook* #'funcall)
                   (do ((p args (cddr p))) ((null p) t)
                     (unless (and (consp p) (consp (cdr p)) (symbolp (car p)) (car p)
                                  (let* ((s (car p))
                                         (c (and vars (assoc s vars :test #'eq))))
                                    (or (and c (not (eq (cdr c) *%feval-special-marker*)))
                                        (not (and (%global-symbol-macros-p)
                                                  (nth-value 1 (%symbol-macro-expansion s)))))))
                       (return nil))))
              (let ((pairs nil))
                (do ((p args (cddr p))) ((null p))
                  (let* ((s (car p))
                         (v (%feval (cadr p) vars fns blocks tags)))
                    (push (cons s v) pairs)))
                (dolist (pair (nreverse pairs) nil)
                  (let* ((s (car pair)) (v (cdr pair))
                         (c (and vars (assoc s vars :test #'eq)))
                         (l (and c (not (eq (cdr c) *%feval-special-marker*)) c)))
                    (if l (rplacd l v)
                        (progn (when (/= (%fixnum-logand (%sym-flags s) 2) 0) (error 'program-error))
                               (%sym-set-val s v))))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (pushnew
          (if (and (eq *macroexpand-hook* #'funcall)
                   (consp args) (consp (cdr args))
                   (symbolp (cadr args)) (cadr args))
              (let* ((psym (cadr args))
                     (c (and vars (assoc psym vars :test #'eq)))
                     (l (and c (not (eq (cdr c) *%feval-special-marker*)) c)))
                (if (and (null l) (%global-symbol-macros-p) (nth-value 1 (%symbol-macro-expansion psym)))
                    (%feval (macroexpand-1 form) vars fns blocks tags)
                    (let ((item (%feval (car args) vars fns blocks tags))
                          (rest-kw (cddr args)))
                      (if (null rest-kw)
                          (let ((lst (if l (cdr l) (symbol-value psym))))
                            (when (and (null l) (/= (%fixnum-logand (%sym-flags psym) 2) 0))
                              (error 'program-error))
                            (if (locally (declare (optimize (safety 1))) (member item lst))
                                lst
                                (let ((nlst (cons item lst)))
                                  (if l (rplacd l nlst) (%sym-set-val psym nlst))
                                  nlst)))
                          (let ((ev-kw nil))
                            (do ((p rest-kw (cdr p))) ((null p))
                              (push (%feval (car p) vars fns blocks tags) ev-kw))
                            (let ((lst (if l (cdr l) (symbol-value psym))))
                              (when (and (null l) (/= (%fixnum-logand (%sym-flags psym) 2) 0))
                                (error 'program-error))
                              (let ((nlst (locally (declare (optimize (safety 1)))
                                            (apply #'adjoin item lst (nreverse ev-kw)))))
                                (if l (rplacd l nlst) (%sym-set-val psym nlst))
                                nlst)))))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (remf
          (if (and (eq *macroexpand-hook* #'funcall)
                   (consp args) (consp (cdr args)) (null (cddr args))
                   (symbolp (car args)) (car args))
              (let* ((psym (car args))
                     (c (and vars (assoc psym vars :test #'eq)))
                     (l (and c (not (eq (cdr c) *%feval-special-marker*)) c)))
                (if (and (null l) (%global-symbol-macros-p) (nth-value 1 (%symbol-macro-expansion psym)))
                    (%feval (macroexpand-1 form) vars fns blocks tags)
                    (let ((ind (%feval (cadr args) vars fns blocks tags))
                          (plist (if l (cdr l) (symbol-value psym))))
                      (when (and (null l) (/= (%fixnum-logand (%sym-flags psym) 2) 0))
                        (error 'program-error))
                      (cond
                        ((null plist) nil)
                        ((not (and (consp plist) (consp (cdr plist))))
                         (error 'type-error :datum plist :expected-type 'list))
                        ((eq (car plist) ind)
                         (let ((tail (cddr plist)))
                           (if l (rplacd l tail) (%sym-set-val psym tail)))
                         t)
                        (t
                         (do ((prev (cdr plist) (cdr cur))
                              (cur (cddr plist) (cddr cur)))
                             ((null cur) nil)
                           (unless (and (consp cur) (consp (cdr cur)))
                             (error 'type-error :datum plist :expected-type 'list))
                           (when (eq (car cur) ind)
                             (rplacd prev (cddr cur))
                             (return t))))))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (destructuring-bind
          (if (and (eq *macroexpand-hook* #'funcall) (consp args) (consp (cdr args)))
              (let ((ll (car args)) (expr (cadr args)) (body (cddr args)))
                (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
                  (if (and (null decl-sp)
                           (labels ((simple-pat-p (pat)
                                      (cond ((null pat) t)
                                            ((symbolp pat) (%feval-plain-var-p pat))
                                            ((consp pat) (and (simple-pat-p (car pat))
                                                              (simple-pat-p (cdr pat))))
                                            (t nil))))
                             (simple-pat-p ll)))
                      (let ((val (%feval expr vars fns blocks tags))
                            (new-vars vars))
                        (labels ((bind-pat (pat v)
                                   (cond ((null pat)
                                          (unless (null v) (error 'program-error)))
                                         ((symbolp pat)
                                          (push (cons pat v) new-vars))
                                         ((consp pat)
                                          (unless (consp v) (error 'program-error))
                                          (bind-pat (car pat) (car v))
                                          (bind-pat (cdr pat) (cdr v))))))
                          (bind-pat ll val))
                        (%feval-progn forms new-vars fns blocks tags))
                      (%feval (macroexpand-1 form) vars fns blocks tags))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (return
          (if (eq *macroexpand-hook* #'funcall)
              (let ((tag (assoc nil blocks :test #'eq)))
                (unless tag (error "RETURN: unknown block NIL"))
                (if args
                    (throw tag (%feval (car args) vars fns blocks tags))
                    (throw tag nil)))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (prog1
          (if (eq *macroexpand-hook* #'funcall)
              (prog1 (%feval (car args) vars fns blocks tags)
                (%feval-progn (cdr args) vars fns blocks tags))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (prog2
          (if (eq *macroexpand-hook* #'funcall)
              (progn
                (%feval (car args) vars fns blocks tags)
                (prog1 (%feval (cadr args) vars fns blocks tags)
                  (%feval-progn (cddr args) vars fns blocks tags)))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (multiple-value-bind
          (if (and (eq *macroexpand-hook* #'funcall) (consp args) (consp (cdr args)))
              (let ((mv-vars (car args))
                    (val-form (cadr args))
                    (body (cddr args)))
                (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
                  (multiple-value-bind (plain arity) (%feval-plain-ll-p mv-vars)
                    (if (and plain (null decl-sp))
                        (case arity
                          (0 (progn (%feval val-form vars fns blocks tags)
                                    (%feval-progn forms vars fns blocks tags)))
                          (1 (let ((r1 (%feval val-form vars fns blocks tags)))
                               (%feval-progn forms (cons (cons (car mv-vars) r1) vars) fns blocks tags)))
                          (2 (multiple-value-bind (r1 r2) (%feval val-form vars fns blocks tags)
                               (%feval-progn forms
                                             (cons (cons (cadr mv-vars) r2)
                                                   (cons (cons (car mv-vars) r1) vars))
                                             fns blocks tags)))
                          (3 (multiple-value-bind (r1 r2 r3) (%feval val-form vars fns blocks tags)
                               (%feval-progn forms
                                             (cons (cons (caddr mv-vars) r3)
                                                   (cons (cons (cadr mv-vars) r2)
                                                         (cons (cons (car mv-vars) r1) vars)))
                                             fns blocks tags)))
                          (4 (multiple-value-bind (r1 r2 r3 r4) (%feval val-form vars fns blocks tags)
                               (%feval-progn forms
                                             (cons (cons (cadddr mv-vars) r4)
                                                   (cons (cons (caddr mv-vars) r3)
                                                         (cons (cons (cadr mv-vars) r2)
                                                               (cons (cons (car mv-vars) r1) vars))))
                                             fns blocks tags)))
                          (otherwise
                           (let ((vals (multiple-value-list (%feval val-form vars fns blocks tags)))
                                 (new-vars vars))
                             (dolist (v mv-vars)
                               (push (cons v (if vals (pop vals) nil)) new-vars))
                             (%feval-progn forms new-vars fns blocks tags))))
                        (%feval (macroexpand-1 form) vars fns blocks tags)))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (dotimes
          (if (and (eq *macroexpand-hook* #'funcall) (consp args) (consp (car args))
                   (consp (cdar args)) (or (null (cddar args)) (null (cdddar args))))
              (let* ((spec (car args))
                     (var (car spec))
                     (count-form (cadr spec))
                     (has-res (consp (cddr spec)))
                     (res-form (and has-res (caddr spec)))
                     (body (cdr args)))
                (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
                  (if (and (%feval-plain-var-p var) (null decl-sp)
                           (do ((p forms (cdr p))) ((null p) t)
                             (when (atom (car p)) (return nil))))
                      (let* ((btag (cons nil nil))
                             (loop-blocks (cons btag blocks)))
                        (catch btag
                          (let ((limit (%feval count-form vars fns loop-blocks tags)))
                            (unless (integerp limit) (%type-error limit 'integer))
                            (let* ((cell (cons var 0))
                                   (loop-vars (cons cell vars)))
                              (if (fixnump limit)
                                  (let ((n (the fixnum limit)))
                                    (do ((k 0 (+ k 1))) ((>= k n))
                                      (declare (fixnum k))
                                      (rplacd cell k)
                                      (%feval-progn forms loop-vars fns loop-blocks tags))
                                    (rplacd cell (if (> n 0) n 0)))
                                  (progn
                                    (do ((k 0 (+ k 1))) ((>= k limit))
                                      (rplacd cell k)
                                      (%feval-progn forms loop-vars fns loop-blocks tags))
                                    (rplacd cell (if (> limit 0) limit 0))))
                              (if has-res
                                  (%feval res-form loop-vars fns loop-blocks tags)
                                  nil)))))
                      (%feval (macroexpand-1 form) vars fns blocks tags))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (dolist
          (if (and (eq *macroexpand-hook* #'funcall) (consp args) (consp (car args))
                   (consp (cdar args)) (or (null (cddar args)) (null (cdddar args))))
              (let* ((spec (car args))
                     (var (car spec))
                     (list-form (cadr spec))
                     (has-res (consp (cddr spec)))
                     (res-form (and has-res (caddr spec)))
                     (body (cdr args)))
                (multiple-value-bind (forms decl-sp) (%feval-skip-decls body)
                  (if (and (%feval-plain-var-p var) (null decl-sp)
                           (do ((p forms (cdr p))) ((null p) t)
                             (when (atom (car p)) (return nil))))
                      (let* ((btag (cons nil nil))
                             (loop-blocks (cons btag blocks)))
                        (catch btag
                          (let* ((lst (%feval list-form vars fns loop-blocks tags))
                                 (cell (cons var nil))
                                 (loop-vars (cons cell vars)))
                            (do ((p lst (cdr p))) ((null p))
                              (unless (consp p) (%type-error p 'list))
                              (rplacd cell (car p))
                              (%feval-progn forms loop-vars fns loop-blocks tags))
                            (rplacd cell nil)
                            (if has-res
                                (%feval res-form loop-vars fns loop-blocks tags)
                                nil))))
                      (%feval (macroexpand-1 form) vars fns blocks tags))))
              (%feval (macroexpand-1 form) vars fns blocks tags)))

         (otherwise
          (let ((flags (%sym-flags op)))
            (cond
              ((= (%fixnum-logand flags 12) 0)
               (let ((fn (%sym-fn op)))
                 (if (%unboundp fn)
                     (%feval-call-global (symbol-function op) args vars fns blocks tags)
                     (%feval-call-global fn args vars fns blocks tags))))
              ((/= (%fixnum-logand flags 4) 0)
               (multiple-value-bind (exp expanded) (macroexpand-1 form)
                 (if expanded
                     (%feval exp vars fns blocks tags)
                     (%interp-eval form (%feval-to-interp-env vars fns blocks tags)))))
              (t (%interp-eval form (%feval-to-interp-env vars fns blocks tags)))))))))))

;;; ============================================================================
;;; Public EVAL, COMPILE, COMPILE-FILE, LOAD, DISASSEMBLE
;;; ============================================================================

(defun %eval-simple-p (form)
  (cond
    ((symbolp form)
     (not (nth-value 1 (%symbol-macro-expansion form))))
    ((atom form) t)
    (t
     (let ((op (car form)) (args (cdr form)))
       (case op
         (quote (and (consp args) (null (cdr args))))
         (function
          (and (consp args) (null (cdr args))
               (%valid-function-name-p (car args))
               (if (symbolp (car args))
                   (and (car args) (functionp (%sym-fn (car args)))
                        (not (special-operator-p (car args))))
                   (fboundp (car args)))))
         ((if progv)
          (and (consp args) (consp (cdr args))
               (or (eq op 'progv) (null (cddr args))
                   (and (consp (cddr args)) (null (cdddr args))))
               (every #'%eval-simple-p args)))
         (setq
          (do ((tail args (cddr tail)))
              ((null tail) t)
            (unless (and (consp tail) (consp (cdr tail))
                         (let ((name (car tail)))
                           (and name (symbolp name)
                                (= (logand (%sym-flags name) 3) 1)))
                         (%eval-simple-p (cadr tail)))
              (return nil))))
         (otherwise
          (and (or (eq op 'progn)
                   (and op (symbolp op) (functionp (%sym-fn op))
                        (not (special-operator-p op))))
               (do ((tail args (cdr tail)))
                   ((null tail) t)
                 (unless (and (consp tail) (%eval-simple-p (car tail)))
                   (return nil))))))))))

(defun %eval-simple (form)
  (cond
    ((symbolp form) (symbol-value form))
    ((atom form) form)
    (t
     (let ((op (car form)) (args (cdr form)))
       (case op
         (quote (car args))
         (function (fdefinition (car args)))
         (if (if (%eval-simple (first args))
                 (%eval-simple (second args))
                 (%eval-simple (third args))))
         (progv (progv (%eval-simple (first args)) (%eval-simple (second args))
                  (%eval-simple (cons 'progn (cddr args)))))
         (setq
          (do ((tail args (cddr tail)) (result nil))
              ((null tail) result)
            (setq result (%eval-simple (cadr tail)))
            (setf (symbol-value (car tail)) result)))
         (progn
          (do ((tail args (cdr tail)))
              ((null tail) nil)
            (when (null (cdr tail)) (return (%eval-simple (car tail))))
            (%eval-simple (car tail))))
         (otherwise
          (let ((values (mapcar #'%eval-simple args)))
            (%apply-list (%coerce-fn op) values))))))))

(defun %plain-binding-name-p (name)
  (and name (symbolp name) (not (constantp name))
       (not (member name lambda-list-keywords))))

(defun eval (form)
  (cond
    ((null *jit-eval-hook*) (%interp-eval form (%make-env)))
    ;; Top-level forms can change how later forms are expanded.
    ((and (consp form) (eq (car form) 'progn))
     (do ((tail (cdr form) (cdr tail)))
         ((null tail) nil)
       (when (null (cdr tail)) (return (eval (car tail))))
       (eval (car tail))))
    ((%eval-simple-p form) (%eval-simple form))
    (t (funcall *jit-eval-hook* form))))

(defun compile (name &optional definition)
  (let* ((def (or definition (when name (fdefinition name))))
         (fn (cond ((functionp def) def)
                   ((and (consp def) (eq (car def) 'lambda))
                    (if *jit-compile-hook*
                        (funcall *jit-compile-hook* name def)
                        (%interp-make-closure (second def) (cddr def) (%make-env) name)))
                   (t (error "COMPILE: invalid definition ~S" def)))))
    (when (and name definition)
      (if (and (symbolp name) (macro-function name))
          (setf (macro-function name) fn)
          (setf (fdefinition name) fn)))
    (values (or name fn) nil nil)))

(defconstant +fasl-pathname-type+ "cfasl3")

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
  "Check if PATH starts with the 8-byte COLFASL3 magic header."
  (let ((magic #(67 79 76 70 65 83 76 51))) ; "COLFASL3"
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
        ((member (pathname-type found) (list +fasl-pathname-type+ "cfasl" "cfasl2") :test #'equal) (error 'file-error :pathname found))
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

(defun y-or-n-p (&optional control &rest args)
  (tagbody
   lp
     (when control
       (fresh-line *query-io*)
       (apply #'format *query-io* control args)
       (write-string " (y or n) " *query-io*)
       (finish-output *query-io*))
     (let ((line (read-line *query-io* nil "")))
       (let ((trimmed (string-trim '(#\Space #\Tab #\Return #\Newline) line)))
         (when (> (length trimmed) 0)
           (let ((c (char-upcase (char trimmed 0))))
             (when (char= c #\Y) (return-from y-or-n-p t))
             (when (char= c #\N) (return-from y-or-n-p nil)))))
       (format *query-io* "~&Please answer y or n.~%")
       (go lp))))

(defun yes-or-no-p (&optional control &rest args)
  (tagbody
   lp
     (when control
       (fresh-line *query-io*)
       (apply #'format *query-io* control args)
       (write-string " (yes or no) " *query-io*)
       (finish-output *query-io*))
     (let ((line (read-line *query-io* nil "")))
       (let ((trimmed (string-trim '(#\Space #\Tab #\Return #\Newline) line)))
         (when (string-equal trimmed "yes") (return-from yes-or-no-p t))
         (when (string-equal trimmed "no") (return-from yes-or-no-p nil)))
       (format *query-io* "~&Please answer yes or no.~%")
       (go lp))))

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
    (if package
        (let* ((p (%pkg-designator package))
               (ext (%obj-ref p 3))
               (int (%obj-ref p 2))
               (uses (%obj-ref p 4))
               (multi-use (and uses (cdr uses)))
               (seen nil))
          (maphash (lambda (k v)
                     (when (%apropos-name-match-p target tlen twt k)
                       (push v res)))
                   ext)
          (maphash (lambda (k v)
                     (when (%apropos-name-match-p target tlen twt k)
                       (push v res)))
                   int)
          (let ((has-ext (not (eq (%obj-ref ext 1) 0)))
                (has-int (not (eq (%obj-ref int 1) 0))))
            (dolist (up uses)
              (maphash (lambda (k v)
                         (when (%apropos-name-match-p target tlen twt k)
                           (unless (or (and has-ext (nth-value 1 (col::%gethash3 k ext nil)))
                                       (and has-int (nth-value 1 (col::%gethash3 k int nil))))
                             (if multi-use
                                 (progn
                                   (unless seen (setq seen (make-hash-table :test 'eq)))
                                   (unless (gethash v seen)
                                     (setf (gethash v seen) t)
                                     (push v res)))
                                 (push v res)))))
                       (%obj-ref up 3)))))
        (let ((seen nil))
          (dolist (p *all-packages*)
            (maphash (lambda (k v)
                       (when (%apropos-name-match-p target tlen twt k)
                         (unless seen (setq seen (make-hash-table :test 'eq)))
                         (unless (gethash v seen)
                           (setf (gethash v seen) t)
                           (push v res))))
                     (%obj-ref p 3))
            (maphash (lambda (k v)
                       (when (%apropos-name-match-p target tlen twt k)
                         (unless seen (setq seen (make-hash-table :test 'eq)))
                         (unless (gethash v seen)
                           (setf (gethash v seen) t)
                           (push v res))))
                     (%obj-ref p 2)))))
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
