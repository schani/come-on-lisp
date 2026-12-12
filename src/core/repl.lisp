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
                         (push (cons sym val) dyn-bindings)
                         (push (cons sym (cons val nil)) vars))))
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
         (if cell
             (return-from %interp-eval (cadr cell))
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
                     (push ev dyns)
                     (push (cons (car ev) (cons (cdr ev) nil)) vars)))
               (%interp-eval-with-dyn-bindings
                (nreverse dyns)
                (lambda () (%interp-progn forms (%env-copy env :vars vars)))))))))

      (let*
       (let ((bindings (first args))
             (body (cdr args)))
         (multiple-value-bind (decls doc forms) (%split-decls body)
           (declare (ignore doc))
           (let ((decl-sp (%interp-extract-special-decls decls)))
             (labels ((step (rem cur-env)
                        (if (null rem)
                            (%interp-progn forms cur-env)
                            (let* ((b (car rem))
                                   (v (if (consp b) (first b) b))
                                   (init (if (consp b) (second b) nil))
                                   (val (%interp-eval init cur-env)))
                              (if (or (%interp-special-p v) (member v decl-sp :test #'eq))
                                  (%interp-eval-with-dyn-bindings
                                   (list (cons v val))
                                   (lambda () (step (cdr rem) cur-env)))
                                  (step (cdr rem)
                                        (%env-copy cur-env
                                                   :vars (cons (cons v (cons val nil))
                                                               (%env-vars cur-env)))))))))
               (step bindings env))))))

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
                      (if cell
                          (let ((val (%interp-eval val-form env)))
                            (rplaca (cdr cell) val)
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
              (tag (cons 'block bname))
              (new-env (%env-copy env :blocks (cons (cons bname tag) (%env-blocks env)))))
         (values-list (catch tag (multiple-value-list (%interp-progn body new-env))))))

      (return-from
       (let* ((bname (first args))
              (entry (assoc bname (%env-blocks env) :test #'eq)))
         (unless entry (error "RETURN-FROM: unknown block ~S" bname))
         (throw (cdr entry)
           (if (cdr args)
               (multiple-value-list (%interp-eval (second args) env))
               (list nil)))))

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
         (declare (ignore decls doc))
         (%interp-progn forms env)))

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
