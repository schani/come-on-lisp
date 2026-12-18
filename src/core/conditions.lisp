;;;; Come On Lisp — Complete ANSI Condition & Restart System
;;;; DEFINE-CONDITION, MAKE-CONDITION, SIGNAL, ERROR, CERROR, WARN,
;;;; HANDLER-BIND, HANDLER-CASE, IGNORE-ERRORS, RESTART-BIND, RESTART-CASE,
;;;; INVOKE-RESTART, FIND-RESTART, COMPUTE-RESTARTS & Full Standard Hierarchy

(in-package #:cl-user)

;;; ============================================================================
;;; Dynamic Handler & Restart Stacks
;;; ============================================================================

(defvar *%handler-clusters* nil) ; clusters of (test . handler) entries
(defvar *%restart-clusters* nil) ; list of lists of restarts
(defvar *break-on-signals* nil)
(defvar *debugger-hook* nil)

(defmacro %allocate-restart (name fn report-fn interactive-fn test-fn)
  (let ((obj (gensym "RESTART")))
    `(let ((,obj (%alloc-instance *class-restart* 5)))
       (%inst-set ,obj 0 ,name)
       (%inst-set ,obj 1 ,fn)
       (%inst-set ,obj 2 ,report-fn)
       (%inst-set ,obj 3 ,interactive-fn)
       (%inst-set ,obj 4 ,test-fn)
       ,obj)))

(defun %make-restart (name fn report-fn interactive-fn test-fn)
  (%allocate-restart name fn report-fn interactive-fn test-fn))

(defun restartp (object)
  (and (%instancep object) (eq (%inst-layout object) *class-restart*)))

(defun restart-name (restart)
  (if (restartp restart) (%inst-ref restart 0)
      (%type-error restart 'restart)))

(defmethod print-object ((restart restart) stream)
  (let ((report (%inst-ref restart 2)))
    (if (and report (not *print-escape*))
        (funcall report stream)
        (print-unreadable-object (restart stream :type t :identity t)
          (princ (restart-name restart) stream))))
  restart)

;;; ============================================================================
;;; Condition Base Class & DEFINE-CONDITION (Built directly on CLOS!)
;;; ============================================================================

(defvar *condition-reports* (make-hash-table :test 'eq))

(defclass condition () ())

(defmethod print-object ((c condition) stream)
  (if (or *print-escape* *print-readably*)
      (print-unreadable-object (c stream)
        (write-string (symbol-name (class-name (class-of c))) stream))
      (let ((rep (some (lambda (cls) (gethash (class-name cls) *condition-reports*))
                       (%cls-cpl (class-of c)))))
        (if rep
            (funcall rep c stream)
            (progn
              (write-string "Condition " stream)
              (write-string (symbol-name (class-name (class-of c))) stream)))))
  c)

(defmacro define-condition (name parent-types slot-specs &rest options)
  (let ((parents (or parent-types '(condition)))
        (class-opts nil)
        (report-opt nil))
    (dolist (opt options)
      (cond
        ((eq (car opt) :report) (setq report-opt (second opt)))
        ((eq (car opt) :default-initargs) (push opt class-opts))))
    `(progn
       (defclass ,name ,parents ,slot-specs ,@(nreverse class-opts))
       ,@(when report-opt
           (let ((rfn (cond
                        ((stringp report-opt)
                         `(lambda (%c %s) (declare (ignore %c)) (write-string ,report-opt %s)))
                        ((symbolp report-opt) `',report-opt)
                        (t report-opt))))
             `((setf (gethash ',name *condition-reports*) ,rfn))))
       ',name)))

(defun make-condition (type &rest slot-initializations)
  (when (consp type)
    (labels ((matching-class (class)
               (if (subtypep (class-name class) type)
                   class
                   (some #'matching-class (col-mop::class-direct-subclasses class)))))
      (let ((class (or (matching-class (find-class 'condition))
                       (and (eq (car type) 'and)
                            (cdr type)
                            (every (lambda (name)
                                     (and (symbolp name) (find-class name nil)
                                          (subtypep name 'condition)))
                                   (cdr type))
                            (col-mop::ensure-class (gensym "CONDITION-")
                              :direct-superclasses
                              (remove-if (lambda (parent)
                                           (some (lambda (other)
                                                   (and (not (eq parent other))
                                                        (subtypep other parent)))
                                                 (cdr type)))
                                         (remove-duplicates (cdr type))))))))
        (when class (return-from make-condition (apply #'make-instance class slot-initializations))))))
  (let ((class (if (symbolp type) (find-class type nil) type)))
    (unless (and (%clos-class-p class) (%clos-subclassp class (find-class 'condition)))
      (%type-error type '(or symbol class)))
    (apply #'make-instance class slot-initializations)))

;;; ============================================================================
;;; Full Standard ANSI Condition Hierarchy
;;; ============================================================================

(define-condition warning (condition) ())
(define-condition style-warning (warning) ())
(define-condition serious-condition (condition) ())
(define-condition error (serious-condition) ())
(define-condition storage-condition (serious-condition) ())

(define-condition simple-condition (condition)
  ((format-control   :initarg :format-control   :initform nil :reader simple-condition-format-control)
   (format-arguments :initarg :format-arguments :initform nil :reader simple-condition-format-arguments))
  (:report (lambda (c s)
             (let ((ctrl (simple-condition-format-control c)))
               (if ctrl
                   (%format s ctrl (simple-condition-format-arguments c) nil)
                   (write-string "Simple condition" s))))))

(define-condition simple-warning (simple-condition warning) ())
(define-condition simple-error (simple-condition error) ())

(define-condition program-error (error) ())
(define-condition simple-program-error (simple-condition program-error) ())
(define-condition control-error (error) ())
(define-condition simple-control-error (simple-condition control-error) ())
(define-condition parse-error (error) ())

(define-condition type-error (error)
  ((datum         :initarg :datum         :initform nil :reader type-error-datum)
   (expected-type :initarg :expected-type :initform nil :reader type-error-expected-type))
  (:report (lambda (c s)
             (let ((*print-circle* t))
               (format s "The value ~S is not of type ~S."
                       (type-error-datum c) (type-error-expected-type c))))))

(define-condition simple-type-error (simple-condition type-error) ())

(define-condition cell-error (error)
  ((name :initarg :name :initform nil :reader cell-error-name)))
(define-condition unbound-variable (cell-error) ()
  (:report (lambda (c s) (format s "The variable ~S is unbound." (cell-error-name c)))))
(define-condition undefined-function (cell-error) ()
  (:report (lambda (c s) (format s "The function ~S is undefined." (cell-error-name c)))))
(define-condition unbound-slot (cell-error)
  ((instance :initarg :instance :initform nil :reader unbound-slot-instance)))

(define-condition arithmetic-error (error)
  ((operation :initarg :operation :initform nil :reader arithmetic-error-operation)
   (operands  :initarg :operands  :initform nil :reader arithmetic-error-operands)))
(define-condition division-by-zero (arithmetic-error) ()
  (:report (lambda (c s) (declare (ignore c)) (write-string "Division by zero." s))))
(define-condition floating-point-overflow (arithmetic-error) ())
(define-condition floating-point-underflow (arithmetic-error) ())
(define-condition floating-point-inexact (arithmetic-error) ())
(define-condition floating-point-invalid-operation (arithmetic-error) ())

(define-condition stream-error (error)
  ((stream :initarg :stream :initform nil :reader stream-error-stream)))
(define-condition col::stream-decoding-error (stream-error) ()
  (:report (lambda (c s) (format s "Invalid UTF-8 on stream ~S." (stream-error-stream c)))))
(define-condition end-of-file (stream-error) ()
  (:report (lambda (c s) (format s "End of file on stream ~S." (stream-error-stream c)))))
(define-condition reader-error (parse-error stream-error) ())

(define-condition file-error (error)
  ((pathname :initarg :pathname :initform nil :reader file-error-pathname))
  (:report (lambda (c s) (format s "File error on ~S." (file-error-pathname c)))))

(define-condition package-error (error)
  ((package :initarg :package :initform nil :reader package-error-package)))

(define-condition print-not-readable (error)
  ((object :initarg :object :initform nil :reader print-not-readable-object))
  (:report (lambda (c s) (format s "Object ~S cannot be printed readably." (print-not-readable-object c)))))

(defun invalid-method-error (method format-control &rest format-arguments)
  (error "Invalid method ~S: ~?" method format-control format-arguments))

(defun method-combination-error (format-control &rest format-arguments)
  (error "Method combination error: ~?" format-control format-arguments))

;;; ============================================================================
;;; Coercing Datums & SIGNAL / ERROR / CERROR / WARN / BREAK / INVOKE-DEBUGGER
;;; ============================================================================

(defvar *simple-condition-constructors* (make-hash-table :test 'eq))
(defvar *warning-type-cache* (list nil))

(defun %make-format-condition (type control arguments)
  ;; The constructor plan guards the applicable allocation and initialization methods.
  (let* ((site (or (gethash type *simple-condition-constructors*)
                   (setf (gethash type *simple-condition-constructors*) (list nil))))
         (plan (%literal-constructor site type '(:format-control :format-arguments))))
    (or (and plan (%try-standard-constructor (%svref plan 1)
                      (list :format-control control :format-arguments arguments)))
        (make-condition type :format-control control :format-arguments arguments))))

(defun %coerce-condition (default-type datum args)
  (cond
    ((stringp datum)
     (%make-format-condition default-type datum args))
    ((typep datum 'condition)
     (when args (%type-error args 'null))
     datum)
    ((functionp datum)
     (%make-format-condition default-type datum args))
    ((symbolp datum)
     (apply #'make-condition datum args))
    (t (%type-error datum '(or condition string function symbol)))))

(defun %signal-condition (cond-obj)
  (let ((clusters *%handler-clusters*))
    (when (and *break-on-signals* (typep cond-obj *break-on-signals*))
      (break "Condition ~S matches *BREAK-ON-SIGNALS* (~S)." cond-obj *break-on-signals*))
    (tagbody
     lp
       (when (null clusters) (return-from %signal-condition nil))
       (let ((cluster (car clusters))
             (rest (cdr clusters)))
         (if (and cluster (functionp (car cluster)))
             (when (funcall (car cluster) cond-obj)
               (let ((*%handler-clusters* rest))
                 (funcall (cdr cluster) cond-obj)))
             (dolist (entry cluster)
               (when (if (functionp (car entry))
                         (funcall (car entry) cond-obj)
                         (typep cond-obj (car entry)))
                 (let ((handler (cdr entry)))
                   (cond ((null handler) (throw clusters cond-obj))
                         ((%fixnump handler) (throw clusters (cons handler cond-obj)))
                         (t (let ((*%handler-clusters* rest))
                              (funcall handler cond-obj))))))))
         (setq clusters rest)
         (go lp)))))

(defun signal (datum &rest args)
  (%signal-condition (%coerce-condition 'simple-condition datum args)))

(defun %default-debugger (cond-obj)
  (when *debugger-hook*
    (let ((hook *debugger-hook*)
          (*debugger-hook* nil))
      (funcall hook cond-obj hook)))
  (format *error-output* "~&Unhandled ~S: ~A~%" (class-name (class-of cond-obj)) cond-obj)
  (finish-output *error-output*)
  (let ((ab (find-restart 'abort cond-obj)))
    (when ab (invoke-restart ab)))
  (%rt-call 57 1)) ; exit(1)

(defun invoke-debugger (condition)
  (%default-debugger condition))

(defun break (&optional (format-control "Break") &rest format-arguments)
  (restart-case
      (let ((*debugger-hook* nil))
        (invoke-debugger
         (make-condition 'simple-condition
                         :format-control format-control
                         :format-arguments format-arguments)))
    (continue ()
      :report "Return from BREAK."
      nil)))

(defun %error-condition (condition)
  (%signal-condition condition)
  (invoke-debugger condition))

(defun error (datum &rest args)
  (%error-condition (%coerce-condition 'simple-error datum args)))

;; Upgrade boot.lisp's early error hook!
(setq *error-hook* (lambda (datum &rest args) (apply #'error datum args)))

;;; ============================================================================
;;; HANDLER-BIND, HANDLER-CASE, IGNORE-ERRORS
;;; ============================================================================

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %handler-expr-closed-p (form param env)
    (cond
      ((or (null form) (eq form t) (keywordp form) (numberp form)
           (stringp form) (characterp form) (eq form param))
       t)
      ((symbolp form) nil)
      ((consp form)
       (let ((op (car form)))
         (cond
           ((eq op 'quote) t)
           ((member op '(progn values if when unless cond and or not) :test #'eq)
            (if (eq op 'cond)
                (every (lambda (cl)
                         (and (consp cl)
                              (every (lambda (x) (%handler-expr-closed-p x param env)) cl)))
                       (cdr form))
                (every (lambda (x) (%handler-expr-closed-p x param env)) (cdr form))))
           ((and (symbolp op)
                 (member op '(continue muffle-warning abort use-value store-value
                              invoke-restart find-restart signal error warn
                              null eq eql equal typep list cons car cdr)
                         :test #'eq)
                 (not (and (consp env) (eq (car env) :%col-env)
                           (or (member op (second env) :test #'eq)
                               (assoc op (caddr env) :test #'eq)))))
            (every (lambda (x) (%handler-expr-closed-p x param env)) (cdr form)))
           (t nil))))
      (t nil)))

  (defun %closed-handler-lambda-p (form env)
    (let ((lam (if (and (consp form) (eq (car form) 'function)
                        (consp (cdr form)) (null (cddr form)))
                   (cadr form)
                   form)))
      (when (and (consp lam) (eq (car lam) 'lambda) (consp (cdr lam))
                 (consp (cadr lam)) (null (cdadr lam)))
        (let ((param (caadr lam)))
          (when (and (symbolp param) (not (keywordp param))
                     (not (member param lambda-list-keywords :test #'eq)))
            (let ((body (cddr lam)))
              (loop while (and (consp body) (consp (car body)) (eq (caar body) 'declare))
                    do (setq body (cdr body)))
              (every (lambda (f) (%handler-expr-closed-p f param env)) body)))))))

  (defun %simple-required-ll-p (ll)
    (and (listp ll)
         (let ((seen nil))
           (every (lambda (v)
                    (and (symbolp v) (not (null v)) (not (eq v t)) (not (keywordp v))
                         (not (member v lambda-list-keywords :test #'eq))
                         (not (member v seen :test #'eq))
                         (progn (push v seen) t)))
                  ll)))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %cl-standard-fn-ref-p (h env)
    (and (consp h) (eq (car h) 'function) (consp (cdr h)) (null (cddr h))
         (symbolp (second h))
         (eq (symbol-package (second h)) (find-package "CL"))
         (fboundp (second h))
         (not (and (consp env) (eq (car env) :%col-env)
                   (or (member (second h) (second env) :test #'eq)
                       (assoc (second h) (caddr env) :test #'eq))))))

  (defun %handler-cluster-form (bindings env)
    (let ((all-closed (and bindings
                           (every (lambda (b)
                                    (or (%closed-handler-lambda-p (second b) env)
                                        (%cl-standard-fn-ref-p (second b) env)))
                                  bindings))))
      (if all-closed
          (let ((pairs (mapcar (lambda (b)
                                 `(cons (function (lambda (condition) (typep condition ',(first b))))
                                        ,(second b)))
                               bindings)))
            `(load-time-value ,(if (null (cdr pairs)) (car pairs) `(list ,@pairs))))
          (let ((entries
                  (mapcar (lambda (b)
                            (let ((test `(function (lambda (condition) (typep condition ',(first b)))))
                                  (handler (second b)))
                              (if (and (consp handler) (eq (car handler) 'function)
                                       (symbolp (second handler)))
                                  (let ((entry (gensym)) (fn (gensym)) (name (second handler)))
                                    `(let ((,entry (load-time-value
                                                    (cons ,test (when (fboundp ',name) (fdefinition ',name)))))
                                           (,fn ,handler))
                                       (if (eq ,fn (cdr ,entry)) ,entry (cons (car ,entry) ,fn))))
                                  `(cons (load-time-value ,test) ,handler))))
                          bindings)))
            (if (and entries (null (cdr entries))) (car entries) `(list ,@entries))))))

  (defun %handler-bindings-nontransferring-p (bindings env)
    (every (lambda (b)
             (and (consp b) (consp (cdr b)) (null (cddr b))
                  (let ((h (second b)))
                    (or (%closed-handler-lambda-p h env)
                        (%cl-standard-fn-ref-p h env)))))
           bindings)))

(defmacro handler-bind (bindings &body forms &environment env)
  ;; Coalesce nested handler-bind forms whose inner handler expressions cannot signal,
  ;; preserving left-to-right evaluation and separate clusters in *%handler-clusters*.
  (let ((clusters (list (%handler-cluster-form bindings env)))
        (body forms))
    (loop while (and (consp body) (null (cdr body))
                     (consp (car body)) (eq (caar body) 'handler-bind)
                     (consp (cdar body))
                     (%handler-bindings-nontransferring-p (cadar body) env))
          do (push (%handler-cluster-form (cadar body) env) clusters)
             (setq body (cddar body)))
    (let ((ordered (nreverse clusters)))
      (if (null (cdr ordered))
          `(let ((*%handler-clusters* (cons ,(car ordered) *%handler-clusters*)))
             ,@body)
          (let* ((vars (mapcar (lambda (c) (declare (ignore c)) (gensym "HC-")) ordered))
                 (expr '*%handler-clusters*))
            (dolist (v vars)
              (setq expr `(cons ,v ,expr)))
            `(let* ,(mapcar #'list vars ordered)
               (let ((*%handler-clusters* ,expr))
                 ,@body)))))))

(defmacro handler-case (form &rest cases &environment env)
  (let* ((no-err (find :no-error cases :key #'car))
         (clauses (remove :no-error cases :key #'car))
         (single (null (cdr clauses)))
         (cluster (gensym "CLUSTER-"))
         (result (gensym "RESULT-"))
         (done (gensym "DONE-"))
         (entries nil)
         (dispatch nil))
    (loop for (type vars . body) in clauses for i from 0 do
      (push `(cons (lambda (condition) (typep condition ',type)) ,(unless single i)) entries)
      (push (if vars
                `(let ((,(car vars) ,(if single result `(cdr ,result)))) ,@body)
                `(locally ,@body))
            dispatch))
    (let* ((protected (if clauses `(let ((*%handler-clusters* ,cluster)) ,form) form))
           (exact-mv-p (and no-err
                            (%simple-required-ll-p (second no-err))
                            (consp form) (eq (car form) 'values)
                            (= (length (cdr form)) (length (second no-err)))
                            (not (and (consp env) (eq (car env) :%col-env)
                                      (or (member 'values (second env) :test #'eq)
                                          (assoc 'values (caddr env) :test #'eq))))))
           (normal (cond
                     (exact-mv-p
                      `(multiple-value-bind ,(second no-err) ,protected ,@(cddr no-err)))
                     (no-err
                      `(multiple-value-call (lambda ,(second no-err) ,@(cddr no-err)) ,protected))
                     (t protected))))
      (if clauses
          `(block ,done
             (let* ((,cluster (cons (load-time-value (list ,@(nreverse entries)))
                                    *%handler-clusters*))
                    (,result (catch ,cluster (return-from ,done ,normal))))
               ,(if single (car dispatch)
                    `(case (car ,result)
                       ,@(loop for branch in (nreverse dispatch) for i from 0
                               collect `(,i ,branch))))))
          normal))))

(defmacro ignore-errors (&body forms)
  `(handler-case (progn ,@forms)
     (error (c) (values nil c))))

;;; ============================================================================
;;; RESTART-BIND, RESTART-CASE, INVOKE-RESTART, FIND-RESTART, COMPUTE-RESTARTS
;;; ============================================================================

(defvar *%condition-restart-assocs* nil) ; list of (condition . restarts-list)

(defun %restart-applicable-p (r condition)
  (declare (optimize (speed 3) (safety 0)))
  (let ((tfn (%inst-ref r 4)))
    (when (and tfn (not (funcall tfn condition)))
      (return-from %restart-applicable-p nil)))
  (when (null condition)
    (return-from %restart-applicable-p t))
  ;; If restart R is explicitly associated with any condition(s), it only applies to those!
  (let ((associated-anywhere nil))
    (dolist (pair *%condition-restart-assocs*)
      (let ((rs (cdr pair)))
        (when (if (and (consp rs) (null (cdr rs)))
                  (eq r (car rs))
                  (member r rs :test #'eq))
          (when (eq (car pair) condition)
            (return-from %restart-applicable-p t))
          (setq associated-anywhere t))))
    (not associated-anywhere)))

(defun compute-restarts (&optional condition)
  (let ((res nil))
    (dolist (cluster *%restart-clusters*)
      (dolist (r cluster)
        (when (%restart-applicable-p r condition)
          (push r res))))
    (nreverse res)))

(defun find-restart (identifier &optional condition)
  (declare (optimize (speed 3) (safety 1)))
  (cond
    ((restartp identifier)
     (dolist (cluster *%restart-clusters* nil)
       (dolist (r cluster)
         (when (eq r identifier)
           (return-from find-restart
             (if (%restart-applicable-p r condition) identifier nil))))))
    ((and identifier (symbolp identifier))
     (let* ((assocs *%condition-restart-assocs*)
            (top-assoc (and condition assocs (car assocs)))
            (top-cluster (and top-assoc (eq (car top-assoc) condition) (cdr top-assoc))))
       (dolist (cluster *%restart-clusters* nil)
         (dolist (r cluster)
           (when (and (eq (%inst-ref r 0) identifier)
                      (or (and (null (%inst-ref r 4))
                               (or (null condition)
                                   (null assocs)
                                   (eq cluster top-cluster)))
                          (%restart-applicable-p r condition)))
             (return-from find-restart r))))))
    (t (%type-error identifier '(or (and symbol (not null)) restart)))))

(defun %active-restart (designator)
  (if (restartp designator)
      (dolist (cluster *%restart-clusters*)
        (when (member designator cluster :test #'eq)
          (return designator)))
      (find-restart designator)))

(defun %restart-function (restart)
  (let ((r (%active-restart restart)))
    (unless r
      (error 'simple-control-error :format-control "Restart ~S is not active."
             :format-arguments (list restart)))
    (%inst-ref r 1)))

(defun invoke-restart (restart &rest values)
  (apply (%restart-function restart) values))

(setf (compiler-macro-function 'invoke-restart)
      (lambda (form env)
        (declare (ignore env))
        (if (cdr form)
            (let ((vars (mapcar (lambda (x) (declare (ignore x)) (gensym)) (cdr form))))
              `(let ,(mapcar #'list vars (cdr form))
                 (funcall (%restart-function ,(car vars)) ,@(cdr vars))))
            form)))

(defun invoke-restart-interactively (restart)
  (let ((r (%active-restart restart)))
    (unless r
      (error 'simple-control-error :format-control "Restart ~S is not active."
             :format-arguments (list restart)))
    (let* ((ifn (%inst-ref r 3))
           (args (when ifn (funcall ifn))))
      (apply (%inst-ref r 1) args))))

(defmacro restart-bind (bindings &body forms)
  (let ((rforms nil))
    (dolist (b bindings)
      (let* ((name (first b))
             (fn (second b))
             (opts (cddr b))
             (rep (getf opts :report-function))
             (inter (getf opts :interactive-function))
             (test (getf opts :test-function)))
        (push `(%allocate-restart ',name ,fn ,rep ,inter ,test) rforms)))
    `(let ((*%restart-clusters* (cons (list ,@(nreverse rforms)) *%restart-clusters*)))
       ,@forms)))

(defun %restart-case-signal (op continue-format datum &rest args)
  (let* ((condition (%coerce-condition (case op
                                         (warn 'simple-warning)
                                         (signal 'simple-condition)
                                         (otherwise 'simple-error))
                                       datum args))
         (*%condition-restart-assocs*
           (cons (cons condition (car *%restart-clusters*)) *%condition-restart-assocs*)))
    (case op
      (cerror (%cerror-with-condition continue-format args condition))
      (signal (%signal-condition condition))
      (error (%error-condition condition))
      (otherwise (funcall op condition)))))

(defmacro restart-case (expr &rest clauses &environment env)
  (let* ((expanded (if (fboundp '%symbol-macro-expansion) (macroexpand expr env) expr))
         (op (and (consp expanded) (car expanded)))
         (protected
           (cond
             ((eq op 'cerror) `(%restart-case-signal 'cerror ,@(cdr expanded)))
             ((and (member op '(error signal)) (consp (second expanded))
                   (eq (car (second expanded)) 'quote) (symbolp (second (second expanded))))
              (let ((condition (gensym)))
                `(let* ((,condition (make-condition ,@(cdr expanded)))
                        (*%condition-restart-assocs*
                          (cons (cons ,condition (car *%restart-clusters*)) *%condition-restart-assocs*)))
                   (,(if (eq op 'error) '%error-condition '%signal-condition) ,condition))))
             ((member op '(error signal warn)) `(%restart-case-signal ',op nil ,@(cdr expanded)))
             (t expanded)))
         (blk (gensym "RCBLK-"))
        (ctag (gensym "RCTAG-"))
        (res (gensym "RCRES-"))
        (bind-specs nil)
        (dispatch-clauses nil)
        (idx 0))
    (dolist (c clauses)
      (let* ((rname (first c))
             (ll (second c))
             (rest (cddr c))
             (rep nil)
             (inter nil)
             (test nil)
             (my-idx idx))
        (setq idx (+ idx 1))
        ;; Parse keyword options before body
        (tagbody
         olp
           (when (and rest (member (car rest) '(:report :interactive :test)))
             (let ((k (car rest)) (v (cadr rest)))
               (case k
                 (:report (setq rep (if (stringp v)
                                        `(lambda (%s) (write-string ,v %s))
                                        (if (symbolp v) `#',v v))))
                 (:interactive (setq inter (if (symbolp v) `#',v v)))
                 (:test (setq test (if (symbolp v) `#',v v)))))
             (setq rest (cddr rest))
             (go olp)))
        (when (and (null (cdr clauses)) (listp ll)
                   (every (lambda (v) (and (symbolp v) (not (member v lambda-list-keywords)))) ll)
                   (<= (length ll) 1))
          (let ((args (if ll (list (gensym)) nil)))
            (return-from restart-case
              `(block ,blk
                 (let* ((,ctag (cons nil nil))
                        (,res (catch ,ctag
                                (return-from ,blk
                                  (restart-bind
                                      ((,rname (lambda ,args (throw ,ctag ,(first args)))
                                        ,@(when rep `(:report-function ,rep))
                                        ,@(when inter `(:interactive-function ,inter))
                                        ,@(when test `(:test-function ,test))))
                                    ,protected)))))
                   ,(if ll `(let ((,(first ll) ,res)) ,@rest) `(locally ,@rest)))))))
        (push `(,rname (lambda (&rest %ra) (throw ,ctag (cons ,my-idx %ra)))
                       ,@(when rep `(:report-function ,rep))
                       ,@(when inter `(:interactive-function ,inter))
                       ,@(when test `(:test-function ,test)))
              bind-specs)
        (push `(,my-idx (apply (lambda ,ll ,@rest) (cdr ,res))) dispatch-clauses)))
    `(block ,blk
       (let* ((,ctag (cons nil nil))
              (,res (catch ,ctag
                      (return-from ,blk
                        (restart-bind ,(nreverse bind-specs)
                          ,protected)))))
         (case (car ,res)
           ,@(nreverse dispatch-clauses))))))

(defun %ccase-type-error (datum expected-type)
  (restart-case
      (error 'type-error :datum datum :expected-type expected-type)
    (store-value (new-value)
      :report "Supply a new value."
      :interactive (lambda () (list (eval (read))))
      new-value)))

(defmacro with-simple-restart ((name format-control &rest format-args) &body forms)
  (let ((exit (gensym "RESTART"))
        (tag (gensym "RTAG"))
        (stream (gensym "STREAM")))
    (let ((rep (if (and (null format-args) (stringp format-control)
                        (not (position #\~ format-control)))
                   `(load-time-value (lambda (,stream) (write-string ,format-control ,stream)))
                   `(lambda (,stream) (format ,stream ,format-control ,@format-args)))))
      `(block ,exit
         (let ((,tag (cons nil nil)))
           (catch ,tag
             (return-from ,exit
               (restart-bind ((,name (lambda () (throw ,tag nil))
                                     :report-function ,rep))
                 ,@forms)))
           (values nil t))))))

(defmacro with-condition-restarts (condition-form restarts-form &body body)
  `(let ((*%condition-restart-assocs*
           (cons (cons ,condition-form ,restarts-form) *%condition-restart-assocs*)))
     ,@body))

(defun %cerror-with-condition (continue-fmt args cond-obj)
  (restart-case
      (with-condition-restarts cond-obj (car *%restart-clusters*)
        (error cond-obj))
    (continue ()
      :report (lambda (s) (apply #'format s continue-fmt args))
      nil)))

(defun cerror (continue-fmt datum &rest args)
  (%cerror-with-condition continue-fmt args (%coerce-condition 'simple-error datum args)))

(defun %report-muffle-warning (s)
  (write-string "Muffle warning" s))

(defun %warn-condition (cond-obj)
  (block %muffle
    (let* ((r (%allocate-restart 'muffle-warning
                                 (lambda () (return-from %muffle nil))
                                 #'%report-muffle-warning nil nil))
           (cluster (cons r nil))
           (*%restart-clusters* (cons cluster *%restart-clusters*))
           (*%condition-restart-assocs* (cons (cons cond-obj cluster) *%condition-restart-assocs*)))
      (%signal-condition cond-obj)
      (format *error-output* "~&WARNING: ~A~%" cond-obj)
      (finish-output *error-output*)))
  nil)

(defun %warn-checked-condition (condition)
  (unless (%cached-class-typep condition 'warning *warning-type-cache*)
    (%type-error condition 'warning))
  (%warn-condition condition))

(defun warn (datum &rest args)
  (let ((condition (%coerce-condition 'simple-warning datum args)))
    (unless (%cached-class-typep condition 'warning *warning-type-cache*)
      (%type-error condition 'warning))
    (%warn-condition condition)))

(defun %expand-format-condition (form env)
  (let ((entry (assoc (car form) '((make-condition nil nil)
                                   (error simple-error %error-condition)
                                   (warn simple-warning %warn-condition)
                                   (signal simple-condition %signal-condition)))))
    (cond
      ((and (second entry) (stringp (second form)))
       (%expand-literal-constructor
        `(make-instance ',(second entry) :format-control ,(second form)
                        :format-arguments (list ,@(cddr form)))
        env (third entry) (car form)))
      ((and entry (evenp (length (cddr form)))
            (loop for (key) on (cddr form) by #'cddr always (keywordp key))
            (let ((datum (second form)))
              (and (consp datum) (eq (car datum) 'if) (= (length datum) 4)
                   (every (lambda (arm) (and (consp arm) (eq (car arm) 'quote)
                                             (symbolp (second arm)) (second arm))) (cddr datum)))))
       (destructuring-bind (op test yes no) (second form)
         (declare (ignore op))
         (let ((choice (gensym)) (bindings nil) (args nil))
           (loop for (key value) on (cddr form) by #'cddr for v = (gensym)
                 do (push (list v value) bindings) (push key args) (push v args))
           (setq args (nreverse args))
           `(let ((,choice ,test) ,@(nreverse bindings))
              (if ,choice (,(car form) ,yes ,@args) (,(car form) ,no ,@args))))))
      (entry
       (let* ((constructor `(make-instance ,@(cdr form)))
              (op (if (eq (car form) 'warn) '%warn-checked-condition (third entry)))
              (expansion (%expand-literal-constructor constructor env op (car form))))
         (if (eq expansion constructor) form expansion)))
      (t form))))

(setf (compiler-macro-function 'make-condition) #'%expand-format-condition)
(setf (compiler-macro-function 'error) #'%expand-format-condition)
(setf (compiler-macro-function 'warn) #'%expand-format-condition)
(setf (compiler-macro-function 'signal) #'%expand-format-condition)

;; Standard restart invocation functions
(defun abort (&optional condition)
  (let ((r (find-restart 'abort condition)))
    (if r (funcall (%inst-ref r 1)) (error 'simple-control-error :format-control "No ABORT restart active."))))

(defun continue (&optional condition)
  (let ((r (find-restart 'continue condition)))
    (when r (funcall (%inst-ref r 1)))))

(defun muffle-warning (&optional condition)
  (let ((r (find-restart 'muffle-warning condition)))
    (if r (funcall (%inst-ref r 1)) (error 'simple-control-error :format-control "No MUFFLE-WARNING restart active."))))

(defun use-value (value &optional condition)
  (let ((r (find-restart 'use-value condition)))
    (when r (funcall (%inst-ref r 1) value))))

(defun store-value (value &optional condition)
  (let ((r (find-restart 'store-value condition)))
    (when r (funcall (%inst-ref r 1) value))))

;; ASSERT & CHECK-TYPE
(defun %assert-retry-simple (test-form)
  (restart-case
      (error "The assertion ~S failed." test-form)
    (continue ()
      :report "Retry the assertion.")))

(defun %assert-retry-datum (datum &rest args)
  (restart-case
      (apply #'error datum args)
    (continue ()
      :report "Retry the assertion.")))

(defun %check-type-error (val typespec)
  (restart-case
      (error 'type-error :datum val :expected-type typespec)
    (store-value (new-value)
      :report "Store a new value."
      :interactive (lambda () (list (eval (read *query-io*))))
      new-value)))

(defmacro assert (test-form &optional places datum &rest args &environment env)
  (let ((again (gensym "ASSERT-"))
        (value (gensym "VALUE-"))
        (place (gensym "PLACE-")))
    (if (null places)
        `(unless ,test-form
           (tagbody
            ,again
              ,(if datum
                   `(%assert-retry-datum ,datum ,@args)
                   `(%assert-retry-simple ',test-form))
              (unless ,test-form (go ,again))))
        `(unless ,test-form
           (tagbody
            ,again
              (restart-case
                  ,(if datum
                       `(error ,datum ,@args)
                       `(error "The assertion ~S failed." ',test-form))
                (continue ()
                  :report "Retry the assertion.")
                (store-value (,value &optional (,place ',(car places)))
                  :report "Store a new value and retry the assertion."
                  (cond
                    ,@(mapcar (lambda (p)
                                (multiple-value-bind (vars vals stores writer reader)
                                    (%col-get-setf-expansion p env)
                                  (declare (ignore reader))
                                  `((equal ,place ',p)
                                    (let* ,(mapcar #'list vars vals)
                                      (multiple-value-bind ,stores ,value ,writer)))))
                              places)
                    (t (%type-error ,place '(member ,@places))))))
              (unless ,test-form (go ,again)))))))

(defmacro check-type (place typespec &optional string &environment env)
  (declare (ignore string))
  (multiple-value-bind (vars vals stores writer reader)
      (%col-get-setf-expansion place env)
    (let ((val (gensym "CTV-"))
          (again (gensym "CHECK-")))
      (let ((body
              `(let ((,val ,reader))
                 (unless (typep ,val ',typespec)
                   (tagbody
                    ,again
                      (multiple-value-bind ,stores (%check-type-error ,val ',typespec)
                        ,writer)
                      (setq ,val ,reader)
                      (unless (typep ,val ',typespec) (go ,again)))))))
        (if vars
            `(let* ,(mapcar #'list vars vals) ,body)
            body)))))
