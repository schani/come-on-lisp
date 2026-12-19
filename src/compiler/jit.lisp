;;;; Come On Lisp — Native ARM64 Runtime JIT Compiler & Evaluator Hooks
;;;; Runs natively inside Come On Lisp (#+col); cleanly no-ops under host SBCL.

(in-package #:col-comp)

;;; Separate host JIT compile-time tables so self-hosting cold-core builds
;;; never collide with host runtime macros/specials/types!
(defvar *jit-macros* (make-hash-table :test 'eq))
(defvar *jit-specials* (make-hash-table :test 'eq))
(defvar *jit-constants* (make-hash-table :test 'eq))
(defvar *jit-ftypes* (make-hash-table :test 'eq))
(defvar *jit-notinline* (list nil))
(defvar *jit-struct-accessors* (make-hash-table :test 'eq))
(defvar *jit-struct-setters* (make-hash-table :test 'eq))
(defvar *jit-struct-constructors* (make-hash-table :test 'eq))
(defvar *jit-code-bytes* (make-hash-table :test 'eq :weakness :key))

#+col
(defun jit-materialize-code (unit)
  "Copy COMPILED-UNIT machine bytes into MAP_JIT and allocate a live WT_CODE object."
  (declare (optimize (speed 3)))
  (let* ((bytes (compiled-unit-bytes unit))
         (consts (compiled-unit-consts unit))
         (live (if (some #'compiled-unit-p consts)
                   (map 'simple-vector (lambda (el)
                                         (if (compiled-unit-p el) (jit-materialize-code el) el))
                        consts)
                   consts))
         (code (cl-user::%rt-jit-alloc-code bytes live (compiled-unit-debug-info unit))))
    (setf (gethash code *jit-code-bytes*) bytes)
    code))

#+col
(defun jit-materialize-func (unit)
  "Materialize a COMPILED-UNIT into an executable native ARM64 WT_FUNC."
  (let ((code (jit-materialize-code unit)))
    (cl-user::%alloc-func code (compiled-unit-name unit))))

#+col
(defvar *last-jit-template* nil)

#+col
(defstruct jit-template
  name args expression bindings speed safety debug unit slot)

#+col
(defun jit-template-literal-p (x)
  (or (and (atom x) (not (symbolp x))) (keywordp x) (eq x t) (null x)
      (and (consp x) (eq (car x) 'quote) (consp (cdr x)) (null (cddr x)))))

#+col
(defun jit-match-template (name ll forms)
  (declare (optimize (speed 3)))
  (let ((plan *last-jit-template*) (literals nil))
    (when (and plan (jit-template-unit plan) (eq *macroexpand-hook* #'funcall)
               (not *macrolet-definition-env*)
               (not *fasl-ltv-collector*) (eq name (jit-template-name plan))
               (equal ll (jit-template-args plan))
               (eql *compile-speed* (jit-template-speed plan))
               (eql *compile-safety* (jit-template-safety plan))
               (eql *compile-debug* (jit-template-debug plan))
               (consp forms) (null (cdr forms))
               (not (some (lambda (v) (or (constantp v) (cl-user::%interp-special-p v)))
                          (jit-template-bindings plan))))
      (labels ((match (pattern x)
                 (cond ((atom pattern) (eq pattern x))
                       ((and (eq (car pattern) 'cl-user::%svref) (consp (cdr pattern))
                             (equal (second pattern) '(load-time-value :jit-literals)))
                        (when (jit-template-literal-p x)
                          (push (if (consp x) (second x) x) literals)
                          t))
                       ((consp x) (and (match (car pattern) (car x))
                                       (match (cdr pattern) (cdr x)))))))
        (when (match (jit-template-expression plan) (car forms))
          (let ((unit (copy-compiled-unit (jit-template-unit plan)))
                (slot (jit-template-slot plan)))
            (when slot
              (let ((consts (copy-seq (compiled-unit-consts unit))))
                (setf (svref consts slot) (coerce (nreverse literals) 'simple-vector)
                      (compiled-unit-consts unit) consts)))
            unit))))))

#+col
(defun jit-prepare-template (name ll forms)
  ;; Specialize only small, closed expressions using ordinary CL functions.
  ;; After a second matching definition, share its instructions across pools.
  (declare (optimize (speed 3)))
  (unless (and (consp forms) (null (cdr forms)) (consp (car forms))
               (listp ll) (not *fasl-ltv-collector*) (eq *macroexpand-hook* #'funcall))
    (return-from jit-prepare-template nil))
  (let ((count 0) (nodes 0) (scope nil) (bindings nil))
    (labels ((bind (v)
               (unless (and (cl-user::%plain-binding-name-p v) (not (cl-user::%interp-special-p v)))
                 (return-from jit-prepare-template nil))
               (push v scope)
               (pushnew v bindings))
             (bind-list (items nested)
               ;; Initializers may refer to earlier parameters. Other expressions
               ;; must go through ordinary compilation on each call.
               (let ((mode nil))
                 (loop while (consp items) do
                   (when (> (incf nodes) 32) (return-from jit-prepare-template nil))
                   (let ((v (pop items)))
                     (cond ((member v lambda-list-keywords) (setf mode v))
                           ((and nested (not mode) (listp v)) (bind-list v t))
                           ((atom v) (bind v))
                           ((and (member mode '(&key &optional &aux))
                                 (consp (cdr v)) (null (cddr v))
                                 (or (member (second v) scope) (member (second v) '(nil t))
                                     (keywordp (second v))))
                            (bind (first v)))
                           (t (return-from jit-prepare-template nil)))))
                 (when items (bind items))))
             (walk (x)
               (when (> (incf nodes) 32) (return-from jit-prepare-template nil))
               (cond ((member x scope) x)
                     ((jit-template-literal-p x)
                      (prog1 `(cl-user::%svref (load-time-value :jit-literals) ,count) (incf count)))
                     ((and (consp x) (eq (car x) 'destructuring-bind) (consp (cddr x)))
                      (let ((outer scope) (input (walk (third x))))
                        (bind-list (second x) t)
                        (prog1 (list* 'destructuring-bind (copy-tree (second x)) input
                                      (mapcar #'walk (cdddr x)))
                          (setf scope outer))))
                     ((and (consp x) (eq (car x) 'block) (consp (cdr x)) (symbolp (second x)))
                      (list* 'block (second x) (mapcar #'walk (cddr x))))
                     ((and (consp x) (symbolp (car x))
                           (eq (symbol-package (car x)) (find-package :cl))
                           (or (eq (car x) 'if)
                               (and (fboundp (car x)) (not (macro-function (car x)))
                                    (not (special-operator-p (car x))))))
                      (cons (car x) (mapcar #'walk (cdr x))))
                     (t (return-from jit-prepare-template nil)))))
      (bind-list ll nil)
      (let ((expr (walk (car forms))) (last *last-jit-template*))
        (unless (and last (eq name (jit-template-name last)) (equal ll (jit-template-args last))
                     (eql *compile-speed* (jit-template-speed last))
                     (eql *compile-safety* (jit-template-safety last))
                     (eql *compile-debug* (jit-template-debug last))
                     (equal expr (jit-template-expression last)))
          (setf *last-jit-template*
                (make-jit-template :name name :args (copy-tree ll) :expression expr :bindings bindings
                                   :speed *compile-speed* :safety *compile-safety* :debug *compile-debug*))
          (return-from jit-prepare-template nil))
        (let* ((marker (make-fasl-ltv))
               (*fasl-ltv-collector*
                 (lambda (form)
                   (unless (eq form :jit-literals) (return-from jit-prepare-template nil))
                   marker))
               (unit (compile-lambda-to-unit name ll (list expr))))
          (unless (some #'compiled-unit-p (compiled-unit-consts unit))
            (let ((ready (copy-jit-template last)))
              (setf (jit-template-slot ready) (position marker (compiled-unit-consts unit))
                    (jit-template-unit ready) unit
                    *last-jit-template* ready))))
        (jit-match-template name ll forms)))))

#+col
(defun jit-compile-lambda (name lambda-form &optional block-name)
  "Compile (lambda ll . body) into a native ARM64 WT_FUNC in the live COL image."
  (unless (and (consp lambda-form) (eq (car lambda-form) 'lambda))
    (error "JIT-COMPILE-LAMBDA: expected (LAMBDA ...), got ~S" lambda-form))
  (let* ((ll (second lambda-form))
         (raw-body (cddr lambda-form))
         (body (cond
                 ((eq block-name :raw) raw-body)
                 ((or block-name name) (wrap-defun-body (or block-name name) raw-body))
                 (t raw-body))))
    (let ((match (jit-match-template name ll raw-body))
          (definition-env *macrolet-definition-env*)
          (*macrolet-definition-env* nil)
          (*analysis-active* nil)
          (*jit-runtime-mode* t)
          (*compile-macros* *jit-macros*)
          (*compile-specials* *jit-specials*)
          (*compile-constants* *jit-constants*)
          (*compile-ftypes* *jit-ftypes*)
          (*compile-notinline* *jit-notinline*)
          (*compile-struct-accessors* *jit-struct-accessors*)
          (*compile-struct-setters* *jit-struct-setters*)
          (*compile-struct-constructors* *jit-struct-constructors*))
      (let ((unit (if definition-env
                      (compile-lambda-to-unit name ll body definition-env)
                      (or match (jit-prepare-template name ll raw-body)
                          (compile-lambda-to-unit name ll body)))))
        (when name
          (let ((info (compiled-unit-debug-info unit)))
            (setf (compiled-unit-debug-info unit)
                  (vector name (when (simple-vector-p info) (svref info 1))
                          (cons 'lambda (cons ll body))))))
        (jit-materialize-func unit)))))

#+col
(defun jit-prepare-eval (form environment)
  (declare (optimize (speed 3)))
  ;; Expand straight-line lexical forms once. Keep opaque subforms in their
  ;; original binding scopes so the native compiler can handle the remainder.
  (labels ((plain-ll-p (ll)
             (and (listp ll) (every #'cl-user::%plain-binding-name-p ll)
                  (= (length ll) (length (remove-duplicates ll)))))
           (declared-body-p (xs &optional doc)
             (when (and doc (stringp (car xs))) (setf xs (cdr xs)))
             (and (consp (car xs)) (eq (caar xs) 'declare)))
           (binding-p (b)
             (and (cl-user::%plain-binding-name-p (if (consp b) (car b) b))
                  (or (atom b) (null (cdr b)) (and (consp (cdr b)) (null (cddr b))))))
           (body (xs macs vars localp)
             (let ((result nil) (ok t))
               (dolist (x xs (values (nreverse result) ok))
                 (multiple-value-bind (new ready) (walk x macs vars localp)
                   (unless ready (setf ok nil))
                   (push new result)))))
           (shadow (names vars)
             (append (mapcar (lambda (v) (cons v :%shadowed)) names) vars))
           (walk (x macs vars localp)
             (let* ((op (and (consp x) (car x))) (args (and op (cdr x)))
                    (env (when (or localp macs) (list :%col-env (second environment) macs vars))))
               (cond
                 ((and (symbolp x) (not localp) (assoc x vars)) (values x t))
                 ((symbolp x)
                  (multiple-value-bind (exp present) (cl-user::%symbol-macro-expansion x env)
                    (if present (walk exp macs vars localp) (values x t))))
                 ((atom x) (values x t))
                 ((eq op 'quote) (values x (and (consp args) (null (cdr args)))))
                 ((and (symbolp op) (macro-function op env))
                  (walk (macroexpand-1 x (or env (when vars (list :%col-env (second environment) macs vars))))
                        macs vars localp))
                 ((and (eq op 'block) (consp args) (symbolp (first args)))
                  (multiple-value-bind (forms ready) (body (cdr args) macs vars localp)
                    (values (if ready (cons 'progn forms) (list* op (first args) forms)) ready)))
                 ((and (member op '(let let*)) (consp args)
                       (not (declared-body-p (cdr args))) (listp (car args)) (every #'binding-p (car args)))
                  (let ((scope vars) (bindings nil) (ok t))
                    (dolist (b (car args))
                      (let ((v (if (consp b) (car b) b)))
                        (multiple-value-bind (init ready)
                            (walk (and (consp b) (second b)) macs (if (eq op 'let*) scope vars) localp)
                          (unless ready (setf ok nil))
                          (push (list v init) bindings))
                        (push (cons v :%shadowed) scope)))
                    (multiple-value-bind (forms ready) (body (cdr args) macs scope localp)
                      (values (list* op (nreverse bindings) forms) (and ok ready)))))
                 ((and (eq op 'symbol-macrolet) (consp args)
                       (listp (car args))
                       (every (lambda (b) (and (consp b) (consp (cdr b)) (null (cddr b))
                                               (cl-user::%plain-binding-name-p (car b))
                                               (not (cl-user::%interp-special-p (car b)))))
                              (car args))
                       (not (declared-body-p (cdr args))))
                  (multiple-value-bind (forms ready)
                      (body (cdr args) macs (append (mapcar (lambda (b) (cons (car b) (second b)))
                                                           (car args)) vars) t)
                    (values (if ready (cons 'progn forms) (list* op (car args) forms)) ready)))
                 ((and (eq op 'flet) (consp args) (listp (car args))
                       (not (declared-body-p (cdr args)))
                       (every (lambda (d) (and (consp d) (consp (cdr d)) (symbolp (car d))
                                               (not (macro-function (car d))) (plain-ll-p (second d))
                                               (not (declared-body-p (cddr d) t))))
                              (car args)))
                  (let ((defs nil) (ok t) (scope macs))
                    (dolist (d (car args))
                      (multiple-value-bind (forms ready)
                          (body (cddr d) macs (shadow (second d) vars) localp)
                        (unless ready (setf ok nil))
                        (push (list* (car d) (second d) forms) defs)
                        (push (cons (car d) nil) scope)))
                    (multiple-value-bind (forms ready) (body (cdr args) scope vars localp)
                      (values (list* op (nreverse defs) forms) (and ok ready)))))
                 ((and (eq op 'setq) (= (length args) 2)
                       (cl-user::%plain-binding-name-p (car args))
                       (or (eq (cdr (assoc (car args) vars)) :%shadowed)
                           (cl-user::%interp-special-p (car args))))
                  (multiple-value-bind (val ready) (walk (second args) macs vars localp)
                    (values (list op (car args) val) ready)))
                 ((and (eq op 'funcall) (consp (car args)) (eq (caar args) 'lambda)
                       (plain-ll-p (second (car args))) (not (declared-body-p (cddar args) t)))
                  (let ((ll (second (car args))))
                    (multiple-value-bind (forms ready) (body (cddar args) macs (shadow ll vars) localp)
                      (multiple-value-bind (vals ok) (body (cdr args) macs vars localp)
                        (values (list* op (list* 'lambda ll forms) vals) (and ready ok))))))
                 ((and (eq op 'progv) (consp args) (consp (cdr args)))
                  (multiple-value-bind (syms ok1) (walk (car args) macs vars localp)
                    (multiple-value-bind (vals ok2) (walk (cadr args) macs vars localp)
                      (multiple-value-bind (forms ready) (body (cddr args) macs vars localp)
                        (values (list* 'progv syms vals forms) (and ok1 ok2 ready))))))
                 ((eq op 'tagbody)
                  (let ((items nil) (ok t))
                    (dolist (item args (values (cons 'tagbody (nreverse items)) ok))
                      (if (consp item)
                          (multiple-value-bind (new ready) (walk item macs vars localp)
                            (unless ready (setf ok nil))
                            (push new items))
                          (push item items)))))
                 ((and (eq op 'go) (consp args) (null (cdr args))
                       (or (symbolp (car args)) (integerp (car args))))
                  (values x t))
                 ((or (eq op 'progn)
                      (and (eq op 'if) (member (length args) '(2 3)))
                      (and op (symbolp op) (not (special-operator-p op))
                           (or (and (assoc op macs) (not (cdr (assoc op macs))))
                               (functionp (cl-user::%sym-fn op)))))
                  (multiple-value-bind (forms ready) (body args macs vars localp)
                    (values (cons op forms) ready)))
                 (t (values x nil))))))
    (walk form (third environment) (fourth environment) (not (null environment)))))

#+col
(defvar *last-jit-eval* nil)

#+col
(defun jit-closed-eval-bindings (form)
  ;; Repeated evaluation may reuse native code when compilation has no user
  ;; macroexpansion or literal allocation to repeat. Track binding declarations.
  (let ((bindings nil) (nodes 0))
    (labels ((walk (x vars)
               (when (> (incf nodes) 64) (return-from jit-closed-eval-bindings nil))
               (cond ((symbolp x) (or (member x vars) (member x '(t nil)) (keywordp x)))
                     ((atom x) (or (integerp x) (characterp x)))
                     ((member (car x) '(let let*))
                      (let ((scope vars))
                        (and (consp (cdr x))
                             (every (lambda (b)
                                      (let ((v (if (consp b) (car b) b)))
                                        (when (and (cl-user::%plain-binding-name-p v)
                                                   (or (atom b)
                                                       (and (null (cddr b))
                                                            (walk (second b) (if (eq (car x) 'let*) scope vars)))))
                                          (pushnew v bindings)
                                          (push v scope)
                                          t)))
                                    (second x))
                             (every (lambda (f) (walk f scope)) (cddr x)))))
                     ((and (eq (car x) 'setq) (= (length x) 3))
                      (and (member (second x) vars) (walk (third x) vars)))
                     ((and (symbolp (car x))
                           (or (member (car x) '(if progn))
                               (and (eq (symbol-package (car x)) (find-package :cl))
                                    (functionp (cl-user::%sym-fn (car x)))
                                    (not (special-operator-p (car x))))))
                      (every (lambda (f) (walk f vars)) (cdr x))))))
      (when (walk form nil)
        (values (mapcar (lambda (v) (cons v (cl-user::%interp-special-p v))) bindings) t)))))

#+col
(defun jit-repeated-eval (form)
  (declare (optimize (speed 3)))
  (let ((last *last-jit-eval*))
    (cond
      ((and (cdr last) (equal form (car last))
            (every (lambda (entry) (and (not (constantp (car entry)))
                                        (eq (cdr entry) (cl-user::%interp-special-p (car entry)))))
                   (third last)))
       (second last))
      ((and (null (cdr last)) (eq form (car last)))
       (multiple-value-bind (bindings closed) (jit-closed-eval-bindings form)
         (when closed
           (let ((fn (jit-compile-lambda nil `(lambda () ,form))))
             (setf *last-jit-eval* (list (copy-tree form) fn bindings))
             fn))))
      (t (setf *last-jit-eval* (list form)) nil))))

#+col
(defun jit-local-macro-expander (form)
  ;; A simple MACROLET expander usually runs only once during EVAL.
  (let ((args (second form)) (body (cddr form)))
    (when (or (not (eq *macroexpand-hook* #'funcall))
              (and (consp (car body)) (eq (caar body) 'declare))
              (/= (length args) (length (remove-duplicates args))))
      (return-from jit-local-macro-expander (compile nil form)))
    (let ((env (list :%col-env nil nil (mapcar (lambda (v) (cons v :%shadowed)) args))))
      (multiple-value-bind (prepared ready) (jit-prepare-eval (cons 'progn body) env)
        (if ready
            (cl-user::%interp-make-closure args (list prepared) nil nil nil nil)
            (compile nil (list 'lambda args prepared)))))))

#+col
(defun jit-eval-lexical (form)
  (let ((*jit-runtime-mode* t) (*compile-specials* *jit-specials*) (scope nil))
    ;; Peel lexical macro bindings together so each expander is constructed
    ;; once in its definition environment, even when native compilation follows.
    (loop while (and (consp form) (member (car form) '(macrolet symbol-macrolet))
                     (consp (cdr form)) (listp (second form))
                     (not (and (consp (third form)) (eq (car (third form)) 'declare))))
          do (unless scope
               (setf scope (make-comp-env :speed *compile-speed* :safety *compile-safety*
                                          :debug *compile-debug*)))
             (if (eq (car form) 'macrolet)
                 (setf scope (copy-env scope :macros (compile-macrolet-macros (second form) scope #'jit-local-macro-expander)))
                 (let ((vars (comp-env-vars scope)))
                   (dolist (binding (second form))
                     (unless (and (consp binding) (consp (cdr binding)) (null (cddr binding))
                                  (cl-user::%plain-binding-name-p (first binding)))
                       (error 'program-error))
                     (check-symbol-macro-binding (first binding) scope nil)
                     (push (make-var-binding :name (first binding) :kind :symbol-macro
                                             :expansion (second binding)) vars))
                   (setf scope (copy-env scope :vars vars))))
             (setf form (if (and (cddr form) (null (cdddr form))) (third form) (cons 'progn (cddr form)))))
    (multiple-value-bind (expanded ready) (jit-prepare-eval form (comp-env->macro-env scope))
      (if ready
          (cl-user::%feval expanded nil nil nil nil)
          (let ((*macrolet-definition-env* scope))
            (funcall (jit-compile-lambda nil `(lambda () ,expanded))))))))

#+col
(defun jit-compile-in-env (form vars fns blocks tags redefined)
  "Compile FORM in an environment of the interpreter. Return a thunk, or NIL if that is impossible.
   The code shares the interpreter's variable cells and catch tags.
   FORM defines compiled versions of the interpreted functions named in REDEFINED."
  (when (and (eq *macroexpand-hook* #'funcall)
             (notany (lambda (pair) (and (consp (cdr pair)) (eq (cadr pair) cl-user::*%feval-macro-tag*))) fns))
    (let ((bindings nil) (specials nil) (fdefs nil) (*unnameable-functions* redefined))
      (dolist (pair vars)
        (let ((name (car pair)) (val (cdr pair)))
          (unless (or (member name specials :test #'eq)
                      (member name bindings :key #'var-binding-name :test #'eq))
            (if (eq val cl-user::*%feval-special-marker*)
                (push name specials)
                (push (make-var-binding :name name :kind :symbol-macro
                                        :expansion (if (and (consp val) (eq (car val) cl-user::*%feval-smac-tag*))
                                                       (cdr val)
                                                       `(cdr ',pair)))
                      bindings)))))
      (dolist (pair fns)
        (push (make-fn-binding :name (car pair) :kind :interpreted :objects (cl-user::%feval-fn-objects (cdr pair))) fdefs))
      (handler-case
          (let ((*macrolet-definition-env*
                  (make-comp-env
                   :vars bindings :specials specials :fns (nreverse fdefs)
                   :blocks (mapcar (lambda (tag) (make-block-binding :name (car tag) :tag-val tag)) blocks)
                   :tagbodies (when tags
                                (list (make-tagbody-binding
                                       :tags (mapcar (lambda (tag)
                                                       (cons (car tag) `(throw ',(cadr tag) ',(cddr tag))))
                                                     tags))))
                   :speed *compile-speed* :safety *compile-safety* :debug *compile-debug*)))
            (jit-compile-lambda nil `(lambda () ,form)))
        (error () nil)))))

#+col
(defun jit-eval-progn (forms)
  (when forms
    (do ((cur forms (cdr cur)))
        ((null (cdr cur)) (jit-eval-form (car cur)))
      (jit-eval-form (car cur)))))

#+col
(defun jit-feval-eligible-p (form)
  "Return T when FORM is a small one-shot expression suitable for direct tree-walking
   evaluation without JIT compilation (no definitions, lambdas, compiler-only intrinsics,
   or unknown macros whose expansions may emit compiler-only intrinsics)."
  (let ((budget 96))
    (declare (fixnum budget))
    (labels ((special-p (s) (/= (logand (cl-user::%sym-flags s) 1) 0))
             (plain-sym-place-p (s)
               (and (symbolp s) s
                    (not (and (cl-user::%global-symbol-macros-p)
                              (nth-value 1 (cl-user::%symbol-macro-expansion s))))))
             (place-ok-p (place in-loop)
               (cond
                 ((symbolp place) (plain-sym-place-p place))
                 ((and (consp place) (symbolp (car place)))
                  (let ((pop (car place)))
                    (cond
                      ((member pop
                               '(svref aref row-major-aref car cdr first rest cadr second third fourth
                                 fifth sixth seventh eighth ninth tenth
                                 caar cdar cddr caddr cadddr fill-pointer
                                 nth elt char schar bit sbit symbol-value gethash slot-value get subseq)
                               :test #'eq)
                       (walk-list (cdr place) in-loop nil))
                      ((eq pop 'getf)
                       (and (consp (cdr place)) (consp (cddr place))
                            (or (null (cdddr place)) (and (consp (cdddr place)) (null (cddddr place))))
                            (place-ok-p (cadr place) in-loop)
                            (walk-list (cddr place) in-loop nil)))
                      ((member pop '(ldb mask-field) :test #'eq)
                       (and (consp (cdr place)) (consp (cddr place)) (null (cdddr place))
                            (walk (cadr place) in-loop nil)
                            (place-ok-p (caddr place) in-loop))))))))
             (walk-list (lst in-loop in-store)
               (do ((p lst (cdr p))) ((atom p) t)
                 (unless (walk (car p) in-loop in-store) (return nil))))
             (walk-body (b in-loop in-store)
               (do () ((not (and (consp b) (consp (car b)) (eq (caar b) 'declare))))
                 (setq b (cdr b)))
               (walk-list b in-loop in-store))
             (walk-ll-inits (ll in-loop)
               (do ((p ll (cdr p))) ((atom p) t)
                 (let ((item (car p)))
                   (when (consp item)
                     (unless (if (consp (cdr item))
                                 (walk (cadr item) in-loop nil)
                                 (walk-ll-inits item in-loop))
                       (return nil))))))
             (lambda-ok-p (spec in-loop in-store)
               (and (not in-store)
                    (consp (cdr spec)) (listp (cadr spec))
                    (walk-ll-inits (cadr spec) in-loop)
                    (walk-list (cddr spec) in-loop nil)))
             (walk (x in-loop in-store)
               (cond
                 ((atom x) t)
                 ((<= (decf budget) 0) nil)
                 ((not (symbolp (car x))) (walk-list x in-loop nil))
                 (t
                  (let ((op (car x)))
                    (when (let ((s (symbol-name op))) (and (> (length s) 0) (char= (char s 0) #\%)))
                      (return-from walk nil))
                    (case op
                      (quote t)
                      ((defun defmacro defmethod defgeneric defstruct defclass
                        define-compiler-macro define-setf-expander defsetf
                        deftype define-condition define-method-combination
                        macrolet eval-when
                        load-time-value in-package defpackage)
                       nil)
                      (symbol-macrolet
                       (and (consp (cdr x)) (listp (cadr x))
                            (let ((smacs nil))
                              (and (do ((bs (cadr x) (cdr bs))) ((null bs) t)
                                     (unless (and (consp bs) (consp (car bs)) (consp (cdar bs)) (null (cddar bs))
                                                  (let ((s (caar bs)))
                                                    (and (symbolp s) s
                                                         (= (logand (cl-user::%sym-flags s) 3) 0)))
                                                  (walk (cadar bs) in-loop t))
                                       (return nil))
                                     (push (caar bs) smacs))
                                   (do ((b (cddr x) (cdr b)))
                                       ((not (and (consp b) (consp (car b)) (eq (caar b) 'declare)))
                                        (walk-list b in-loop in-store))
                                     (dolist (spec (cdar b))
                                       (when (and (consp spec) (eq (car spec) 'special))
                                         (dolist (sp (cdr spec))
                                           (when (member sp smacs :test #'eq)
                                             (return-from walk nil))))))))))
                      (multiple-value-prog1
                       (and (consp (cdr x)) (walk (cadr x) in-loop in-store)
                            (walk-list (cddr x) in-loop nil)))
                      (function
                       (and (consp (cdr x)) (null (cddr x))
                            (let ((spec (cadr x)))
                              (or (cl-user::%valid-function-name-p spec)
                                  (and (consp spec) (eq (car spec) 'lambda)
                                       (lambda-ok-p spec in-loop in-store))))))
                      (lambda (lambda-ok-p x in-loop in-store))
                      (loop
                       (multiple-value-bind (limit-kind var start-expr limit-expr step-expr action body-expr)
                           (cl-user::%feval-parse-simple-loop (cdr x))
                         (declare (ignore var action))
                         (and limit-kind
                              (walk start-expr in-loop nil) (walk limit-expr in-loop nil)
                              (walk step-expr in-loop nil) (walk body-expr t nil))))
                      ((dotimes dolist do do*) (walk-list (cdr x) t nil))
                      ((case ecase ccase typecase etypecase ctypecase)
                       (and (consp (cdr x))
                            (or (not (eq op 'ctypecase)) (plain-sym-place-p (cadr x)))
                            (walk (cadr x) in-loop nil)
                            (do ((cs (cddr x) (cdr cs))) ((atom cs) (null cs))
                              (unless (and (consp (car cs)) (walk-list (cdar cs) in-loop in-store)) (return nil)))))
                      ((setq psetq psetf)
                       (let ((plain-only (not (eq op 'setq))))
                         (do ((p (cdr x) (cddr p))) ((null p) t)
                           (unless (and (consp p) (consp (cdr p))
                                        (if plain-only (plain-sym-place-p (car p)) (symbolp (car p)))
                                        (walk (cadr p) in-loop (or in-store (special-p (car p)))))
                             (return nil)))))
                      (setf
                       (do ((p (cdr x) (cddr p))) ((null p) t)
                         (unless (and (consp p) (consp (cdr p))) (return nil))
                         (let ((place (car p)) (val (cadr p)))
                           (unless
                               (cond
                                 ((symbolp place)
                                  (and (plain-sym-place-p place)
                                       (walk val in-loop (or in-store (special-p place)))))
                                 ((and (consp place) (eq (car place) 'values))
                                  (and (do ((vp (cdr place) (cdr vp))) ((atom vp) (null vp))
                                         (unless (plain-sym-place-p (car vp)) (return nil)))
                                       (walk val in-loop (or in-store (some #'special-p (cdr place))))))
                                 ((place-ok-p place in-loop)
                                  (walk val in-loop t)))
                             (return nil)))))
                      ((rotatef shiftf)
                       (let ((rot (eq op 'rotatef)))
                         (and (or rot (and (consp (cdr x)) (consp (cddr x))))
                              (do ((p (cdr x) (cdr p))) ((if rot (null p) (null (cdr p))) (or rot (walk (car p) in-loop t)))
                                (unless (and (consp p) (place-ok-p (car p) in-loop)) (return nil))))))
                      (ignore-errors (walk-list (cdr x) in-loop in-store))
                      (handler-bind
                       (and (consp (cdr x)) (listp (cadr x))
                            (do ((bs (cadr x) (cdr bs))) ((null bs) t)
                              (unless (and (consp bs) (consp (car bs)) (consp (cdar bs)) (null (cddar bs))
                                           (walk (cadar bs) in-loop nil))
                                (return nil)))
                            (walk-list (cddr x) in-loop in-store)))
                      (handler-case
                       (and (consp (cdr x)) (walk (cadr x) in-loop in-store)
                            (let ((seen-ne nil))
                              (do ((cs (cddr x) (cdr cs))) ((null cs) t)
                                (unless (consp cs) (return nil))
                                (let ((c (car cs)))
                                  (unless (and (consp c) (consp (cdr c)) (listp (cadr c))
                                               (if (eq (car c) :no-error)
                                                   (and (not seen-ne) (setq seen-ne t) (walk-ll-inits (cadr c) in-loop))
                                                   (or (null (cadr c))
                                                       (and (null (cddr (cadr c))) (symbolp (caadr c)) (caadr c))))
                                               (walk-body (cddr c) in-loop in-store))
                                    (return nil)))))))
                      (restart-bind
                       (and (consp (cdr x)) (listp (cadr x))
                            (do ((bs (cadr x) (cdr bs))) ((null bs) t)
                              (unless (and (consp bs) (consp (car bs)) (symbolp (caar bs))
                                           (consp (cdar bs)) (walk (cadar bs) in-loop nil)
                                           (do ((p (cddar bs) (cddr p))) ((null p) t)
                                             (unless (and (consp p) (consp (cdr p))
                                                          (member (car p) '(:report-function :interactive-function :test-function) :test #'eq)
                                                          (walk (cadr p) in-loop nil))
                                               (return nil))))
                                (return nil)))
                            (walk-list (cddr x) in-loop in-store)))
                      (restart-case
                       (and (consp (cdr x))
                            (walk (cadr x) in-loop in-store)
                            (do ((cs (cddr x) (cdr cs))) ((null cs) t)
                              (unless (consp cs) (return nil))
                              (let ((c (car cs)))
                                (unless
                                    (and (consp c) (symbolp (car c)) (consp (cdr c)) (listp (cadr c))
                                         (walk-ll-inits (cadr c) in-loop)
                                         (let ((rest (cddr c)) (opts-ok t))
                                           (do () ((not (and (consp rest)
                                                             (member (car rest) '(:report :interactive :test) :test #'eq))))
                                             (if (and (consp (cdr rest))
                                                      (let ((ov (cadr rest)))
                                                        (or (stringp ov) (symbolp ov)
                                                            (and (consp ov) (eq (car ov) 'lambda) (lambda-ok-p ov in-loop nil)))))
                                                 (setq rest (cddr rest))
                                                 (progn (setq opts-ok nil) (return))))
                                           (and opts-ok (walk-body rest in-loop in-store))))
                                  (return nil))))))
                      (with-input-from-string
                       (and (consp (cdr x)) (consp (cadr x))
                            (let ((spec (cadr x)))
                              (and (symbolp (car spec)) (car spec) (consp (cdr spec))
                                   (walk (cadr spec) in-loop nil)
                                   (do ((p (cddr spec) (cddr p))) ((null p) t)
                                     (unless (and (consp p) (consp (cdr p))
                                                  (case (car p)
                                                    (:index (plain-sym-place-p (cadr p)))
                                                    ((:start :end) (walk (cadr p) in-loop nil))))
                                       (return nil)))
                                   (walk-body (cddr x) in-loop in-store)))))
                      ((prog prog*)
                       (and (consp (cdr x)) (listp (cadr x))
                            (do ((bs (cadr x) (cdr bs))) ((null bs) t)
                              (unless (and (consp bs)
                                           (let ((b (car bs)))
                                             (or (and (symbolp b) b)
                                                 (and (consp b) (symbolp (car b)) (car b)
                                                      (or (null (cdr b))
                                                          (and (consp (cdr b)) (null (cddr b))
                                                               (walk (cadr b) in-loop nil)))))))
                                (return nil)))
                            (walk-body (cddr x) in-loop in-store)))
                      (with-output-to-string
                       (and (consp (cdr x)) (consp (cadr x))
                            (let ((spec (cadr x)))
                              (and (symbolp (car spec)) (car spec)
                                   (or (null (cdr spec))
                                       (and (consp (cdr spec)) (walk (cadr spec) in-loop nil)
                                            (or (null (cddr spec))
                                                (and (consp (cddr spec)) (eq (caddr spec) :element-type)
                                                     (consp (cdddr spec)) (null (cddddr spec))
                                                     (walk (cadddr spec) in-loop nil)))))
                                   (walk-body (cddr x) in-loop in-store)))))
                      (with-open-stream
                       (and (consp (cdr x)) (consp (cadr x))
                            (let ((spec (cadr x)))
                              (and (symbolp (car spec)) (car spec)
                                   (consp (cdr spec)) (null (cddr spec))
                                   (walk (cadr spec) in-loop nil)
                                   (walk-body (cddr x) in-loop in-store)))))
                      (check-type
                       (and (consp (cdr x)) (consp (cddr x))
                            (or (null (cdddr x))
                                (and (consp (cdddr x)) (null (cddddr x)) (stringp (cadddr x))))
                            (walk (cadr x) in-loop nil)))
                      (assert
                       (and (consp (cdr x))
                            (walk (cadr x) in-loop nil)
                            (or (null (cddr x))
                                (and (consp (cddr x)) (listp (caddr x))
                                     (walk-list (caddr x) in-loop nil)
                                     (walk-list (cdddr x) in-loop nil)))))
                      (pushnew
                       (and (consp (cdr x)) (consp (cddr x)) (place-ok-p (caddr x) in-loop)
                            (walk (cadr x) in-loop t)
                            (do ((p (cdddr x) (cddr p))) ((null p) t)
                              (unless (and (consp p) (consp (cdr p))
                                           (member (car p) '(:test :test-not :key) :test #'eq)
                                           (walk (cadr p) in-loop nil))
                                (return nil)))))
                      (remf
                       (and (consp (cdr x)) (consp (cddr x)) (null (cdddr x))
                            (place-ok-p (cadr x) in-loop) (walk (caddr x) in-loop nil)))
                      (destructuring-bind
                       (and (consp (cdr x)) (consp (cddr x)) (walk-ll-inits (cadr x) in-loop)
                            (walk (caddr x) in-loop nil) (walk-list (cdddr x) in-loop in-store)))
                      (otherwise
                       (and (or (not (macro-function op))
                                (member op '(when unless and or cond prog1 prog2 incf decf push pop
                                             multiple-value-bind multiple-value-list multiple-value-setq
                                             nth-value return)
                                        :test #'eq))
                            (walk-list (cdr x) in-loop nil)))))))))
      (walk form nil nil))))

(defun jit-eval-form (form)
  "Evaluate FORM, directly interpreting simple forms and JIT-compiling complex ones."
  (cond
    ;; Fast paths for trivial atoms
    ((null form) nil)
    ((eq form t) t)
    ((keywordp form) form)
    ((symbolp form)
     (multiple-value-bind (exp expanded) (cl-user::%symbol-macro-expansion form)
       (if expanded (jit-eval-form exp) (symbol-value form))))
    ((atom form) form)
    (t
     (let ((op (car form)) (args (cdr form)))
       (flet ((eval-thunk () (funcall (jit-compile-lambda nil `(lambda () ,form))))
              (eval-call (fn)
                (cond
                  ((null args) (funcall fn))
                  ((not (consp args)) (funcall (jit-compile-lambda nil `(lambda () ,form))))
                  ((null (cdr args)) (funcall fn (jit-eval-form (car args))))
                  ((not (consp (cdr args))) (funcall (jit-compile-lambda nil `(lambda () ,form))))
                  ((null (cddr args))
                   (funcall fn (jit-eval-form (car args)) (jit-eval-form (cadr args))))
                  ((not (consp (cddr args))) (funcall (jit-compile-lambda nil `(lambda () ,form))))
                  ((null (cdddr args))
                   (funcall fn (jit-eval-form (car args)) (jit-eval-form (cadr args))
                            (jit-eval-form (caddr args))))
                  ((and (consp (cdddr args)) (null (cddddr args)))
                   (funcall fn (jit-eval-form (car args)) (jit-eval-form (cadr args))
                            (jit-eval-form (caddr args)) (jit-eval-form (cadddr args))))
                  ((do ((p args (cdr p))) ((null p) t) (unless (consp p) (return nil)))
                   (let ((ev nil))
                     (dolist (a args) (push (jit-eval-form a) ev))
                     (apply fn (nreverse ev))))
                  (t (funcall (jit-compile-lambda nil `(lambda () ,form)))))))
         (case op
           (quote (first args))

           (function
            (if (and (consp args) (null (cdr args))
                     (cl-user::%valid-function-name-p (car args)))
                (fdefinition (car args))
                (eval-thunk)))

           ((let let*)
            (when (and (null *macrolet-definition-env*) (eq *macroexpand-hook* #'funcall))
              (let ((cached (jit-repeated-eval form)))
                (when cached (return-from jit-eval-form (funcall cached))))
              (when (jit-feval-eligible-p form)
                (return-from jit-eval-form (cl-user::%feval form nil nil nil nil))))
            (jit-eval-lexical form))

           (macrolet (jit-eval-lexical form))

           ((symbol-macrolet block catch tagbody labels flet multiple-value-bind multiple-value-call
             multiple-value-prog1 unwind-protect dotimes dolist values setq setf
             rotatef shiftf psetq psetf pushnew remf handler-bind handler-case restart-bind restart-case
             ignore-errors with-open-stream with-output-to-string with-input-from-string
             check-type assert cond when unless and or
             case ecase ccase typecase etypecase ctypecase destructuring-bind prog1 prog2 prog prog*
             the locally progv loop)
            (if (and (null *macrolet-definition-env*)
                     (eq *macroexpand-hook* #'funcall)
                     (jit-feval-eligible-p form))
                (cl-user::%feval form nil nil nil nil)
                (if (or (eq op 'flet) (eq op 'symbol-macrolet))
                    (jit-eval-lexical form)
                    (multiple-value-bind (exp expanded) (cl:macroexpand-1 form)
                      (if expanded (jit-eval-form exp) (eval-thunk))))))

           (progn (jit-eval-progn args))

           (if
            (if (and (consp args) (consp (cdr args))
                     (or (null (cddr args)) (and (consp (cddr args)) (null (cdddr args)))))
                (if (jit-eval-form (car args))
                    (jit-eval-form (cadr args))
                    (when (cddr args) (jit-eval-form (caddr args))))
                (eval-thunk)))

           ((+ - * < > <= >= = /= eq eql)
            (if (and (consp args) (consp (cdr args)) (null (cddr args)))
                (let ((a (jit-eval-form (car args))) (b (jit-eval-form (cadr args))))
                  (case op
                    (+ (+ a b)) (- (- a b)) (* (* a b))
                    (< (< a b)) (> (> a b)) (<= (<= a b)) (>= (>= a b))
                    (= (= a b)) (/= (/= a b)) (eq (eq a b)) (eql (eql a b))))
                (eval-call (cl-user::%sym-fn op))))

           ((1+ 1- not null car cdr)
            (if (and (consp args) (null (cdr args)))
                (let ((a (jit-eval-form (car args))))
                  (case op
                    (1+ (1+ a)) (1- (1- a)) (not (not a)) (null (null a))
                    (car (car a)) (cdr (cdr a))))
                (eval-thunk)))

           (eval-when
            (let ((sits (first args)))
              (when (or (member :execute sits) (member 'eval sits))
                (jit-eval-progn (cdr args)))))

           (declaim (jit-declaim-rt args))

           (in-package
            (unless (= (length args) 1)
              (error 'simple-program-error
                     :format-control "IN-PACKAGE expects 1 argument, got ~D"
                     :format-arguments (list (length args))))
            (let ((pkg (find-package (first args))))
              (unless pkg (error 'package-error :package (first args)))
              (setq *package* pkg)))

           ((defvar defparameter) (jit-eval-form (cl:macroexpand-1 form)))

           (defconstant
            (let ((sym (first args)) (val (jit-eval-form (second args))))
              (jit-defconstant-rt sym val)
              (when (cddr args) (setf (documentation sym 'variable) (third args)))
              sym))

           (defmacro
            (let* ((mname (first args)) (mll (second args)) (mbody (cddr args))
                   (expander (jit-compile-lambda mname (make-macro-lambda-form mname mll mbody))))
              (cl-user::%install-macro mname expander)
              mname))

           (defun
            (let* ((fname (first args)) (ll (second args)) (body (cddr args)))
              (check-defun-name fname)
              (let ((*jit-runtime-mode* t)
                    (*compile-specials* *jit-specials*)
                    (*compile-struct-accessors* *jit-struct-accessors*)
                    (*compile-struct-setters* *jit-struct-setters*)
                    (*compile-struct-constructors* *jit-struct-constructors*))
                (register-defun-inline-info fname ll body))
              (let ((fn (jit-compile-lambda fname `(lambda ,ll ,@body))))
                (if (and (consp fname) (eq (car fname) 'setf))
                    (cl-user::%sym-set-setf-fn (second fname) fn)
                    (cl-user::%sym-set-fn fname fn))
                fname)))

           (otherwise
            (if (and (symbolp op) (not (special-operator-p op)) (not (macro-function op)))
                (let ((fn (cl-user::%sym-fn op)))
                  (if (cl-user::%unboundp fn) (eval-thunk) (eval-call fn)))
                (multiple-value-bind (exp expanded) (cl:macroexpand-1 form)
                  (if expanded (jit-eval-form exp) (eval-thunk)))))))))))

#+col
(defun jit-disassemble (fn-designator)
  "Disassemble a native ARM64 compiled function."
  (let ((fn (cond
              ((functionp fn-designator) fn-designator)
              ((cl-user::%valid-function-name-p fn-designator) (fdefinition fn-designator))
              ((and (consp fn-designator) (eq (car fn-designator) 'lambda))
               (compile nil fn-designator))
              (t (error 'type-error :datum fn-designator
                        :expected-type '(or function (satisfies cl-user::%valid-function-name-p)
                                            (cons (eql lambda) list)))))))
    (let* ((code (cl-user::%obj-ref fn 1))
           (bv (gethash code *jit-code-bytes*)))
      (if bv
          (progn
            (format t "~&; Disassembly for ~S (~D bytes):~%" fn-designator (length bv))
            (col-asm:disassemble-bytes bv))
          (format t "~&; Disassembly for ~S: (cold-core native code object ~S)~%"
                  fn-designator code))))
  nil)

#+col
(defun jit-mark-special (sym)
  (cl-user::%interp-mark-special sym)
  (setf (gethash sym *jit-specials*) t)
  sym)

#+col
(defun jit-defconstant-rt (sym val)
  (cl-user::%interp-mark-special sym)
  (cl-user::%sym-set-flags sym (logior (cl-user::%sym-flags sym) 3))
  (setf (gethash sym *jit-specials*) t)
  (when (or (numberp val) (characterp val) (stringp val)
            (keywordp val) (eq val t) (eq val nil))
    (setf (gethash sym *jit-constants*) val))
  (cl-user::%sym-set-val sym val)
  sym)

#+col
(defun jit-declaim-rt (specs)
  (setf *last-jit-template* nil *last-jit-eval* nil)
  (let ((*compile-specials* *jit-specials*)
        (*compile-ftypes* *jit-ftypes*)
        (*compile-notinline* *jit-notinline*))
    (dolist (spec specs)
      (process-declaim-spec spec)
      (when (and (consp spec) (eq (car spec) 'special))
        (dolist (s (cdr spec))
          (cl-user::%interp-mark-special s)))))
  nil)

#+col
(defun bind-jit-hooks ()
  (setq cl-user::*jit-compile-hook* #'jit-compile-lambda)
  (setq cl-user::*jit-eval-hook* #'jit-eval-form)
  (setq cl-user::*jit-disassemble-hook* #'jit-disassemble)
  (setq cl-user::*jit-compile-file-hook* #'jit-compile-file)
  (setq cl-user::*jit-load-fasl-hook* #'jit-load-fasl))

#+col
(defun install-jit-hooks ()
  "Activate the native compiler and install its defining macros."
  (bind-jit-hooks)
  ;; Register standard ANSI CL defining macros so nested or macro-generated
  ;; DEFUN/DEFMACRO/DEFVAR/DEFPARAMETER/DEFCONSTANT/DECLAIM/IN-PACKAGE work everywhere
  ;; (e.g. inside MACROLET, LET, WHEN, etc.).
  (cl-user::%install-macro
   'defun
   (lambda (form env)
     (declare (ignore env))
     (let* ((fname (second form))
            (ll (third form))
            (body (cdddr form))
            (bname (if (and (consp fname) (eq (car fname) 'setf))
                       (second fname)
                       fname))
            (wrapped (wrap-defun-body bname body)))
       (check-defun-name fname)
       `(progn
          (setf (fdefinition ',fname) (function (lambda ,ll ,@wrapped)))
          ',fname))))
  (cl-user::%install-macro
   'defmacro
   (lambda (form env)
     (declare (ignore env))
     (let* ((mname (second form))
            (mll (third form))
            (mbody (cdddr form))
            (lform (make-macro-lambda-form mname mll mbody)))
       `(progn
          (cl-user::%install-macro ',mname (function ,lform))
          ',mname))))
  (flet ((install-def (name min-args expected-str body-fn)
           (cl-user::%install-macro
            name
            (lambda (form env)
              (declare (ignore env))
              (let ((n (length (cdr form))))
                (when (or (< n min-args) (> n 3))
                  (error 'simple-program-error
                         :format-control "~A expects ~A arguments, got ~D"
                         :format-arguments (list name expected-str n))))
              (let ((sym (second form)))
                `(progn
                   ,@(funcall body-fn sym (consp (cddr form)) (third form))
                   ,@(when (consp (cdddr form))
                       `((setf (documentation ',sym 'variable) ,(fourth form))))
                   ',sym))))))
    (install-def 'defvar 1 "1 to 3"
                 (lambda (sym has-val val)
                   `((col-comp::jit-mark-special ',sym)
                     ,@(when has-val
                         `((when (cl-user::%unboundp (cl-user::%sym-val ',sym))
                             (cl-user::%sym-set-val ',sym ,val)))))))
    (install-def 'defparameter 2 "2 or 3"
                 (lambda (sym has-val val)
                   (declare (ignore has-val))
                   `((col-comp::jit-mark-special ',sym)
                     (cl-user::%sym-set-val ',sym ,val))))
    (install-def 'defconstant 2 "2 or 3"
                 (lambda (sym has-val val)
                   (declare (ignore has-val))
                   `((col-comp::jit-defconstant-rt ',sym ,val)))))
  (cl-user::%install-macro
   'declaim
   (lambda (form env)
     (declare (ignore env))
     `(col-comp::jit-declaim-rt ',(cdr form))))
  (cl-user::%install-macro
   'in-package
   (lambda (form env)
     (declare (ignore env))
     (unless (= (length form) 2)
       (error 'simple-program-error
              :format-control "IN-PACKAGE expects 1 argument, got ~D"
              :format-arguments (list (length (cdr form)))))
     (let ((name (second form)))
       `(let ((pkg (find-package ',name)))
          (unless pkg (error 'package-error :package ',name))
          (setq *package* pkg)))))
  t)
