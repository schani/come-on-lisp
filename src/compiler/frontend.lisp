;;;; Come On Lisp — Compiler Frontend (Macroexpander, Special Forms, Closure Analysis, IR Builder)

(in-package #:col-comp)

;;; ============================================================================
;;; Compile-Time Global Environment (shared between Genesis & Self-Hosted COL)
;;; ============================================================================

(defvar *compile-macros* (make-hash-table :test 'eq))
(defvar *compile-symbol-macros* (make-hash-table :test 'eq))
(defvar *compile-specials* (make-hash-table :test 'eq))
(defvar *compile-constants* (make-hash-table :test 'eq))
(defvar *compile-notinline* (list nil)) ; shared cell holding proclaimed function names
(defvar *compile-inlines* (make-hash-table :test 'eq))      ; sym -> lambda-expr
(defvar *compile-known-fns* (make-hash-table :test 'eq))    ; sym -> (min-args . max-args)
(defvar *compile-setf-expanders* (make-hash-table :test 'eq))
(defvar *compile-struct-accessors* (make-hash-table :test 'eq)) ; sym -> (slot-idx . compiler-type)
(defvar *compile-struct-setters* (make-hash-table :test 'eq))   ; acc-sym -> slot-idx
(defvar *compile-struct-constructors* (make-hash-table :test 'eq)) ; ctor-sym -> (:key/:boa ...)
(defvar *compile-key-fast-fns* (make-hash-table :test 'eq)) ; sym -> (worker-sym n-req n-total key-entries)
(defvar *compile-speed* 2)
(defvar *compile-safety* 1)
(defvar *compile-debug* 1)
(defvar *jit-runtime-mode* nil)
(defvar *cold-compiling* nil)

(defvar *sym-kw-cache* (make-hash-table :test 'eq))

(defun sym-kw (s)
  (declare (optimize (speed 3) (safety 0)))
  (when (symbolp s)
    (if (keywordp s)
        s
        (or (gethash s *sym-kw-cache*)
            (setf (gethash s *sym-kw-cache*) (intern (symbol-name s) :keyword))))))

(defun sym-named-p (s name)
  (and (symbolp s) (string= (symbol-name s) name)))

(defun const-initform-p (form)
  (cond
    ((null form) (values t nil))
    ((eq form t) (values t t))
    ((or (keywordp form) (numberp form) (characterp form) (stringp form))
     (values t form))
    ((and (consp form) (sym-named-p (car form) "QUOTE") (= (length form) 2))
     (values t (second form)))
    (t (values nil nil))))

(defun register-defun-inline-info (fname ll body)
  "Recognize simple defstruct slot accessors/setters/constructors for zero-overhead inlining."
  (multiple-value-bind (decls doc body-forms)
      (split-declarations-and-body body t)
    (declare (ignore decls doc))
    (cond
      ((symbolp fname)
       (remhash fname *compile-struct-accessors*)
       (remhash fname *compile-struct-constructors*)
       (when (= (length body-forms) 1)
         (let ((f (first body-forms)))
           (cond
             ;; 1. Single-arg slot accessor
             ((and (= (length ll) 1)
                   (symbolp (first ll))
                   (not (member (first ll) '(&optional &rest &key &aux &body &whole &environment))))
              (let ((p (first ll)))
                (cond
                  ((and (consp f) (sym-named-p (car f) "%INST-REF")
                        (= (length f) 3) (eq (second f) p)
                        (integerp (third f)) (>= (third f) 0))
                   (setf (gethash fname *compile-struct-accessors*)
                         (cons (third f) :top)))
                  ((and (consp f) (sym-named-p (car f) "THE")
                        (= (length f) 3) (consp (third f))
                        (sym-named-p (car (third f)) "%INST-REF")
                        (= (length (third f)) 3) (eq (second (third f)) p)
                        (integerp (third (third f))) (>= (third (third f)) 0))
                   (setf (gethash fname *compile-struct-accessors*)
                         (cons (third (third f)) (parse-cl-type (second f))))))))
             ;; 2. Defstruct instance constructor:
             ;;    (let ((st (%alloc-instance (%get-struct-layout 'sname) n)))
             ;;      (%inst-set st 0 e0) ... st)
             ((and (consp f) (sym-named-p (car f) "LET")
                   (consp (second f)) (= (length (second f)) 1)
                   (consp (first (second f))) (= (length (first (second f))) 2))
              (let* ((bind (first (second f)))
                     (st (first bind))
                     (alloc (second bind))
                     (lbody (cddr f)))
                (when (and (symbolp st)
                           (consp alloc) (sym-named-p (car alloc) "%ALLOC-INSTANCE")
                           (= (length alloc) 3)
                           (consp (second alloc)) (sym-named-p (car (second alloc)) "%GET-STRUCT-LAYOUT")
                           (= (length (second alloc)) 2)
                           (consp (second (second alloc)))
                           (sym-named-p (car (second (second alloc))) "QUOTE")
                           (= (length (second (second alloc))) 2)
                           (symbolp (second (second (second alloc))))
                           (integerp (third alloc)) (<= 0 (third alloc) 64)
                           (= (length lbody) (1+ (third alloc))))
                  (let* ((sname (second (second (second alloc))))
                         (nslots (third alloc))
                         (slot-exprs nil)
                         (ok t)
                         (cur lbody))
                    (dotimes (i nslots)
                      (let ((sf (car cur)))
                        (if (and (consp sf) (sym-named-p (car sf) "%INST-SET")
                                 (= (length sf) 4)
                                 (eq (second sf) st)
                                 (eql (third sf) i))
                            (push (fourth sf) slot-exprs)
                            (setf ok nil)))
                      (setf cur (cdr cur)))
                    (unless (and ok (consp cur) (null (cdr cur)) (eq (car cur) st))
                      (setf ok nil))
                    (when ok
                      (setf slot-exprs (nreverse slot-exprs))
                      (cond
                        ;; Case A: default &key constructor
                        ((and (consp ll) (eq (car ll) '&key))
                         (let ((pmap nil)
                               (kok t))
                           (dolist (p (cdr ll))
                             (cond
                               ((and (symbolp p)
                                     (not (member p '(&optional &rest &key &allow-other-keys &aux))))
                                (push (list p (intern (symbol-name p) :keyword) t nil) pmap))
                               ((and (consp p) (= (length p) 2)
                                     (or (symbolp (first p))
                                         (and (consp (first p)) (= (length (first p)) 2)
                                              (symbolp (caar p)) (symbolp (cadar p)))))
                                (multiple-value-bind (cp cv) (const-initform-p (second p))
                                  (push (if (consp (first p))
                                            (list (cadar p) (caar p) cp cv)
                                            (list (first p) (intern (symbol-name (first p)) :keyword) cp cv))
                                        pmap)))
                               (t (setf kok nil))))
                           (when kok
                             (let ((entries nil) (i 0))
                               (dolist (ex slot-exprs)
                                 (let ((pe (assoc ex pmap :test #'eq)))
                                   (if pe
                                       (push (list i (second pe) (third pe) (fourth pe)) entries)
                                       (setf kok nil)))
                                 (incf i))
                               (when kok
                                 (setf (gethash fname *compile-struct-constructors*)
                                       (list :key sname nslots (nreverse entries))))))))
                        ((member '&optional ll)
                         (let ((parsed (parse-ordinary-lambda-list ll)))
                           (when (and (not (parsed-ll-aux parsed)) (not (parsed-ll-rest parsed))
                                      (not (parsed-ll-allow-other-keys-p parsed))
                                      (every (lambda (p) (and (null (third p)) (const-initform-p (second p))))
                                             (parsed-ll-opt parsed))
                                      (every (lambda (p) (and (null (fourth p)) (const-initform-p (third p))))
                                             (parsed-ll-key parsed))
                                      (every (lambda (ex)
                                               (or (member ex (parsed-ll-req parsed))
                                                   (assoc ex (parsed-ll-opt parsed))
                                                   (find ex (parsed-ll-key parsed) :key #'second)
                                                   (const-initform-p ex))) slot-exprs))
                             (setf (gethash fname *compile-struct-constructors*)
                                   (list :boa-lambda sname nslots parsed slot-exprs)))))
                        ;; Case B: fixed-arity BOA constructor
                        ((and (listp ll)
                              (every (lambda (p)
                                       (and (symbolp p)
                                            (not (member p '(&optional &rest &key &allow-other-keys
                                                             &aux &body &whole &environment)))))
                                     ll))
                         (let ((specs nil) (bok t))
                           (dolist (ex slot-exprs)
                             (let ((pidx (position ex ll :test #'eq)))
                               (if pidx
                                   (push (cons :param pidx) specs)
                                   (multiple-value-bind (cp cv) (const-initform-p ex)
                                     (if cp
                                         (push (cons :const cv) specs)
                                         (setf bok nil))))))
                           (when bok
                             (setf (gethash fname *compile-struct-constructors*)
                                   (list :boa sname nslots (length ll) (nreverse specs))))))))))))))))
      ((and (consp fname) (sym-named-p (car fname) "SETF")
            (= (length fname) 2) (symbolp (second fname)))
       (let ((acc (second fname)))
         (remhash acc *compile-struct-setters*)
         (when (and (= (length ll) 2)
                    (symbolp (first ll)) (symbolp (second ll))
                    (not (member (first ll) '(&optional &rest &key &aux)))
                    (not (member (second ll) '(&optional &rest &key &aux)))
                    (= (length body-forms) 1))
           (let ((v (first ll))
                 (x (second ll))
                 (f (first body-forms)))
             (when (and (consp f) (sym-named-p (car f) "%INST-SET")
                        (= (length f) 4) (eq (second f) x)
                        (integerp (third f)) (>= (third f) 0)
                        (eq (fourth f) v))
               (setf (gethash acc *compile-struct-setters*) (third f))))))))))

;;; ============================================================================
;;; Lexical Environment Structures
;;; ============================================================================

(defstruct var-binding
  name
  kind          ; :local | :cell | :env | :env-cell | :special | :symbol-macro
  var-id        ; integer var-id (for :local) or env index (for :env/:env-cell)
  val           ; ir-val (for :cell holder or immutable)
  type          ; declared compiler type keyword
  expansion     ; for :symbol-macro
  owner-fn)     ; owning ir-func

(defstruct fn-binding
  name
  kind          ; :local | :closure
  ir-fn         ; target ir-func (for :local)
  var-binding   ; var-binding holding closure value (for :closure)
  min-args
  max-args
  cap-names)    ; list of outer var symbols passed as extra args for :local

(defstruct block-binding
  name
  target-bb     ; exit basic block
  result-var-id ; local var-id receiving return value
  owner-fn
  escaping-p
  tag-val       ; runtime tag value if escaping
  bind-depth    ; dynamic bind depth at block entry
  unwind-depth  ; unwind stack depth at block entry
  (uwp-depth 0) ; unwind-protect depth at block entry
  tail-p)       ; true if block itself is in tail position (enables mv & TCO return-from!)

(defstruct tagbody-binding
  owner-fn
  escaping-p
  tags          ; alist: (tag . bb)
  tag-vals      ; alist: (tag . index) if escaping
  tag-sym       ; lexical var holding runtime tag cons if escaping
  bind-depth
  unwind-depth
  (uwp-depth 0))

(defstruct (comp-env
             (:constructor make-comp-env)
             (:constructor %make-comp-env
                 (vars fns macros blocks tagbodies specials types notinline
                  speed safety debug bind-depth unwind-depth uwp-depth
                  cur-fn cur-bb)))
  (vars nil)        ; list of var-binding
  (fns nil)         ; list of fn-binding
  (macros nil)      ; alist (sym . expander-fn)
  (blocks nil)      ; list of block-binding
  (tagbodies nil)   ; list of tagbody-binding
  (specials nil)    ; list of symbols declared special in scope
  (types nil)       ; alist (sym . compiler-type)
  (notinline (car *compile-notinline*))   ; list of function names declared notinline in scope
  (speed 2)
  (safety 1)
  (debug 1)
  (bind-depth 0)
  (unwind-depth 0)
  (uwp-depth 0)
  (cur-fn nil)
  (cur-bb nil))

(defun copy-env (env &key (vars (comp-env-vars env))
                          (fns (comp-env-fns env))
                          (macros (comp-env-macros env))
                          (blocks (comp-env-blocks env))
                          (tagbodies (comp-env-tagbodies env))
                          (specials (comp-env-specials env))
                          (types (comp-env-types env))
                          (notinline (comp-env-notinline env))
                          (speed (comp-env-speed env))
                          (safety (comp-env-safety env))
                          (debug (comp-env-debug env))
                          (bind-depth (comp-env-bind-depth env))
                          (unwind-depth (comp-env-unwind-depth env))
                          (uwp-depth (comp-env-uwp-depth env))
                          (cur-fn (comp-env-cur-fn env))
                          (cur-bb (comp-env-cur-bb env)))
  (declare (optimize (speed 3) (safety 0)))
  (%make-comp-env vars fns macros blocks tagbodies specials types notinline
                  speed safety debug bind-depth unwind-depth uwp-depth
                  cur-fn cur-bb))

(defun env-with-bb (env bb)
  (declare (optimize (speed 3) (safety 0)))
  (if (eq bb (comp-env-cur-bb env))
      env
      (%make-comp-env (comp-env-vars env)
                      (comp-env-fns env)
                      (comp-env-macros env)
                      (comp-env-blocks env)
                      (comp-env-tagbodies env)
                      (comp-env-specials env)
                      (comp-env-types env)
                      (comp-env-notinline env)
                      (comp-env-speed env)
                      (comp-env-safety env)
                      (comp-env-debug env)
                      (comp-env-bind-depth env)
                      (comp-env-unwind-depth env)
                      (comp-env-uwp-depth env)
                      (comp-env-cur-fn env)
                      bb)))

(defun env-with-var (env vb)
  (declare (optimize (speed 3) (safety 0)))
  (%make-comp-env (cons vb (comp-env-vars env))
                  (comp-env-fns env)
                  (comp-env-macros env)
                  (comp-env-blocks env)
                  (comp-env-tagbodies env)
                  (comp-env-specials env)
                  (let* ((types (comp-env-types env))
                         (prior (assoc (var-binding-name vb) types)))
                    (if (and prior (not (eq (cdr prior) (var-binding-type vb))))
                        (acons (var-binding-name vb) (var-binding-type vb) types)
                        types))
                  (comp-env-notinline env)
                  (comp-env-speed env)
                  (comp-env-safety env)
                  (comp-env-debug env)
                  (comp-env-bind-depth env)
                  (comp-env-unwind-depth env)
                  (comp-env-uwp-depth env)
                  (comp-env-cur-fn env)
                  (comp-env-cur-bb env)))

(defun env-find-var (env sym)
  (declare (optimize (speed 3) (safety 0)))
  (dolist (vb (comp-env-vars env))
    (when (eq (var-binding-name vb) sym)
      (return vb))))

(defun check-fn-binding (fb)
  (when (eq (fn-binding-kind fb) :unavailable)
    (error 'cl-user::simple-program-error
           :format-control "Local function ~S is unavailable during macro expansion"
           :format-arguments (list (fn-binding-name fb))))
  fb)

(defun env-find-fn (env name)
  (declare (optimize (speed 3) (safety 0)))
  (let ((fns (comp-env-fns env)))
    (when fns
      (if (symbolp name)
          (dolist (fb fns)
            (when (eq (fn-binding-name fb) name)
              (return (check-fn-binding fb))))
          (dolist (fb fns)
            (when (equal (fn-binding-name fb) name)
              (return (check-fn-binding fb))))))))

(defun env-find-block (env name)
  (declare (optimize (speed 3) (safety 0)))
  (dolist (bb (comp-env-blocks env))
    (when (eq (block-binding-name bb) name)
      (return bb))))

(defun env-find-tag (env tag)
  (declare (optimize (speed 3) (safety 0)))
  (dolist (tb (comp-env-tagbodies env))
    (dolist (pair (tagbody-binding-tags tb))
      (when (eql (car pair) tag)
        (return-from env-find-tag (values tb (cdr pair))))))
  (values nil nil))

(defun env-special-p (env sym)
  (declare (optimize (speed 3) (safety 0)))
  (or (let ((sp (comp-env-specials env)))
        (when sp
          (dolist (s sp)
            (when (eq s sym) (return t)))))
      (gethash sym *compile-specials*)
      #+col
      (and *jit-runtime-mode*
           (symbolp sym)
           (/= (logand (cl-user::%sym-flags sym) 1) 0))))

(defun check-symbol-macro-binding (name env decls)
  (when (or (constantp name) (env-special-p env name)
            (some (lambda (d) (and (consp d) (eq (car d) 'special) (member name (cdr d)))) decls))
    (error 'program-error)))

(defun env-var-type (env sym &optional outer-env)
  ;; A new binding can only inherit declarations introduced in its own scope.
  (let ((limit (and outer-env (comp-env-types outer-env))))
    (loop for tail on (comp-env-types env) until (eq tail limit)
          when (eq (caar tail) sym) return (cdar tail)
          finally (return :top))))

;;; ============================================================================
;;; Declaration Parsing
;;; ============================================================================

(defun split-declarations-and-body (forms &optional allow-docstring)
  "Return (values declarations docstring body)."
  (declare (optimize (speed 3) (safety 0)))
  (let ((decls nil)
        (doc nil)
        (rest forms))
    (loop while rest do
      (let ((f (car rest)))
        (cond
          ((and (consp f) (sym-named-p (car f) "DECLARE"))
           (setf decls (nconc decls (copy-list (cdr f))))
           (setf rest (cdr rest)))
          ((and allow-docstring (stringp f) (null doc) (cdr rest))
           (setf doc f)
           (setf rest (cdr rest)))
          (t (return)))))
    (values decls doc rest)))

(defun hide-special-lexicals (env)
  (let ((specials (comp-env-specials env)))
    (if specials
        (copy-env env :vars (remove-if (lambda (vb) (member (var-binding-name vb) specials))
                                       (comp-env-vars env)))
        env)))

(defun apply-declarations (env decls &optional defer-specials)
  "Return a new comp-env reflecting DECLS (special, type, optimize, inline, etc.)."
  (declare (optimize (speed 3) (safety 0)))
  (when (null decls)
    (return-from apply-declarations (if (comp-env-specials env) (copy-env env :specials nil) env)))
  (let ((specials nil)
        (types (comp-env-types env))
        (notinline (comp-env-notinline env))
        (speed (comp-env-speed env))
        (safety (comp-env-safety env))
        (debug (comp-env-debug env)))
    (dolist (d decls)
      (when (consp d)
        (let ((head (sym-kw (car d))))
          (case head
            (:special
             (dolist (s (cdr d)) (pushnew s specials)))
            (:type
             (let ((ty (parse-cl-type (second d))))
               (dolist (v (cddr d))
                 (push (cons v ty) types))))
            ((:fixnum :double-float :single-float :integer :simple-vector
              :string :simple-string :simple-base-string :character :cons :list)
             (let ((ty (parse-cl-type (car d))))
               (dolist (v (cdr d))
                 (push (cons v ty) types))))
            (:optimize
             (dolist (q (cdr d))
               (let ((k (if (consp q) (sym-kw (car q)) (sym-kw q)))
                     (v (if (consp q) (second q) 3)))
                 (case k
                   (:speed (setf speed v))
                   (:safety (setf safety v))
                   (:debug (setf debug v))))))
            (:notinline
             (dolist (fn-name (cdr d))
               (pushnew fn-name notinline :test #'equal)))
            (:inline
             (dolist (fn-name (cdr d))
               (setf notinline (remove fn-name notinline :test #'equal))))
            ((:ignore :ignorable :dynamic-extent :ftype)
             nil)))))
    (let ((new-env (copy-env env :specials specials :types types :notinline notinline
                             :speed speed :safety safety :debug debug)))
      (if defer-specials new-env (hide-special-lexicals new-env)))))

;;; ============================================================================
;;; Macroexpansion
;;; ============================================================================

(defun global-symbol-macros-p ()
  #+col
  (when *jit-runtime-mode*
    (return-from global-symbol-macros-p (cl-user::%global-symbol-macros-p)))
  (plusp (hash-table-count *compile-symbol-macros*)))

(defun global-symbol-macro (name)
  #+col
  (when *jit-runtime-mode*
    (return-from global-symbol-macro (cl-user::%symbol-macro-expansion name)))
  (gethash name *compile-symbol-macros*))

(defun env-has-symbol-macros-p (env)
  (declare (optimize (speed 3) (safety 0)))
  (when env
    (let ((globals (global-symbol-macros-p)))
      (dolist (vb (comp-env-vars env) nil)
        (when (or (eq (var-binding-kind vb) :symbol-macro)
                  (and globals (nth-value 1 (global-symbol-macro (var-binding-name vb)))))
          (return t))))))

(defun comp-env->macro-env (env)
  "Convert compiler COMP-ENV into a runtime :%COL-ENV list understood by
CL:MACRO-FUNCTION, CL:MACROEXPAND-1, CL:MACROEXPAND, and GET-SETF-EXPANSION."
  (when (and *jit-runtime-mode* env)
    (let ((macs (comp-env-macros env))
          (fns (comp-env-fns env))
          (has-sm (env-has-symbol-macros-p env)))
      (when (or macs fns has-sm)
        (let ((sm-alist nil)
              (mac-alist macs))
          (when has-sm
            (let ((rev nil))
              (dolist (vb (comp-env-vars env))
                (let ((name (var-binding-name vb)))
                  (unless (assoc name rev :test #'eq)
                    (push (cons name
                                (if (eq (var-binding-kind vb) :symbol-macro)
                                    (var-binding-expansion vb)
                                    :%shadowed))
                          rev))))
              (setf sm-alist (nreverse rev))))
          (when fns
            (let ((extra nil))
              (dolist (fb fns)
                (let ((fname (fn-binding-name fb)))
                  (when (and (symbolp fname)
                             (not (assoc fname mac-alist :test #'eq)))
                    (push (cons fname nil) extra))))
              (when extra
                (setf mac-alist (nconc (nreverse extra) mac-alist)))))
          (list :%col-env nil mac-alist sm-alist))))))

(defun expand-macro-for-compilation (expander form env)
  (let ((macro-env (comp-env->macro-env env)))
    (if *jit-runtime-mode*
        (handler-case (funcall expander form macro-env)
          (program-error (c) (error c))
          (error (c)
            (let ((message (format nil "Error expanding ~S: ~A" (car form) c)))
              (warn "~A" message)
              `(error 'cl-user::simple-program-error :format-control "~A"
                      :format-arguments (list ,message)))))
        (funcall expander form macro-env))))

(defun col-macroexpand-1 (form env)
  (declare (optimize (speed 3) (safety 0)))
  (cond
    ((consp form)
     (let ((op (car form)))
       (if (symbolp op)
           (let ((local-mac (when (and env (comp-env-macros env))
                              (dolist (pair (comp-env-macros env))
                                (when (eq (car pair) op) (return pair))))))
             (cond
               (local-mac
                (values (expand-macro-for-compilation (cdr local-mac) form env) t))
               ((and env (comp-env-fns env) (env-find-fn env op))
                (values form nil)) ; shadowed by flet/labels
               (t
                (let ((mfn (and *jit-runtime-mode* (cl:macro-function op))))
                  (if mfn
                      (values (expand-macro-for-compilation mfn form env) t)
                      (let ((cm (gethash op *compile-macros*)))
                        (if cm
                            (values (expand-macro-for-compilation cm form env) t)
                            (progn
                              #+sbcl
                              (when (eq op 'sb-int:quasiquote)
                                (return-from col-macroexpand-1 (values (macroexpand-1 form) t)))
                              (values form nil)))))))))
           (values form nil))))
    ((symbolp form)
     (if (or (null form) (eq form t) (keywordp form))
         (values form nil)
         (let ((vb (and env (env-find-var env form))))
           (cond
             ((and vb (eq (var-binding-kind vb) :symbol-macro))
              (values (var-binding-expansion vb) t))
             ((null vb)
              (multiple-value-bind (sm found) (global-symbol-macro form)
                (if found (values sm t) (values form nil))))
             (t (values form nil))))))
    (t (values form nil))))

(defvar *macroexpand-cache* nil) ; nil or (cons ht nil) lazily allocated on first macro expansion
(defvar *fasl-ltv-collector* nil) ; optional hook for COMPILE-FILE load-time-value

(defun assq-eq (key alist)
  (declare (optimize (speed 3) (safety 0)))
  (dolist (pair alist nil)
    (when (eq (car pair) key) (return pair))))

(defvar *macrolet-definition-env* nil)

(defun shadow-function-macros (env defs)
  (if (and env (comp-env-macros env))
      (copy-env env :macros (remove-if (lambda (pair) (assoc (car pair) defs :test #'equal))
                                       (comp-env-macros env)))
      env))

(defun macrolet-definition-env (env)
  (when (and env (or (comp-env-fns env) (comp-env-macros env)))
    (copy-env env :vars nil :blocks nil :tagbodies nil :cur-fn nil :cur-bb nil
              :fns (mapcar (lambda (fb)
                             (make-fn-binding :name (fn-binding-name fb) :kind :unavailable))
                           (comp-env-fns env)))))

(defun get-or-compile-macrolet-macros (form mdefs env)
  "Compile MDEFS for a MACROLET form, caching by FORM in *macroexpand-cache* so
   analysis and compilation passes share the exact same macro list and expansion cache."
  (let* ((cell *macroexpand-cache*)
         (extra (and cell (cdr cell)))
         (cached (and extra (assq-eq form (cdr extra)))))
    (if cached
        (cdr cached)
        (let ((new-macs (if env (comp-env-macros env) nil))
              (sm-bindings (when env
                             (let ((seen nil) (acc nil))
                               (dolist (vb (comp-env-vars env))
                                 (let ((vn (var-binding-name vb)))
                                   (unless (member vn seen :test #'eq)
                                     (push vn seen)
                                     (when (eq (var-binding-kind vb) :symbol-macro)
                                       (push (list vn (var-binding-expansion vb)) acc)))))
                               (nreverse acc)))))
          (dolist (m mdefs)
            (let* ((mname (first m))
                   (mll (second m))
                   (mbody (cddr m))
                   (plain (and (listp mll) (not sm-bindings)
                               (do ((p mll (cdr p))) ((null p) t)
                                 (unless (and (consp p) (symbolp (car p)) (car p)
                                              (not (constantp (car p)))
                                              (not (member (car p) lambda-list-keywords)))
                                   (return nil)))))
                   (lform (if plain
                              (multiple-value-bind (decls doc body) (split-declarations-and-body mbody t)
                                (declare (ignore doc))
                                `(lambda ,mll ,@(when decls `((declare ,@decls))) (block ,mname ,@body)))
                              (make-macro-lambda-form mname mll mbody)))
                   (wrapped (if sm-bindings
                                (multiple-value-bind (decls doc forms)
                                    (split-declarations-and-body (cddr lform) t)
                                  `(lambda ,(second lform)
                                     ,@(when doc (list doc))
                                     ,@(when decls `((declare ,@decls)))
                                     (symbol-macrolet ,sm-bindings ,@forms)))
                                lform))
                   (expander (let ((*macrolet-definition-env* (macrolet-definition-env env)))
                               (compile nil wrapped))))
              (push (cons mname (if plain
                                    (lambda (call env)
                                      (declare (ignore env))
                                      (apply expander (cdr call)))
                                    expander))
                    new-macs)))
          (when cell
            (unless extra
              (setf extra (cons nil nil)
                    (cdr cell) extra))
            (push (cons form new-macs) (cdr extra)))
          new-macs))))

(defun env-symbol-macro-key (env)
  "Return a canonical alist of active (name . expansion) symbol-macros in ENV, or NIL if none."
  (declare (optimize (speed 3) (safety 0)))
  (when (and env (comp-env-vars env))
    (when (env-has-symbol-macros-p env)
      (let ((seen nil)
            (acc nil))
        (dolist (vb (comp-env-vars env))
          (let ((name (var-binding-name vb)))
            (unless (member name seen :test #'eq)
              (push name seen)
              (cond ((eq (var-binding-kind vb) :symbol-macro)
                     (push (cons name (var-binding-expansion vb)) acc))
                    ((nth-value 1 (global-symbol-macro name))
                     (push (cons name :%shadowed) acc))))))
        (nreverse acc)))))

(defun macroexpand-cache-find-bucket (buckets macs sm-key)
  (declare (optimize (speed 3) (safety 0)))
  (dolist (entry buckets nil)
    (let ((k (car entry)))
      (when (and (eq (car k) macs)
                 (if (null sm-key)
                     (null (cdr k))
                     (equal (cdr k) sm-key)))
        (return (cdr entry))))))

(defun macroexpand-cache-get-ht (env)
  (declare (optimize (speed 3) (safety 0)))
  (let ((cell *macroexpand-cache*))
    (when cell
      (let ((macs (and env (comp-env-macros env)))
            (sm-key (env-symbol-macro-key env)))
        (if (and (null macs) (null sm-key))
            (car cell)
            (let ((extra (cdr cell)))
              (and extra (macroexpand-cache-find-bucket (car extra) macs sm-key))))))))

(defun macroexpand-cache-put (env form cur)
  (declare (optimize (speed 3) (safety 0)))
  (let ((cell *macroexpand-cache*))
    (when cell
      (let ((macs (and env (comp-env-macros env)))
            (sm-key (env-symbol-macro-key env)))
        (if (and (null macs) (null sm-key))
            (let ((ht (car cell)))
              (unless ht
                (setf ht (make-hash-table :test 'eq)
                      (car cell) ht))
              (setf (gethash form ht) cur))
            (let* ((extra (or (cdr cell)
                              (setf (cdr cell) (cons nil nil))))
                   (ht (macroexpand-cache-find-bucket (car extra) macs sm-key)))
              (unless ht
                (setf ht (make-hash-table :test 'eq))
                (push (cons (cons macs sm-key) ht) (car extra)))
              (setf (gethash form ht) cur)))))))

(defun col-macroexpand (form env)
  (declare (optimize (speed 3) (safety 0)))
  (when (or (null form) (eq form t) (numberp form) (characterp form)
            (stringp form) (keywordp form))
    (return-from col-macroexpand (values form nil)))
  (if (consp form)
      (let ((op (car form)))
        (unless (symbolp op)
          (return-from col-macroexpand (values form nil)))
        ;; 1. Local macrolet?
        (when (and env (comp-env-macros env))
          (let ((lm (dolist (pair (comp-env-macros env))
                      (when (eq (car pair) op) (return pair)))))
            (when lm
              (let ((ht (macroexpand-cache-get-ht env)))
                (when ht
                  (multiple-value-bind (cached hit) (gethash form ht)
                    (when hit
                      (return-from col-macroexpand (values cached t))))))
              (let ((cur (expand-macro-for-compilation (cdr lm) form env)))
                (loop
                  (multiple-value-bind (new ex) (col-macroexpand-1 cur env)
                    (unless ex
                      (macroexpand-cache-put env form cur)
                      (return-from col-macroexpand (values cur t)))
                    (setf cur new)))))))
        ;; 2. Shadowed by local flet/labels?
        (when (and env (comp-env-fns env) (env-find-fn env op))
          (return-from col-macroexpand (values form nil)))
        ;; 3. Global macro?
        (let ((mfn (or (and *jit-runtime-mode* (cl:macro-function op))
                       (gethash op *compile-macros*))))
          (unless mfn
            #+sbcl
            (when (eq op 'sb-int:quasiquote)
              (let ((cur (macroexpand-1 form)))
                (loop
                  (multiple-value-bind (new ex) (col-macroexpand-1 cur env)
                    (unless ex (return-from col-macroexpand (values cur t)))
                    (setf cur new)))))
            (return-from col-macroexpand (values form nil)))
          ;; Actual macro! Consult/populate lazy *macroexpand-cache*.
          ;; Note: local macrolet/flet shadowing of OP was already checked above.
          (let ((ht (macroexpand-cache-get-ht env)))
            (when ht
              (multiple-value-bind (cached hit) (gethash form ht)
                (when hit
                  (return-from col-macroexpand (values cached t)))))
            (let ((cur (expand-macro-for-compilation mfn form env)))
              (loop
                (multiple-value-bind (new ex) (col-macroexpand-1 cur env)
                  (unless ex
                    (macroexpand-cache-put env form cur)
                    (return-from col-macroexpand (values cur t)))
                  (setf cur new)))))))
      (loop with cur = form
            do (multiple-value-bind (next expanded) (col-macroexpand-1 cur env)
                 (unless expanded (return (values cur (not (eq cur form)))))
                 (setf cur next)))))

(defvar *compiler-macro-depth* 0)
(defvar *compiler-macro-cache* nil)

(defun env-notinline-p (env fn-name)
  (declare (optimize (speed 3) (safety 0)))
  (and env
       (comp-env-notinline env)
       (member fn-name (comp-env-notinline env) :test #'equal)
       t))

(defun try-compiler-macroexpand (form env)
  "Expand a global compiler macro for FORM if applicable and not NOTINLINE."
  (declare (optimize (speed 3) (safety 0)))
  (when (and *jit-runtime-mode*
             (< (the fixnum *compiler-macro-depth*) 32)
             (consp form)
             (symbolp (car form)))
    (let* ((target (second form))
           (op (if (and (eq (car form) 'funcall) (consp target) (eq (car target) 'function)
                        (null (cddr target)) (consp (second target)) (eq (car (second target)) 'setf)
                        (consp (cdr (second target))) (symbolp (second (second target)))
                        (null (cddr (second target))))
                   (second target) (car form))))
      (unless (or (and env (comp-env-fns env)
                       (or (env-find-fn env (car form)) (env-find-fn env op)))
                  (env-notinline-p env op)
                  (and (not (eq op (car form))) (env-notinline-p env (car form))))
        (let ((cmf (cl:compiler-macro-function op)))
          (when cmf
            (let* ((cell *compiler-macro-cache*)
                   (ht (and cell (car cell))))
              (when ht
                (multiple-value-bind (cached hit) (gethash form ht)
                  (when hit
                    (return-from try-compiler-macroexpand
                      (if (eq cached form) (values form nil) (values cached t))))))
              (let ((expanded (funcall cmf form (comp-env->macro-env env))))
                (when cell
                  (unless ht
                    (setf ht (make-hash-table :test 'eq)
                          (car cell) ht))
                  (setf (gethash form ht) expanded))
                (unless (eq expanded form)
                  (return-from try-compiler-macroexpand (values expanded t))))))))))
  (values form nil))

;;; ============================================================================
;;; Lambda List Parser
;;; ============================================================================

(defstruct parsed-ll
  (req nil)       ; list of symbols
  (opt nil)       ; list of (var init svar)
  (rest nil)      ; symbol or nil
  (key nil)       ; list of (kw var init svar)
  (key-p nil)     ; true if &key present
  (allow-other-keys-p nil)
  (aux nil))      ; list of (var init)

(defun parse-ordinary-lambda-list (ll)
  (let ((res (make-parsed-ll))
        (state :req))
    (flet ((invalid () (error 'program-error))
           (var-p (v) (and (symbolp v) v (not (eq v t)) (not (keywordp v))
                           (not (member v lambda-list-keywords)))))
      (do ((tail ll (cdr tail))) ((null tail))
        (unless (consp tail) (invalid))
        (let ((item (car tail)))
          (cond
            ((eq item '&optional)
             (unless (eq state :req) (invalid))
             (setf state :opt))
            ((eq item '&rest)
             (unless (member state '(:req :opt)) (invalid))
             (setf state :rest))
            ((eq item '&key)
             (unless (member state '(:req :opt :after-rest)) (invalid))
             (setf state :key (parsed-ll-key-p res) t))
            ((eq item '&allow-other-keys)
             (unless (eq state :key) (invalid))
             (setf state :after-keys (parsed-ll-allow-other-keys-p res) t))
            ((eq item '&aux)
             (when (member state '(:rest :aux)) (invalid))
             (setf state :aux))
            (t
             (when (member state '(:after-rest :after-keys)) (invalid))
             (let* ((spec (if (consp item) item (list item)))
                    (var (first spec)))
               (when (and (consp item) (member state '(:req :rest))) (invalid))
               (unless (and (listp (cdr spec))
                            (listp (cddr spec))
                            (or (null (cddr spec))
                                (and (not (eq state :aux)) (null (cdddr spec))
                                     (var-p (third spec)))))
                 (invalid))
               (let ((key (and (eq state :key)
                               (if (consp var)
                                   (progn
                                     (unless (and (symbolp (first var)) (consp (cdr var))
                                                  (null (cddr var))) (invalid))
                                     (prog1 (first var) (setf var (second var))))
                                   (when (symbolp var) (intern (symbol-name var) :keyword))))))
                 (unless (var-p var) (invalid))
                 (ecase state
                   (:req (push var (parsed-ll-req res)))
                   (:rest (setf (parsed-ll-rest res) var state :after-rest))
                   (:opt (push (list var (second spec) (third spec)) (parsed-ll-opt res)))
                   (:key (push (list key var (second spec) (third spec)) (parsed-ll-key res)))
                   (:aux (push (list var (second spec)) (parsed-ll-aux res))))))))))
      (when (eq state :rest) (invalid)))
    (setf (parsed-ll-req res) (nreverse (parsed-ll-req res))
          (parsed-ll-opt res) (nreverse (parsed-ll-opt res))
          (parsed-ll-key res) (nreverse (parsed-ll-key res))
          (parsed-ll-aux res) (nreverse (parsed-ll-aux res)))
    res))

;;; ============================================================================
;;; Free Variable & Mutation Analysis (for Optimal Flat Closures)
;;; ============================================================================

(defun single-valued-fallthrough-p (form env)
  (let ((exp (col-macroexpand form env)))
    (cond ((atom exp) t)
          ((member (car exp) '(quote return-from go throw)) t)
          ((eq (car exp) 'if)
           (and (single-valued-fallthrough-p (third exp) env)
                (single-valued-fallthrough-p (fourth exp) env)))
          ((eq (car exp) 'progn) (single-valued-fallthrough-p (car (last (cdr exp))) env)))))

(defun literal-return-p (form)
  (let ((v (third form)))
    (and (eq (car form) 'return-from)
         (or (null v) (eq v t) (keywordp v) (numberp v) (characterp v)
             (and (consp v) (eq (car v) 'quote) (consp (cdr v)) (null (cddr v)))))))

(defun analyze-mutated-and-captured (forms env &optional initial-bound)
  "Walk FORMS (already or lazily macroexpanded) and return four hash-tables (or NIL when empty):
   (values mutated-vars captured-vars escaping-blocks escaping-tags)."
  (declare (optimize (speed 3) (safety 0)))
  (let ((mutated nil)
        (captured nil)
        (esc-blocks nil)
        (esc-tags nil)
        (has-catch nil))
    (labels ((find-bind-depth (s lst)
               (dolist (pair lst nil)
                 (when (eq (car pair) s) (return (cdr pair)))))
             (env-with-vars (wenv new-vars)
               (if wenv (copy-env wenv :vars new-vars) (make-comp-env :vars new-vars)))
             (env-with-fns (wenv new-fns)
               (if wenv (copy-env wenv :fns new-fns) (make-comp-env :fns new-fns)))
             (env-with-macros (wenv new-macs)
               (if wenv (copy-env wenv :macros new-macs) (make-comp-env :macros new-macs)))
             (shadow-sym-macro-if-needed (wenv var)
               (let ((vb (and wenv (env-find-var wenv var))))
                 (if (or (and vb (eq (var-binding-kind vb) :symbol-macro))
                         (and (null vb) (nth-value 1 (global-symbol-macro var))))
                     (env-with-vars wenv (cons (make-var-binding :name var :kind :local)
                                               (and wenv (comp-env-vars wenv))))
                     wenv)))
             (walk (form bound depth udepth active-blocks wenv &optional direct-protected)
               (declare (type fixnum depth udepth))
               ;; Fast-path self-evaluating literals (skip macroexpand!)
               (when (or (null form) (eq form t) (numberp form) (characterp form)
                         (stringp form) (keywordp form))
                 (return-from walk nil))
               ;; Fast-path multiple-value-bind before macroexpansion (matches compile-form!)
               (let ((orig-op-kw (when (and (consp form) (symbolp (car form)))
                                   (sym-kw (car form)))))
                 (when (eq orig-op-kw :multiple-value-bind)
                   (let ((vars (second form))
                         (vform (third form))
                         (body (cdddr form)))
                     (walk vform bound depth udepth active-blocks wenv)
                     (multiple-value-bind (decls doc b) (split-declarations-and-body body)
                       (declare (ignore decls doc))
                       (let ((nb bound)
                             (nw wenv))
                         (dolist (v vars)
                           (push (cons v depth) nb)
                           (setf nw (shadow-sym-macro-if-needed nw v)))
                         (dolist (f b) (walk f nb depth udepth active-blocks nw)))))
                   (return-from walk nil))
                 (let ((exp (col-macroexpand form wenv)))
                   (cond
                     ((symbolp exp)
                      (when (> depth 0)
                        (let ((bd (find-bind-depth exp bound)))
                          (when (and bd (< (the fixnum bd) depth))
                            (unless captured
                              (setf captured (make-hash-table :test 'eq)))
                            (setf (gethash exp captured) t)))))
                     ((atom exp) nil)
                     ((not (symbolp (car exp)))
                      ;; ((lambda ...) args...)
                      (walk (car exp) bound depth udepth active-blocks wenv)
                      (dolist (a (cdr exp)) (walk a bound depth udepth active-blocks wenv)))
                     (t
                      (let ((op (if (eq exp form) orig-op-kw (sym-kw (car exp)))))
                        (case op
                          (:quote nil)
                          ((:if :progn)
                           (dolist (f (cdr exp))
                             (walk f bound depth udepth active-blocks wenv direct-protected)))
                          (:load-time-value (walk (second exp) nil 0 0 nil wenv))
                          (:setq
                           (loop for (v val) on (cdr exp) by #'cddr do
                             (multiple-value-bind (exp-v is-sm) (col-macroexpand-1 v wenv)
                               (if is-sm
                                   (walk (list 'setf exp-v val) bound depth udepth active-blocks wenv)
                                   (progn
                                     (unless mutated
                                       (setf mutated (make-hash-table :test 'eq)))
                                     (setf (gethash v mutated) t)
                                     (when (> depth 0)
                                       (let ((bd (find-bind-depth v bound)))
                                         (when (and bd (< (the fixnum bd) depth))
                                           (unless captured
                                             (setf captured (make-hash-table :test 'eq)))
                                           (setf (gethash v captured) t))))
                                     (walk val bound depth udepth active-blocks wenv))))))
                          ((:let :let*)
                           (let ((new-bound bound)
                                 (new-wenv wenv))
                             (dolist (b (second exp))
                               (let ((v (if (consp b) (car b) b))
                                     (init (if (consp b) (second b) nil)))
                                 (walk init (if (eq op :let*) new-bound bound) depth udepth active-blocks
                                       (if (eq op :let*) new-wenv wenv))
                                 (when (eq op :let*)
                                   (push (cons v depth) new-bound)
                                   (setf new-wenv (shadow-sym-macro-if-needed new-wenv v)))))
                             (when (eq op :let)
                               (dolist (b (second exp))
                                 (let ((v (if (consp b) (car b) b)))
                                   (push (cons v depth) new-bound)
                                   (setf new-wenv (shadow-sym-macro-if-needed new-wenv v)))))
                             (multiple-value-bind (decls doc body)
                                 (split-declarations-and-body (cddr exp))
                               (declare (ignore decls doc))
                               (dolist (f body) (walk f new-bound depth udepth active-blocks new-wenv)))))
                          (:symbol-macrolet
                           (let ((new-vars (if wenv (comp-env-vars wenv) nil)))
                             (dolist (b (second exp))
                               (push (make-var-binding :name (first b) :kind :symbol-macro
                                                       :expansion (second b))
                                     new-vars))
                             (let ((new-wenv (env-with-vars wenv new-vars)))
                               (multiple-value-bind (decls doc body)
                                   (split-declarations-and-body (cddr exp))
                                 (declare (ignore decls doc))
                                 (dolist (f body) (walk f bound depth udepth active-blocks new-wenv))))))
                          (:macrolet
                           (let* ((new-macs (get-or-compile-macrolet-macros exp (second exp) wenv))
                                  (new-wenv (env-with-macros wenv new-macs)))
                             (multiple-value-bind (decls doc body)
                                 (split-declarations-and-body (cddr exp))
                               (declare (ignore decls doc))
                               (dolist (f body) (walk f bound depth udepth active-blocks new-wenv)))))
                          (:function
                           (let ((fspec (second exp)))
                             (when (and (consp fspec) (sym-named-p (car fspec) "LAMBDA"))
                               (walk-lambda (second fspec) (cddr fspec) bound (+ depth 1) active-blocks wenv))))
                          (:lambda
                           (walk-lambda (second exp) (cddr exp) bound (+ depth 1) active-blocks wenv))
                          ((:flet :labels)
                           (let* ((inner-bound bound)
                                  (new-fns (if wenv (comp-env-fns wenv) nil)))
                             (dolist (fd (second exp))
                               (push (make-fn-binding :name (first fd) :kind :local) new-fns))
                             (let* ((body-wenv (env-with-fns (shadow-function-macros wenv (second exp)) new-fns))
                                    (fn-wenv (if (eq op :labels) body-wenv wenv)))
                               (dolist (fd (second exp))
                                 (let ((fn-bname (if (consp (first fd)) (second (first fd)) (first fd))))
                                   (walk-lambda (second fd) (cddr fd) inner-bound (+ depth 1)
                                                active-blocks fn-wenv (list fn-bname (+ depth 1) 0))))
                               (multiple-value-bind (decls doc body)
                                   (split-declarations-and-body (cddr exp))
                                 (declare (ignore decls doc))
                                 (dolist (f body) (walk f bound depth udepth active-blocks body-wenv))))))
                          (:block
                           (let ((nb (cons (list (second exp) depth udepth) active-blocks)))
                             (dolist (f (cddr exp)) (walk f bound depth udepth nb wenv))))
                          (:return-from
                           (let* ((bname (second exp))
                                  (entry (dolist (e active-blocks nil)
                                           (when (eq (car e) bname) (return e)))))
                             (when (if entry
                                       (or (> depth (the fixnum (second entry)))
                                           (and (> udepth (the fixnum (third entry)))
                                                (not (and (= udepth (1+ (the fixnum (third entry))))
                                                          direct-protected (literal-return-p exp)))))
                                       (or (> depth 0) (> udepth 0)))
                               (unless esc-blocks
                                 (setf esc-blocks (make-hash-table :test 'eq)))
                               (setf (gethash bname esc-blocks) t)))
                           (when (cddr exp) (walk (third exp) bound depth udepth active-blocks wenv)))
                          (:tagbody
                           (let ((nb active-blocks))
                             (dolist (item (cdr exp))
                               (when (or (symbolp item) (integerp item))
                                 (push (list (cons :tag item) depth udepth) nb)))
                             (dolist (item (cdr exp))
                               (when (consp item) (walk item bound depth udepth nb wenv)))))
                          (:go
                           (let* ((tname (second exp))
                                  (entry (dolist (e active-blocks nil)
                                           (when (and (consp (car e))
                                                      (eq (caar e) :tag)
                                                      (eql (cdar e) tname))
                                             (return e)))))
                             (when (if entry
                                       (or (> depth (the fixnum (second entry)))
                                           (> udepth (the fixnum (third entry))))
                                       (or (> depth 0) (> udepth 0)))
                               (unless esc-tags
                                 (setf esc-tags (make-hash-table :test 'eql)))
                               (setf (gethash tname esc-tags) t))))
                          (:unwind-protect
                           ;; Protected form executes at udepth+1; cleanup forms compile as a closure (depth+1)!
                           (walk (second exp) bound depth (+ udepth 1) active-blocks wenv t)
                           (dolist (f (cddr exp)) (walk f bound (+ depth 1) 0 active-blocks wenv)))
                          (:progv
                           (walk (second exp) bound depth udepth active-blocks wenv)
                           (walk (third exp) bound depth udepth active-blocks wenv)
                           (dolist (f (cdddr exp)) (walk f bound depth (+ udepth 1) active-blocks wenv)))
                          (:catch
                           (setf has-catch t)
                           (walk (second exp) bound depth udepth active-blocks wenv)
                           (dolist (f (cddr exp)) (walk f bound depth udepth active-blocks wenv)))
                          (:the
                           (walk (third exp) bound depth udepth active-blocks wenv))
                          (:locally
                           (multiple-value-bind (decls doc body)
                               (split-declarations-and-body (cdr exp))
                             (declare (ignore doc))
                             (let ((nw (if decls
                                           (apply-declarations (or wenv (make-comp-env)) decls)
                                           wenv)))
                               (dolist (f body) (walk f bound depth udepth active-blocks nw)))))
                          (:eval-when
                           (dolist (f (cddr exp)) (walk f bound depth udepth active-blocks wenv)))
                          (t
                           (multiple-value-bind (cm-exp cm-p) (try-compiler-macroexpand exp wenv)
                             (if cm-p
                                 (let ((*compiler-macro-depth* (+ (the fixnum *compiler-macro-depth*) 1)))
                                   (walk cm-exp bound depth udepth active-blocks wenv))
                                 (dolist (a (cdr exp)) (walk a bound depth udepth active-blocks wenv))))))))))))
             (walk-lambda (ll body outer-bound depth active-blocks wenv &optional body-block)
               (declare (type fixnum depth))
               (let* ((pll (parse-ordinary-lambda-list ll))
                      (inner outer-bound)
                      (nw wenv))
                 (dolist (r (parsed-ll-req pll))
                   (push (cons r depth) inner)
                   (setf nw (shadow-sym-macro-if-needed nw r)))
                 (dolist (o (parsed-ll-opt pll))
                   (walk (second o) inner depth 0 active-blocks nw)
                   (push (cons (first o) depth) inner)
                   (setf nw (shadow-sym-macro-if-needed nw (first o)))
                   (when (third o)
                     (push (cons (third o) depth) inner)
                     (setf nw (shadow-sym-macro-if-needed nw (third o)))))
                 (when (parsed-ll-rest pll)
                   (push (cons (parsed-ll-rest pll) depth) inner)
                   (setf nw (shadow-sym-macro-if-needed nw (parsed-ll-rest pll))))
                 (dolist (k (parsed-ll-key pll))
                   (walk (third k) inner depth 0 active-blocks nw)
                   (push (cons (second k) depth) inner)
                   (setf nw (shadow-sym-macro-if-needed nw (second k)))
                   (when (fourth k)
                     (push (cons (fourth k) depth) inner)
                     (setf nw (shadow-sym-macro-if-needed nw (fourth k)))))
                 (dolist (a (parsed-ll-aux pll))
                   (walk (second a) inner depth 0 active-blocks nw)
                   (push (cons (first a) depth) inner)
                   (setf nw (shadow-sym-macro-if-needed nw (first a))))
                 (multiple-value-bind (decls doc b) (split-declarations-and-body body t)
                   (declare (ignore decls doc))
                   (let ((blocks (if body-block (cons body-block active-blocks) active-blocks)))
                     (dolist (f b) (walk f inner depth 0 blocks nw)))))))
      (let ((init-b nil))
        (dolist (v initial-bound)
          (push (cons v 0) init-b)
          (setf env (shadow-sym-macro-if-needed env v)))
        (dolist (f forms) (walk f init-b 0 0 nil env)))
      (when (and mutated (or has-catch esc-blocks esc-tags))
        (unless captured (setf captured (make-hash-table :test 'eq)))
        (maphash (lambda (k v)
                   (declare (ignore v))
                   (setf (gethash k captured) t))
                 mutated))
      (values mutated captured esc-blocks esc-tags))))

;;; ============================================================================
;;; Core Expression Lowering -> SSA IR
;;; ============================================================================

(defvar *analysis-active* nil)
(defvar *protected-cleanup* nil)
(defvar *mutated-vars* nil)
(defvar *captured-vars* nil)
(defvar *escaping-blocks* nil)
(defvar *escaping-tags* nil)

(defun emit-const-literal (fn bb obj)
  (declare (optimize (speed 3) (safety 0)))
  (cond
    ((null obj)
     (let ((v (ir-emit fn bb :const-nil :rep :tagged :type :null)))
       (setf (ir-val-const-p v) t (ir-val-const-val v) nil)
       v))
    ((eq obj t)
     (let ((v (ir-emit fn bb :const-t :rep :tagged :type :symbol)))
       (setf (ir-val-const-p v) t (ir-val-const-val v) t)
       v))
    ((and (integerp obj) (<= +col-fixnum-min+ obj +col-fixnum-max+))
     (let ((v (ir-emit fn bb :const-tagged :aux (box-fixnum obj) :rep :tagged :type :fixnum)))
       (setf (ir-val-const-p v) t (ir-val-const-val v) obj)
       v))
    ((characterp obj)
     (let ((v (ir-emit fn bb :const-tagged :aux (box-char (char-code obj))
                       :rep :tagged :type :character)))
       (setf (ir-val-const-p v) t (ir-val-const-val v) obj)
       v))
    ((typep obj 'single-float)
     (let ((v (ir-emit fn bb :const-tagged :aux (box-sfloat (single-to-ieee32 obj))
                       :rep :tagged :type :single-float)))
       (setf (ir-val-const-p v) t (ir-val-const-val v) obj)
       v))
    (t
     (let* ((idx (ir-add-const fn obj))
            (ty (type-of-literal obj))
            (v (ir-emit fn bb :const-pool :aux idx :rep :tagged :type ty)))
       (when (typep obj 'double-float)
         (setf (ir-val-const-p v) t (ir-val-const-val v) obj))
       v))))

(defun recent-bound-literal (fn bb sym)
  ;; Only cross literal loads, lexical reads, and bindings of other known symbols.
  (let ((insns (ir-block-insns bb)))
    (loop for i downfrom (1- (length insns)) to 0
          for insn = (aref insns i)
          do (case (ir-insn-op insn)
               (:bind-special
                (let* ((args (ir-insn-args insn)) (def (ir-val-def (first args))))
                  (unless (and def (eq (ir-insn-op def) :const-pool)) (return nil))
                  (when (eq sym (aref (ir-func-consts fn) (ir-insn-aux def)))
                    (return (and (ir-val-const-p (second args)) (second args))))))
               ((:const-nil :const-t :const-tagged :const-pool :var-get))
               (otherwise (return nil))))))

(defun emit-var-read (env sym)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((fn (comp-env-cur-fn env))
         (bb (comp-env-cur-bb env))
         (vb (env-find-var env sym))
         (decl-ty (env-var-type env sym)))
    (cond
      ((and vb (eq (var-binding-owner-fn vb) fn))
       (let ((ty (if (eq decl-ty :top) (var-binding-type vb) decl-ty)))
         (ecase (var-binding-kind vb)
           (:local
            (ir-emit fn bb :var-get :aux (var-binding-var-id vb) :rep :tagged :type ty))
           (:cell
            (ir-emit fn bb :cell-ref :args (list (var-binding-val vb)) :rep :tagged :type ty))
           (:env
            (ir-emit fn bb :env-ref :aux (var-binding-var-id vb) :rep :tagged :type ty))
           (:env-cell
            (let ((cell (ir-emit fn bb :env-ref :aux (var-binding-var-id vb) :rep :tagged :type :top)))
              (ir-emit fn bb :cell-ref :args (list cell) :rep :tagged :type ty))))))
      ((and vb (not (eq (var-binding-owner-fn vb) fn)))
       ;; Should have been captured into current fn's env by compile-lambda!
       (error "Compiler bug: uncaptured outer variable ~S in ~S" sym (ir-func-name fn)))
      ((keywordp sym)
       (emit-const-literal fn bb sym))
      #+col
      ((and *jit-runtime-mode* (constantp sym) (boundp sym)
            (numberp (symbol-value sym)))
       (emit-const-literal fn bb (symbol-value sym)))
      (t
       (multiple-value-bind (cval found) (gethash sym *compile-constants*)
         (if found
             (emit-const-literal fn bb cval)
             ;; Dynamic/special variable lookup: sym->value
             (or (and (plusp (comp-env-bind-depth env)) (recent-bound-literal fn bb sym))
                 (let ((sym-val (emit-const-literal fn bb sym)))
                   (ir-emit fn bb (if (> (comp-env-safety env) 0) :checked-sym-val :sym-val)
                            :args (list sym-val) :aux sym
                            :rep :tagged :type decl-ty)))))))))

(defun emit-var-write (env sym val)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((fn (comp-env-cur-fn env))
         (bb (comp-env-cur-bb env))
         (vb (env-find-var env sym)))
    (cond
      ((and vb (eq (var-binding-owner-fn vb) fn))
       (let ((decl-ty (var-binding-type vb))
             (def (ir-val-def val)))
         (when (and (not (eq decl-ty :top))
                    (not (ir-val-const-p val))
                    def
                    (eq (ir-insn-block def) bb)
                    (not (member (ir-insn-op def) '(:phi :arg :arg-dyn :opt-arg :nargs :arg-dyn-idx :var-get)))
                    (or (eq (ir-val-type val) :top)
                        (type-subtypep decl-ty (ir-val-type val))))
           (setf (ir-val-type val) decl-ty)))
       (ecase (var-binding-kind vb)
         (:local
          (ir-emit fn bb :var-set :args (list val) :aux (var-binding-var-id vb) :has-dst nil))
         (:cell
          (ir-emit fn bb :cell-set :args (list (var-binding-val vb) val) :has-dst nil))
         (:env-cell
          (let ((cell (ir-emit fn bb :env-ref :aux (var-binding-var-id vb) :rep :tagged :type :top)))
            (ir-emit fn bb :cell-set :args (list cell val) :has-dst nil)))))
      (t
       (when (or (null sym) (eq sym t) (keywordp sym))
         (error "Cannot assign to constant symbol ~S" sym))
       (let ((sym-val (emit-const-literal fn bb sym)))
         (ir-emit fn bb :sym-set-val :args (list sym-val val) :has-dst nil))))
    val))

(defun new-local-var-id (fn)
  (declare (optimize (speed 3) (safety 0)))
  (let ((id (ir-func-next-var-id fn)))
    (declare (type fixnum id))
    (setf (ir-func-next-var-id fn) (+ id 1))
    id))

(defun bind-new-var (env sym init-val &key (decl-type :top) force-special)
  "Create a new binding for SYM initialized to INIT-VAL.
   Returns (values new-env special-bound-p)."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((fn (comp-env-cur-fn env))
         (bb (comp-env-cur-bb env))
         (is-special (or force-special (env-special-p env sym))))
    (cond
      (is-special
       (let ((sym-v (emit-const-literal fn bb sym)))
         (ir-emit fn bb :bind-special :args (list sym-v init-val) :has-dst nil)
         (values (copy-env env
                           :vars (remove sym (comp-env-vars env) :key #'var-binding-name)
                           :bind-depth (1+ (comp-env-bind-depth env)))
                 t)))
      ((and *captured-vars* (gethash sym *captured-vars*)
            *mutated-vars* (gethash sym *mutated-vars*))
       (let* ((cell (ir-emit fn bb :cell-make :args (list init-val) :rep :tagged :type :top))
              (vb (make-var-binding :name sym :kind :cell :val cell
                                    :type decl-type :owner-fn fn)))
         (values (env-with-var env vb) nil)))
      (t
       (when (and (not (eq decl-type :top))
                  (not (ir-val-const-p init-val))
                  (or (eq (ir-val-type init-val) :top)
                      (type-subtypep decl-type (ir-val-type init-val))))
         (setf (ir-val-type init-val) decl-type))
       (let* ((eff-type (if (and (eq decl-type :top)
                                 (not (and *mutated-vars* (gethash sym *mutated-vars*))))
                            (ir-val-type init-val)
                            decl-type))
              (vid (new-local-var-id fn))
              (vb (make-var-binding :name sym :kind :local :var-id vid :val init-val
                                    :type eff-type :owner-fn fn)))
         (ir-emit fn bb :var-set :args (list init-val) :aux vid :has-dst nil)
         (values (env-with-var env vb) nil))))))

(defun single-valued-numeric-result-p (v)
  (let ((def (ir-val-def v)))
    (when def
      (case (ir-insn-op def)
        ((:add-generic :sub-generic :mul-generic :div-generic :sqrt-generic
          :logand-generic :logior-generic :logxor-generic :ash-generic :aref-generic :aref2-generic
          :checked-svset :alloc-small-string :alloc-sized-sv :alloc-sized-f64) t)
        (:call-sym (member (ir-insn-aux def) '(cl:sbit cl:float cl:sin cl:cos)))
        (:checked-vector-ref t)
        (:call (let ((callee (ir-val-def (first (ir-insn-args def)))))
                 (and callee (eq (ir-insn-op callee) :sym-setf-fn)
                      (equal (ir-insn-aux callee) '(setf sbit)))))))))

(defun compile-progn (forms env tail-p)
  (declare (optimize (speed 3) (safety 0)))
  (if (null forms)
      (values (emit-const-literal (comp-env-cur-fn env) (comp-env-cur-bb env) nil)
              (comp-env-cur-bb env))
      (let ((cur-bb (comp-env-cur-bb env))
            (last-val nil))
        (loop for tail on forms do
          (let ((is-last (null (cdr tail))))
            (multiple-value-setq (last-val cur-bb)
              (compile-form (car tail) (env-with-bb env cur-bb) (and tail-p is-last)))))
        (values last-val cur-bb))))

;;; ============================================================================
;;; Builtin / Intrinsic Call Lowering (Fast Paths + Low-Level Runtime Primitives)
;;; ============================================================================

(defun primary-value-form (form env)
  (when (and (consp form) (eq (car form) 'multiple-value-prog1) (cdr form))
    (let ((value (gensym)))
      (return-from primary-value-form
        `(let ((,value ,(second form))) ,@(cddr form) ,value))))
  (when (and *jit-runtime-mode* (consp form) (eq (car form) 'cl:round)
             (= (length form) 2)
             (let ((arg (second form)))
               (and (consp arg) (eq (car arg) 'cl:/) (= (length arg) 3)
                    (typep (third arg) '(integer 2 #x3fffffffffffffff))
                    (= (logcount (third arg)) 1)))
             (every (lambda (name)
                      (not (or (env-find-fn env name) (assoc name (comp-env-macros env))
                               (env-notinline-p env name))))
                    '(cl:round cl:/)))
    (return-from primary-value-form (cons 'cl-user::%round-quotient-primary (cdr (second form)))))
  (when (and *jit-runtime-mode* (consp form) (eq (car form) 'cl:round)
             (= (length form) 2) (not (env-find-fn env 'cl:round))
             (not (assoc 'cl:round (comp-env-macros env))) (not (env-notinline-p env 'cl:round)))
    (return-from primary-value-form (cons 'cl-user::%round-unit-primary (cdr form))))
  (if (and *jit-runtime-mode* (consp form) (eq (car form) 'cl:floor)
           (consp (cdr form))
           (or (null (cddr form))
               (and (consp (cddr form)) (null (cdddr form))
                    (or (not (constantp (third form)))
                        (and (rationalp (third form))
                             (consp (second form)) (eq (car (second form)) 'cl:/)
                             (not (env-notinline-p env 'cl:/))))))
           (not (env-find-fn env 'cl:floor))
           (not (assoc 'cl:floor (comp-env-macros env)))
           (not (env-notinline-p env 'cl:floor)))
      (cons 'cl-user::%floor-primary (cdr form))
      form))

(defun compile-args-list (args env)
  (declare (optimize (speed 3) (safety 0)))
  (let ((cur-bb (comp-env-cur-bb env))
        (vals nil))
    (dolist (a args)
      (multiple-value-bind (v next-bb)
          (compile-form (primary-value-form a env) (env-with-bb env cur-bb) nil)
        (push v vals)
        (setf cur-bb next-bb)))
    (values (nreverse vals) cur-bb)))

(defun eq-comparable-const-p (x)
  (or (symbolp x)
      (characterp x)
      (and (integerp x) (<= +col-fixnum-min+ x +col-fixnum-max+))))

(defun form-eq-comparable-const-p (form)
  "Return T if FORM is a constant AST expression guaranteed to be EQ-comparable under EQL."
  (or (null form)
      (eq form t)
      (keywordp form)
      (characterp form)
      (and (integerp form) (<= +col-fixnum-min+ form +col-fixnum-max+))
      (and (consp form) (sym-named-p (car form) "QUOTE") (= (length form) 2)
           (eq-comparable-const-p (second form)))))

(defun const-eq-test-kind (form)
  (when (and (consp form) (= (length form) 2)
             (or (sym-named-p (car form) "FUNCTION")
                 (sym-named-p (car form) "QUOTE"))
             (symbolp (second form)))
    (let ((s (second form)))
      (cond ((eq s 'cl:eq) :eq)
            ((eq s 'cl:eql) :eql)
            (t nil)))))

(defun const-find-test-kind (form)
  (when (and (consp form) (= (length form) 2)
             (or (sym-named-p (car form) "FUNCTION")
                 (sym-named-p (car form) "QUOTE"))
             (symbolp (second form)))
    (let ((s (second form)))
      (cond ((eq s 'cl:eq) :eq)
            ((eq s 'cl:equal) :equal)
            (t nil)))))

(defun const-fn-sym (form env)
  (when (and (consp form) (= (length form) 2)
             (or (sym-named-p (car form) "FUNCTION")
                 (sym-named-p (car form) "QUOTE"))
             (symbolp (second form))
             (not (env-find-fn env (second form))))
    (second form)))

(defun quoted-const-list-p (form)
  (cond
    ((null form) (values t nil))
    ((and (consp form) (sym-named-p (car form) "QUOTE") (= (length form) 2))
     (let ((lst (second form)))
       (let ((fast lst) (slow lst))
         (loop while (consp fast) do
           (setf fast (cdr fast))
           (when (consp fast)
             (setf fast (cdr fast) slow (cdr slow))
             (when (eq slow fast) (return-from quoted-const-list-p (values nil nil)))))
         (if (null fast) (values t lst) (values nil nil)))))
    (t (values nil nil))))

(defun all-eq-comparable-p (lst)
  (let ((cur lst))
    (loop while cur do
      (unless (eq-comparable-const-p (car cur))
        (return-from all-eq-comparable-p nil))
      (setf cur (cdr cur)))
    t))

(defun all-non-empty-symbols-p (lst)
  (let ((cur lst))
    (loop while cur do
      (let ((el (car cur)))
        (unless (and (symbolp el) (> (length (symbol-name el)) 0))
          (return-from all-non-empty-symbols-p nil)))
      (setf cur (cdr cur)))
    t))

(defun emit-symbol-set-dispatch (fn cur-bb xv clst &key hit-bb miss-bb res-vid join-bb)
  "Emit O(log N) first-byte binary dispatch on symbol XV against constant non-empty symbol list CLST."
  (let ((seen (make-hash-table :test 'eq))
        (by-byte (make-hash-table :test 'eql))
        (groups nil))
    (loop for tail on clst do
      (let ((k (car tail)))
        (unless (gethash k seen)
          (setf (gethash k seen) t)
          (let ((b0 (logand (char-code (char (symbol-name k) 0)) #xff)))
            (push (cons k tail) (gethash b0 by-byte))))))
    (maphash (lambda (b0 entries)
               (push (cons b0 (nreverse entries)) groups))
             by-byte)
    (setf groups (sort groups #'< :key #'car))
    (let* ((ng (length groups))
           (gvec (make-array ng))
           (gi 0))
      (dolist (g groups)
        (setf (svref gvec gi) g)
        (incf gi))
      (unless hit-bb
        (setf miss-bb (ir-new-block fn :mem-miss))
        (let ((nv (emit-const-literal fn miss-bb nil)))
          (ir-emit fn miss-bb :var-set :args (list nv) :aux res-vid :has-dst nil)
          (ir-emit fn miss-bb :br :aux join-bb :has-dst nil)))
      (let* ((symp (ir-emit fn cur-bb :symbolp :args (list xv) :rep :tagged :type :symbol))
             (sym-bb (ir-new-block fn :mem-sym))
             (b0-bb (ir-new-block fn :mem-b0)))
        (ir-emit fn cur-bb :cond-br :args (list symp) :aux (cons sym-bb miss-bb) :has-dst nil)
        (let* ((sname (ir-emit fn sym-bb :sym-name :args (list xv) :rep :tagged :type :string))
               (slen (ir-emit fn sym-bb :vlen :args (list sname) :rep :i64 :type :fixnum))
               (z0 (ir-emit fn sym-bb :const-i64 :aux 0 :rep :i64 :type :fixnum)))
          (setf (ir-val-const-p z0) t (ir-val-const-val z0) 0)
          (let ((has-ch (ir-emit fn sym-bb :icmp-bool :args (list slen z0) :aux :>
                                 :rep :tagged :type :symbol)))
            (ir-emit fn sym-bb :cond-br :args (list has-ch) :aux (cons b0-bb miss-bb) :has-dst nil))
          (let ((b0-val (ir-emit fn b0-bb :aref-u8-raw :args (list sname z0) :rep :i64 :type :fixnum)))
            (labels ((emit-leaf (lbb entries)
                       (let ((bb lbb)
                             (p entries))
                         (loop while p do
                           (let* ((entry (car p))
                                  (more (cdr p))
                                  (next-bb (if more (ir-new-block fn :mem-lcmp) miss-bb))
                                  (kv (emit-const-literal fn bb (car entry)))
                                  (eqv (ir-emit fn bb :eq :args (list xv kv)
                                                :rep :tagged :type :symbol)))
                             (if hit-bb
                                 (ir-emit fn bb :cond-br :args (list eqv)
                                          :aux (cons hit-bb next-bb) :has-dst nil)
                                 (let ((hbb (ir-new-block fn :mem-hit)))
                                   (ir-emit fn bb :cond-br :args (list eqv)
                                            :aux (cons hbb next-bb) :has-dst nil)
                                   (let ((tv (emit-const-literal fn hbb (cdr entry))))
                                     (ir-emit fn hbb :var-set :args (list tv) :aux res-vid :has-dst nil)
                                     (ir-emit fn hbb :br :aux join-bb :has-dst nil))))
                             (setf bb next-bb p more)))))
                     (emit-tree (tbb lo hi)
                       (let* ((mid (ash (+ lo hi) -1))
                              (grp (svref gvec mid))
                              (bc (ir-emit fn tbb :const-i64 :aux (car grp) :rep :i64 :type :fixnum)))
                         (setf (ir-val-const-p bc) t (ir-val-const-val bc) (car grp))
                         (let ((eqb (ir-emit fn tbb :icmp-bool :args (list b0-val bc) :aux :=
                                             :rep :tagged :type :symbol))
                               (leaf-bb (ir-new-block fn :mem-leaf)))
                           (if (= lo hi)
                               (progn
                                 (ir-emit fn tbb :cond-br :args (list eqb)
                                          :aux (cons leaf-bb miss-bb) :has-dst nil)
                                 (emit-leaf leaf-bb (cdr grp)))
                               (let ((ne-bb (ir-new-block fn :mem-ne)))
                                 (ir-emit fn tbb :cond-br :args (list eqb)
                                          :aux (cons leaf-bb ne-bb) :has-dst nil)
                                 (emit-leaf leaf-bb (cdr grp))
                                 (if (= lo mid)
                                     (emit-tree ne-bb (1+ mid) hi)
                                     (let ((ltb (ir-emit fn ne-bb :icmp-bool :args (list b0-val bc)
                                                         :aux :< :rep :tagged :type :symbol))
                                           (left-bb (ir-new-block fn :mem-lt))
                                           (right-bb (ir-new-block fn :mem-gt)))
                                       (ir-emit fn ne-bb :cond-br :args (list ltb)
                                                :aux (cons left-bb right-bb) :has-dst nil)
                                       (emit-tree left-bb lo (1- mid))
                                       (emit-tree right-bb (1+ mid) hi)))))))))
              (emit-tree b0-bb 0 (1- ng)))))))))

(defun match-eq-member-const-list (form env)
  "If FORM is (member x '(k1 ... kN) [:test #'eq/'eql]) with 1 <= N <= 128 eq-comparable constants,
   return (values x-form const-list)."
  (when (and (consp form) (eq (car form) 'cl:member)
             (not (env-find-fn env 'cl:member)))
    (let* ((args (cdr form))
           (n (length args))
           (test-kind (cond
                        ((= n 2) :eql)
                        ((and (= n 4) (eq (third args) :test))
                         (const-eq-test-kind (fourth args)))
                        (t nil))))
      (when test-kind
        (multiple-value-bind (q-ok clst) (quoted-const-list-p (second args))
          (when (and q-ok (consp clst) (<= (length clst) 128)
                     (or (eq test-kind :eq) (all-eq-comparable-p clst)))
            (values (first args) clst)))))))

(defun standard-call-name (form env)
  (let ((name (and (consp form) (eq (car form) 'function) (const-fn-sym form env))))
    (when (and name (not (special-operator-p name)) (not (macro-function name))
               (eq (symbol-package name) (find-package "COMMON-LISP"))
               (not (env-notinline-p env name)) (not (assoc name (comp-env-macros env))))
      name)))

(defun spread-apply-form (helper args env)
  "Spread literal tails directly. A lexical initializer predicts an arity that must be checked at the call."
  (let* ((fn (first args)) (tail (car (last args)))
         (prefix (butlast (cdr args)))
         (binding (and (symbolp tail) (env-find-var env tail)))
         (init (and binding (eq (var-binding-kind binding) :local) (var-binding-val binding)))
         (arity (loop for v = init then (second (ir-insn-args def))
                      for def = (and v (ir-val-def v))
                      for i from 0 to 8
                      unless (and def (eq (ir-insn-op def) :cons))
                        return (and v (ir-val-const-p v) (null (ir-val-const-val v)) i)))
         (name (standard-call-name fn env))
         (callee (if name fn (gensym "FUNCTION"))) (rest (gensym "TAIL"))
         (args-vars (loop repeat (length prefix) collect (gensym "ARG")))
         (done (gensym "SPREAD")) (check (gensym "CHECK")))
    (labels ((call (last-args)
               (let ((actuals (append args-vars last-args)))
                 (if (and name (cdr actuals))
                     (cons name actuals)
                     `(funcall ,callee ,@actuals))))
             (spread (n cell values)
               (if (zerop n)
                   `(when (null ,cell) (return-from ,done ,(call (reverse values))))
                   (let ((arg (gensym "ARG")) (next (gensym "CDR")))
                     `(progn
                        (unless (consp ,cell) (return-from ,check nil))
                        (let ((,arg (car (the cons ,cell))) (,next (cdr (the cons ,cell))))
                          ,(spread (1- n) next (cons arg values))))))))
      (multiple-value-bind (literal list) (quoted-const-list-p tail)
        (let ((bindings (append (unless name (list (list callee fn))) (mapcar #'list args-vars prefix))))
          (cond ((and literal (or (null tail) (eq (car tail) 'quote)) (<= (length list) 8))
                 `(let* ,bindings ,(call (mapcar (lambda (v) (list 'quote v)) list))))
                ((and (consp tail) (eq (car tail) 'cl:list) (<= (length (cdr tail)) 8)
                      (not (env-find-fn env 'cl:list)) (not (assoc 'cl:list (comp-env-macros env)))
                      (not (env-notinline-p env 'cl:list)))
                 `(let* ,bindings ,(call (cdr tail))))
                ((and (eq name 'cl:+) (not (eq helper 'cl:values-list)) (null prefix))
                 `(let ((,rest ,tail))
                    (cond ((consp ,rest) (cl-user::%sum-list (car ,rest) (cdr ,rest)))
                          ((null ,rest) 0)
                          (t (cl-user::%type-error ,rest 'list)))))
                (arity
                 `(let* (,@bindings (,rest ,tail))
                    (block ,done
                      (block ,check ,(spread arity rest nil))
                      ,(if (eq helper 'cl:values-list)
                           `(funcall (function values-list) ,rest)
                           `(funcall (function ,helper) ,callee ,@args-vars ,rest)))))
                ((and (not (eq helper 'cl:values-list)) (consp fn) (eq (car fn) 'function) (<= (length prefix) 1))
                 (cons (if prefix 'cl-user::%apply-one-fn 'cl-user::%apply-list) args))))))))

(defun literal-lambda (form)
  (let ((form (if (and (consp form) (eq (car form) 'function)) (second form) form)))
    (and (consp form) (eq (car form) 'lambda) form)))

(defun inline-curried-call (args env)
  ;; Intermediate calls must only bind lexical parameters and return a lambda.
  ;; Evaluate all actual arguments in the caller's lexical environment.
  (let ((callee (first args)) (groups (list (cdr args))))
    (loop while (and (consp callee) (eq (car callee) 'cl:funcall))
          do (push (cddr callee) groups)
             (setq callee (second callee)))
    (let ((lam (literal-lambda callee)) (actuals nil) (scopes nil))
      (when (and lam (cdr groups) (standard-call-name '(function funcall) env))
        (loop for rest on groups
              for args = (car rest)
              for temps = (loop repeat (length args) collect (gensym "ARG"))
              do (loop for temp in temps for arg in args do (push (list temp arg) actuals))
                 (unless (cdr rest)
                   (let ((body (cons lam temps)))
                     (dolist (scope scopes) (setq body (list 'let scope body)))
                     (return (list 'let (nreverse actuals) body))))
                 (let ((params (second lam)))
                   (unless (and (= (length args) (length params))
                                (every (lambda (p)
                                         (and (symbolp p) (not (constantp p))
                                              (not (member p lambda-list-keywords))
                                              (not (env-special-p env p))))
                                       params)
                                (= (length lam) 3)
                                (literal-lambda (third lam)))
                     (return nil))
                   (push (mapcar #'list params temps) scopes)
                   (setq lam (literal-lambda (third lam)))))))))

(defun explicit-values-p (form env)
  (and (consp form) (eq (car form) 'cl:values)
       (standard-call-name '(function cl:values) env)))

(defun conditional-values-call (callee forms env)
  ;; Capture the callee and prefix before testing the final producer.
  (let* ((last (car (last forms))) (prefix (butlast forms)))
    (when (and (consp last) (eq (car last) 'if) (= (length last) 4)
               (every (lambda (f) (explicit-values-p f env)) prefix)
               (explicit-values-p (third last) env) (explicit-values-p (fourth last) env)
               (consp callee) (eq (car callee) 'function))
      (let* ((fn (gensym "FUNCTION")) (args (loop for f in prefix append (cdr f)))
             (vars (loop repeat (length args) collect (gensym "ARG"))))
        `(let* ((,fn ,callee) ,@(mapcar #'list vars args))
           (if ,(second last)
               (funcall ,fn ,@vars ,@(cdr (third last)))
               (funcall ,fn ,@vars ,@(cdr (fourth last)))))))))

(defun catch-tail-form (form tag)
  (cond ((and (consp form) (eq (car form) 'throw)
              (= (length form) 3) (equal (second form) tag))
         (third form))
        ((and (consp form) (eq (car form) 'unwind-protect))
         (let ((protected (catch-tail-form (second form) tag)))
           (if (eq protected (second form)) form
               (list* 'unwind-protect protected (cddr form)))))
        (t form)))

(defun nontransferring-value-p (form env)
  (or (not (or (symbolp form) (consp form)))
      (member form '(nil t)) (keywordp form)
      (and (consp form) (eq (car form) 'quote) (= (length form) 2))
      (and (symbolp form)
           (let ((binding (env-find-var env form)))
             (and binding (member (var-binding-kind binding) '(:local :cell :env :env-cell)))))))

(defun fixed-multiple-value-call (name forms env)
  (let ((groups nil) (arguments nil) (multiple-p nil))
    (dolist (form forms)
      (let ((op (and (consp form) (symbolp (car form))
                     (standard-call-name (list 'function (car form)) env))))
        (cond ((eq op 'cl:values)
               (let ((bindings nil))
                 (dolist (arg (cdr form))
                   (let ((var (gensym "VALUE")))
                     (push var arguments)
                     (push (list var arg) bindings)))
                 (push (list 'let (nreverse bindings)) groups)))
              ((member op '(floor ceiling round truncate ffloor fceiling fround ftruncate
                            decode-float integer-decode-float))
               (let ((vars (loop repeat (if (member op '(decode-float integer-decode-float)) 3 2)
                                 collect (gensym "VALUE"))))
                 (setq multiple-p t)
                 (dolist (var vars) (push var arguments))
                 (push (list 'multiple-value-bind vars form) groups)))
              (t (return-from fixed-multiple-value-call nil)))))
    (when multiple-p
      (let ((body (cons name (nreverse arguments))))
        (dolist (group groups body) (setq body (append group (list body))))))))

(defun inline-list-map (name args env &optional output-tail)
  (let* ((lambda-form (literal-lambda (first args)))
         (callee (or lambda-form (standard-call-name (first args) env)))
         (lists (cdr args))
         (cursors (loop repeat (length lists) collect (gensym "CURSOR")))
         (first (gensym "FIRST")) (head (gensym "HEAD")) (tail (or output-tail (gensym "TAIL")))
         (cell (gensym "CELL")) (again (gensym "AGAIN")) (done (gensym "DONE"))
         (collect (eq name 'cl:mapcar)))
    (when (and callee lists)
      (let ((call (cons callee (mapcar (lambda (cur) `(car ,cur)) cursors))))
        `(let* ((,first ,(first lists))
                ,@(mapcar #'list cursors (cons first (cdr lists)))
                ,@(when (and collect (not output-tail)) `((,head (cons nil nil)) (,tail ,head))))
           (tagbody
              ,again
              ,@(loop for cur in cursors collect
                      `(unless (consp ,cur)
                         (if (null ,cur) (go ,done) (cl-user::%type-error ,cur 'list))))
              ,(if collect
                   `(let ((,cell (cons ,call nil)))
                      (rplacd ,tail ,cell)
                      (setq ,tail ,cell))
                   call)
              ,@(mapcar (lambda (cur) `(setq ,cur (cdr ,cur))) cursors)
              (go ,again)
              ,done)
           ,(cond (output-tail nil) (collect `(cdr ,head)) (t first)))))))

(defun try-compile-builtin (op-sym args env tail-p)
  "Attempt to lower known CL builtins and %low-level intrinsics directly to SSA IR.
   Returns (values handled-p result-val next-bb)."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((fn (comp-env-cur-fn env))
         (kw (sym-kw op-sym))
         (n (length args)))
    (when (and (member op-sym '(cl:mapcar cl:mapc)) (>= n 2)
               (or (> n 2) (eq op-sym 'cl:mapc) (literal-lambda (first args)))
               (not (env-notinline-p env op-sym)))
      (let ((expansion (inline-list-map op-sym args env)))
        (when expansion
          (multiple-value-bind (v bb) (compile-form expansion env tail-p)
            (return-from try-compile-builtin (values t v bb))))))
    (case kw
      ;; ---- Low-level compiler intrinsics (%...) for writing core CL in CL! ----
      (:%tag-of
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :tag-of :args vs :rep :tagged :type :fixnum) bb)))
      (:%fixnump
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (if (eq (ir-val-type (first vs)) :fixnum)
                         (emit-const-literal fn bb t)
                         (ir-emit fn bb :fixnump :args vs :rep :tagged :type :symbol)) bb)))
      (:%consp
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :consp :args vs :rep :tagged :type :symbol) bb)))
      (:%listp
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :listp :args vs :rep :tagged :type :symbol) bb)))
      (:%symbolp
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :symbolp :args vs :rep :tagged :type :symbol) bb)))
      (:%funcp
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :funcp :args vs :rep :tagged :type :symbol) bb)))
      (:%instancep
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :instancep :args vs :rep :tagged :type :symbol) bb)))
      ((:simple-vector-p :%otherp-wt)
       (when (or (and (= n 1) (eq op-sym 'cl:simple-vector-p))
                 (and (= n 2) (eq op-sym 'cl-user::%otherp-wt) (typep (second args) '(integer 0 255))))
         (multiple-value-bind (obj bb) (compile-form (first args) env nil)
           (values t (ir-emit fn bb :other-widetag-p :args (list obj)
                              :aux (if (= n 1) +wt-simple-vector+ (second args)) :type :symbol) bb))))
      (:%otherp
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :otherp :args vs :rep :tagged :type :symbol) bb)))
      (:%charp
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :subtag-eq :args vs :aux +subtag-char+ :rep :tagged :type :symbol) bb)))
      (:%sfloatp
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :subtag-eq :args vs :aux +subtag-sfloat+ :rep :tagged :type :symbol) bb)))
      (:%unboundp
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :eq-imm :args vs :aux +unbound+ :rep :tagged :type :symbol) bb)))
      (:%make-unbound
       (values t (ir-emit fn (comp-env-cur-bb env) :const-tagged :aux +unbound+ :rep :tagged :type :top)
               (comp-env-cur-bb env)))
      (:%make-eof
       (values t (ir-emit fn (comp-env-cur-bb env) :const-tagged :aux +eof+ :rep :tagged :type :top)
               (comp-env-cur-bb env)))
      (:%make-unused
       (values t (ir-emit fn (comp-env-cur-bb env) :const-tagged :aux +subtag-unused+ :rep :tagged :type :top)
               (comp-env-cur-bb env)))
      (:%make-deleted
       (values t (ir-emit fn (comp-env-cur-bb env) :const-tagged :aux +subtag-deleted+ :rep :tagged :type :top)
               (comp-env-cur-bb env)))
      (:%widetag-of
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :widetag-of :args vs :rep :tagged :type :fixnum) bb)))
      (:%hdr-data
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :hdr-data :args vs :rep :tagged :type :fixnum) bb)))
      (:%obj-ref
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :obj-ref :args vs :rep :tagged :type :top) bb)))
      (:%obj-set
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :obj-set :args vs :has-dst nil)
         (values t (third vs) bb)))
      (:%raw-u64-ref
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :raw-u64-ref :args vs :rep :tagged :type :fixnum) bb)))
      (:%raw-u64-set
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :raw-u64-set :args vs :has-dst nil)
         (values t (third vs) bb)))
      (:%bit-word-loop
       (when (and (= n 5) (consp (fifth args)) (eq (car (fifth args)) 'quote))
         (multiple-value-bind (vs bb) (compile-args-list (subseq args 0 4) env)
           (ir-emit fn bb :bit-word-loop :args vs :aux (second (fifth args)) :has-dst nil)
           (values t (emit-const-literal fn bb nil) bb))))
      (:%raw-octets=
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :raw-octets= :args vs :rep :tagged :type :symbol) bb)))
      (:%buffered-char
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :buffered-char :args vs :rep :tagged :type :top) bb)))
      (:%strided-list-tail
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :strided-list-tail :args vs :rep :tagged) bb)))
      (:%count-bit-blocks
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :count-bit-blocks :args vs :rep :tagged :type :fixnum) bb)))
      ((:%upcase-ascii-blocks :%downcase-ascii-blocks)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :upcase-ascii-blocks :args vs :aux (eq kw :%downcase-ascii-blocks) :rep :tagged :type :symbol) bb)))
      (:%copy-base-to-wide
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :copy-base-to-wide :args vs :has-dst nil)
         (values t (emit-const-literal fn bb nil) bb)))
      ((:%upcase-base-blocks :%downcase-base-blocks)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :case-base-blocks :args vs :aux (eq kw :%downcase-base-blocks)
                            :rep :tagged :type :symbol) bb)))
      ((:%alloc-wide-string-for-overwrite :%alloc-base-string-for-overwrite)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (let ((base (eq kw :%alloc-base-string-for-overwrite)))
           (values t (ir-emit fn bb :alloc-wide-string-for-overwrite :args vs :aux base
                              :rep :tagged :type (if base :simple-bstring :simple-string)) bb))))
      ((:%short-list-vector :%short-list-string)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (let ((stringp (eq kw :%short-list-string)))
           (values t (ir-emit fn bb :short-list-vector :args vs :aux stringp :rep :tagged
                              :type (if stringp :top :simple-vector)) bb))))
      (:%raw-u8-ref
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :raw-u8-ref :args vs :rep :tagged :type :fixnum) bb)))
      (:%raw-u8-set
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :raw-u8-set :args vs :has-dst nil)
         (values t (third vs) bb)))
      (:%raw-u32-ref
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :raw-u32-ref :args vs :rep :tagged :type :fixnum) bb)))
      (:%raw-u32-set
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :raw-u32-set :args vs :has-dst nil)
         (values t (third vs) bb)))
      (:%raw-u16-ref
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :raw-u16-ref :args vs :rep :tagged :type :fixnum) bb)))
      (:%raw-u16-set
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :raw-u16-set :args vs :has-dst nil)
         (values t (third vs) bb)))
      (:%raw-f64-ref
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :aref-f64 :args vs :rep :tagged :type :double-float) bb)))
      (:%raw-f64-set
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :aset-f64 :args vs :has-dst nil)
         (values t (third vs) bb)))
      (:%raw-f32-ref
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :aref-f32 :args vs :rep :tagged :type :single-float) bb)))
      (:%raw-f32-set
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :aset-f32 :args vs :has-dst nil)
         (values t (third vs) bb)))
      (:%box-char
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :box-char :args vs :rep :tagged :type :character) bb)))
      (:%unbox-char
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :unbox-char :args vs :rep :tagged :type :fixnum) bb)))
      (:%alloc-narrow-integer
       (multiple-value-bind (vs bb) (compile-args-list (subseq args 0 2) env)
         (values t (ir-emit fn bb :alloc-narrow-integer :args vs :aux (cddr args) :type :vector) bb)))
      (:%alloc-scalar-integer
       (multiple-value-bind (vs bb) (compile-args-list (list (first args)) env)
         (values t (ir-emit fn bb :alloc-small-array :args vs
                            :aux (list (second args) 1 :scalar (third args)) :type :array) bb)))
      (:%alloc-vec
       ;; (%alloc-vec widetag length elem-size)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :alloc-vec :args vs :rep :tagged :type :vector) bb)))
      (:%alloc-instance
       ;; (%alloc-instance layout n-slots)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :alloc-instance :args vs :rep :tagged :type :instance) bb)))
      (:%alloc-symbol
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :alloc-symbol :args vs :rep :tagged :type :symbol) bb)))
      (:%alloc-ratio
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :alloc-ratio :args vs :rep :tagged :type :real) bb)))
      (:%alloc-complex
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :alloc-complex :args vs :rep :tagged :type :number) bb)))
      (:%alloc-func
       ;; (%alloc-func code-obj name)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :alloc-func :args vs :rep :tagged :type :function) bb)))
      (:%sym-val
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :sym-val :args vs :rep :tagged :type :top) bb)))
      (:%sym-set-val
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :sym-set-val :args vs :has-dst nil)
         (values t (second vs) bb)))
      (:%sym-fn
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :sym-fn :args vs :rep :tagged :type :top) bb)))
      (:%sym-set-fn
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :sym-set-fn :args vs :has-dst nil)
         (values t (second vs) bb)))
      (:%sym-setf-fn
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :sym-setf-fn :args vs :rep :tagged :type :top) bb)))
      (:%sym-set-setf-fn
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :sym-set-setf-fn :args vs :has-dst nil)
         (values t (second vs) bb)))
      (:%sym-name
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :sym-name :args vs :rep :tagged :type :string) bb)))
      (:%sym-pkg
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :sym-pkg :args vs :rep :tagged :type :top) bb)))
      (:%sym-set-pkg
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :sym-set-pkg :args vs :has-dst nil)
         (values t (second vs) bb)))
      (:%sym-plist
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :sym-plist :args vs :rep :tagged :type :list) bb)))
      (:%sym-set-plist
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :sym-set-plist :args vs :has-dst nil)
         (values t (second vs) bb)))
      (:%sym-flags
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :sym-flags :args vs :rep :tagged :type :fixnum) bb)))
      (:%sym-set-flags
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :sym-set-flags :args vs :has-dst nil)
         (values t (second vs) bb)))
      (:%inst-layout
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :inst-layout :args vs :rep :tagged :type :top) bb)))
      (:%inst-ref
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :inst-ref :args vs :rep :tagged :type :top) bb)))
      (:%inst-set
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :inst-set :args vs :has-dst nil)
         (values t (third vs) bb)))
      (:%rt-call
       ;; (%rt-call const-rt-idx arg0 ...)
       (let ((rt-idx (first args)))
         (multiple-value-bind (vs bb) (compile-args-list (cdr args) env)
           (when (member rt-idx (list +rt-bignum-trunc+ +rt-bignum-quot+))
             (dolist (v vs)
               (unless (type-subtypep (ir-val-type v) :integer)
                 (let* ((ok (ir-new-block fn :integer-ok))
                        (err (ir-new-block fn :integer-error))
                        (sym (emit-const-literal fn bb 'integerp))
                        (pred (ir-emit fn bb :call-sym :args (list sym v) :aux 'integerp
                                       :rep :tagged :type :symbol)))
                   (ir-emit fn bb :cond-br :args (list pred) :aux (cons ok err) :has-dst nil)
                   (ir-emit fn err :tail-call-sym
                            :args (list (emit-const-literal fn err 'cl-user::%type-error)
                                        v (emit-const-literal fn err 'integer))
                            :aux 'cl-user::%type-error :rep :tagged :type :top)
                   (setf bb ok)))))
           (let ((res (ir-emit fn bb :call-c :args vs :aux rt-idx :rep :tagged :type :top)))
             (when (= rt-idx +rt-bignum-ash+)
               (let ((ok (ir-new-block fn :shift-ok))
                     (err (ir-new-block fn :shift-overflow)))
                 (ir-emit fn bb :cond-br :args (list res) :aux (cons ok err) :has-dst nil)
                 (let* ((tail (ir-emit fn err :cons :args (list (second vs) (emit-const-literal fn err nil))))
                        (operands (ir-emit fn err :cons :args (list (first vs) tail))))
                   (ir-emit fn err :call-sym :aux 'error
                            :args (append (mapcar (lambda (x) (emit-const-literal fn err x))
                                                  '(error arithmetic-error :operation ash :operands))
                                          (list operands)))
                   (ir-emit fn err :br :aux ok :has-dst nil))
                 (setf bb ok)))
             (values t res bb)))))
      (:%rt-call-f64
       ;; (%rt-call-f64 const-rt-idx d0 [d1])
       (let ((rt-idx (first args)))
         (multiple-value-bind (vs bb) (compile-args-list (cdr args) env)
           (values t (ir-emit fn bb :call-c-f64 :args vs :aux rt-idx :rep :tagged :type :double-float) bb))))
      (:%global-roots
       (values t (ir-emit fn (comp-env-cur-bb env) :global-roots :rep :tagged :type :top)
               (comp-env-cur-bb env)))
      (:%set-global-roots
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (ir-emit fn bb :set-global-roots :args vs :has-dst nil)
         (values t (first vs) bb)))
      (:%mv-buf-ref
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :mv-buf-ref :args vs :rep :tagged :type :top) bb)))
      (:%dfloat-bits
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :dfloat-bits :args vs :rep :tagged :type :fixnum) bb)))
      (:%sfloat-from-fixnum
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :fixnum->sfloat :args vs :rep :tagged :type :single-float) bb)))
      (:%dfloat-from-fixnum
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :fixnum->dfloat :args vs :rep :tagged :type :double-float) bb)))
      ((:%dfloat-trunc-fixnum :%dfloat-floor-fixnum :%dfloat-round-fixnum)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :dfloat->fixnum :args vs :rep :tagged :type :fixnum
                           :aux (case kw (:%dfloat-floor-fixnum :floor) (:%dfloat-round-fixnum :round))) bb)))
      (:%sfloat-to-dfloat
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :sfloat->dfloat :args vs :rep :tagged :type :double-float) bb)))
      (:%dfloat-to-sfloat
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :dfloat->sfloat :args vs :rep :tagged :type :single-float) bb)))
      (:%dfloat-add
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :df-add :args vs :rep :tagged :type :double-float) bb)))
      (:%dfloat-sub
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :df-sub :args vs :rep :tagged :type :double-float) bb)))
      (:%raw-dfloat-mul
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :df-mul :args vs :rep :tagged :type :double-float) bb)))
      (:%raw-dfloat-div
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :df-div :args vs :rep :tagged :type :double-float) bb)))
      (:%dfloat-sqrt
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :df-sqrt :args vs :rep :tagged :type :double-float) bb)))
      (:%dfloat-abs
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :df-abs :args vs :rep :tagged :type :double-float) bb)))
      (:%dfloat-neg
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :df-neg :args vs :rep :tagged :type :double-float) bb)))
      (:%dfloat-cmp
       ;; returns fixnum -1, 0, 1 (or 2 for NaN)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :df-cmp :args vs :rep :tagged :type :fixnum) bb)))
      ((:%fixnum-mul :%fixnum-div :%fixnum-rem :%fixnum-logand
        :%fixnum-logior :%fixnum-logxor :%fixnum-lognot :%fixnum-ash)
       (let ((op (ecase kw
                   (:%fixnum-mul :fx-mul) (:%fixnum-div :fx-div) (:%fixnum-rem :fx-rem)
                   (:%fixnum-logand :fx-and) (:%fixnum-logior :fx-ior) (:%fixnum-logxor :fx-xor)
                   (:%fixnum-lognot :fx-not) (:%fixnum-ash :fx-ash))))
         (multiple-value-bind (vs bb)
             (compile-args-list (mapcar (lambda (arg) `(the fixnum ,arg)) args) env)
           (values t (ir-emit fn bb op :args vs :rep :tagged :type :fixnum) bb))))
      (:%fixnum-integer-length
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :fixnum-length :args vs :type :fixnum) bb)))
      (:%fixnum-field
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :fixnum-field :args vs :type :fixnum) bb)))
      (:%integer-in-range-p
       (destructuring-bind (x lo hi) args
         (multiple-value-bind (vs bb) (compile-args-list (list x) env)
           (values t (ir-emit fn bb :integer-range-p :args vs :aux (list lo hi) :type :symbol) bb))))
      (:%gc-count
       (values t (ir-emit fn (comp-env-cur-bb env) :gc-count :rep :tagged :type :fixnum)
               (comp-env-cur-bb env)))
      (:%obj-bits
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :obj-bits :args vs :rep :tagged :type :fixnum) bb)))
      ((:apply :%apply-one :%apply-list-designator)
       (when (and (member op-sym '(cl:apply cl-user::%apply-one cl-user::%apply-list-designator))
                  (not (eq op-sym (ir-func-name fn))) (not (env-notinline-p env op-sym))
                  (case kw (:apply (<= 2 n 8)) (:%apply-one (= n 3)) (t (= n 2))))
         (let ((spread (spread-apply-form op-sym args env)))
           (when spread
             (multiple-value-bind (v end) (compile-form spread env tail-p)
               (values t v end))))))
      (:values-list
       (when (and (eq op-sym 'cl:values-list) (= n 1) (not (eq (ir-func-name fn) op-sym))
                  (not (env-find-fn env 'cl:values)) (not (env-notinline-p env 'cl:values)))
         (let ((spread (spread-apply-form op-sym (cons '(function values) args) env)))
           (when spread
             (multiple-value-bind (v end) (compile-form spread env tail-p)
               (values t v end))))))
      (:%apply-vec
       ;; (%apply-vec fn arg-svector)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (if tail-p
             (progn
               (ir-emit fn bb :tail-apply-vec :args vs :has-dst nil)
               (values t (emit-const-literal fn bb nil) bb))
             (values t (ir-emit fn bb :apply-vec :args vs :rep :tagged :type :top) bb))))

      ;; ---- Standard CL Builtins (Inline Fast Paths!) ----
      (:eq
       (when (= n 2)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :eq :args vs :rep :tagged :type :symbol) bb))))
      (:eql
       (when (and (= n 2) (eq op-sym 'cl:eql) (not (eq (ir-func-name fn) 'cl:eql))
                  (or (form-eq-comparable-const-p (first args))
                      (form-eq-comparable-const-p (second args))))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :eq :args vs :rep :tagged :type :symbol) bb))))
      (:char=
       (when (and (= n 2) (eq op-sym 'cl:char=) (not (eq (ir-func-name fn) 'cl:char=)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :eq :args vs :rep :tagged :type :symbol) bb))))
      (:char/=
       (when (and (= n 2) (eq op-sym 'cl:char/=) (not (eq (ir-func-name fn) 'cl:char/=)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((eqv (ir-emit fn bb :eq :args vs :rep :tagged :type :symbol)))
             (values t (ir-emit fn bb :nullp :args (list eqv) :rep :tagged :type :symbol) bb)))))
      ((:char< :char<= :char> :char>=)
       (when (and (= n 2) (member op-sym '(cl:char< cl:char<= cl:char> cl:char>=))
                  (not (eq (ir-func-name fn) op-sym)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((ca (ir-emit fn bb :unbox-char :args (list (first vs)) :rep :tagged :type :fixnum))
                 (cb (ir-emit fn bb :unbox-char :args (list (second vs)) :rep :tagged :type :fixnum))
                 (cop (ecase kw (:char< :<) (:char<= :<=) (:char> :>) (:char>= :>=))))
             (values t (ir-emit fn bb :cmp-generic :args (list ca cb) :aux cop
                                :rep :tagged :type :symbol) bb)))))
      (:symbol-name
       (when (and (= n 1) (= (comp-env-safety env) 0) (eq op-sym 'cl:symbol-name) (not (eq (ir-func-name fn) 'cl:symbol-name)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :sym-name :args vs :rep :tagged :type :string) bb))))
      ((:schar :char)
       (when (and (= n 2) (member op-sym '(cl:schar cl:char))
                  (not (eq (ir-func-name fn) op-sym)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((op (if (plusp (comp-env-safety env)) :checked-char :aref-generic)))
             (values t (ir-emit fn bb op :args vs :aux op-sym :rep :tagged :type :character) bb)))))
      ((:null :not)
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :nullp :args vs :rep :tagged :type :symbol) bb))))
      (:consp
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :consp :args vs :rep :tagged :type :symbol) bb))))
      (:listp
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :listp :args vs :rep :tagged :type :symbol) bb))))
      (:atom
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((c (ir-emit fn bb :consp :args vs :rep :tagged :type :symbol)))
             (values t (ir-emit fn bb :nullp :args (list c) :rep :tagged :type :symbol) bb)))))
      (:symbolp
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :symbolp :args vs :rep :tagged :type :symbol) bb))))
      (:functionp
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :funcp :args vs :rep :tagged :type :symbol) bb))))
      (:characterp
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :subtag-eq :args vs :aux +subtag-char+ :rep :tagged :type :symbol) bb))))
      (:cons
       (when (= n 2)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :cons :args vs :rep :tagged :type :cons) bb))))
      (:%car
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :car :args vs :rep :tagged :type :top) bb))))
      (:%cdr
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :cdr :args vs :rep :tagged :type :top) bb))))
      ((:car :first :cdr :rest
        :caar :cadr :cdar :cddr :second
        :caaar :caadr :cadar :caddr :cdaar :cdadr :cddar :cdddr :third
        :cadddr :cddddr :fourth)
       (when (and (= n 1) (member op-sym '(cl:first cl:car))
                  (consp (first args)) (eq (car (first args)) 'cl:list)
                  (standard-call-name '(function list) env))
         (multiple-value-bind (vals bb) (compile-args-list (cdr (first args)) env)
           (return-from try-compile-builtin
             (let ((v (or (first vals) (emit-const-literal fn bb nil))))
               (values t (if (and (ir-val-def v)
                                  (member (ir-insn-op (ir-val-def v)) '(:const-pool :const-tagged :const-nil :const-t)))
                             v
                             (ir-emit fn bb :values :args (list v) :type (ir-val-type v)))
                       bb)))))
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((ops (case kw
                        ((:car :first) '(:car))
                        ((:cdr :rest)  '(:cdr))
                        (:caar   '(:car :car))
                        ((:cadr :second) '(:cdr :car))
                        (:cdar   '(:car :cdr))
                        (:cddr   '(:cdr :cdr))
                        (:caaar  '(:car :car :car))
                        (:caadr  '(:cdr :car :car))
                        (:cadar  '(:car :cdr :car))
                        ((:caddr :third) '(:cdr :cdr :car))
                        (:cdaar  '(:car :car :cdr))
                        (:cdadr  '(:cdr :car :cdr))
                        (:cddar  '(:car :cdr :cdr))
                        (:cdddr  '(:cdr :cdr :cdr))
                        ((:cadddr :fourth) '(:cdr :cdr :cdr :car))
                        (:cddddr '(:cdr :cdr :cdr :cdr))))
                 (cur (first vs))
                 (cur-bb bb)
                 (safe-p (> (comp-env-safety env) 0)))
             (dolist (cop ops)
               (when (and safe-p (not (type-subtypep (ir-val-type cur) :list)))
                 (setf cur (ir-emit fn cur-bb :check-list :args (list cur) :type :list)))
               (setf cur (ir-emit fn cur-bb cop :args (list cur) :rep :tagged :type :top)))
             (values t cur cur-bb)))))
      (:list
       (when (and (eq op-sym 'cl:list) (<= n 8) (not (eq op-sym (ir-func-name fn))))
         (if (= n 0)
             (values t (emit-const-literal fn (comp-env-cur-bb env) nil) (comp-env-cur-bb env))
             (multiple-value-bind (vs bb) (compile-args-list args env)
               (let ((acc (emit-const-literal fn bb nil)))
                 (dolist (v (reverse vs))
                   (setf acc (ir-emit fn bb :cons :args (list v acc) :rep :tagged :type :cons)))
                 (values t acc bb))))))
      (:list*
       (when (and (eq op-sym 'cl:list*) (<= 1 n 8) (not (eq op-sym (ir-func-name fn))))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let* ((rvs (reverse vs))
                  (acc (first rvs)))
             (dolist (v (cdr rvs))
               (setf acc (ir-emit fn bb :cons :args (list v acc) :rep :tagged :type :cons)))
             (values t acc bb)))))
      ((:rplaca :rplacd)
       (when (= n 2)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((c (first vs))
                 (v (second vs))
                 (cur-bb bb))
             (when (and (> (comp-env-safety env) 0) (not (type-subtypep (ir-val-type c) :cons)))
               (let ((ok-bb (ir-new-block fn :cons-ok))
                     (err-bb (ir-new-block fn :cons-err))
                     (pred (ir-emit fn cur-bb :consp :args (list c) :rep :tagged :type :symbol)))
                 (ir-emit fn cur-bb :cond-br :args (list pred) :aux (cons ok-bb err-bb) :has-dst nil)
                 (let ((err-sym-v (emit-const-literal fn err-bb 'cl-user::%type-error))
                       (ty-v (emit-const-literal fn err-bb 'cons)))
                   (ir-emit fn err-bb :call-sym :args (list err-sym-v c ty-v) :aux 'cl-user::%type-error
                            :rep :tagged :type :top)
                   (ir-emit fn err-bb :ret :args (list (emit-const-literal fn err-bb nil)) :has-dst nil))
                 (setf cur-bb ok-bb)))
             (ir-emit fn cur-bb (if (eq kw :rplaca) :rplaca :rplacd) :args (list c v) :has-dst nil)
             (values t c cur-bb)))))
      (:%svref
       (when (= n 2)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :svref :args vs :rep :tagged :type :top) bb))))
      ((:svref :row-major-aref :elt)
       (when (and (= n 2) (member op-sym '(cl:svref cl:row-major-aref cl:elt))
                  (not (eq op-sym (ir-func-name fn))))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (if (and (eq op-sym 'cl:svref) (zerop (comp-env-safety env)))
               (values t (ir-emit fn bb :svref :args vs) bb)
               (let* ((array (first vs))
                      (storage (if (eq op-sym 'cl:row-major-aref)
                                   (ir-emit fn bb :row-major-storage :args (list array)) array))
                      (limit (ir-emit fn bb :simple-vector-limit :args (list storage) :type :fixnum)))
                 (values t (ir-emit fn bb :checked-vector-ref
                                    :args (list array (second vs) storage limit) :aux op-sym) bb))))))
      (:%svset
       (when (= n 3)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (ir-emit fn bb :svset :args vs :has-dst nil)
           (values t (third vs) bb))))
      (:%char-code
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :unbox-char :args vs :rep :tagged :type :fixnum) bb))))
      (:keywordp
       (when (and (eq op-sym 'cl:keywordp) (= n 1) (not (eq (ir-func-name fn) op-sym)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((pkg (emit-const-literal fn bb 'cl-user::*keyword-package*)))
             (values t (ir-emit fn bb :keywordp :args (list (first vs) pkg) :type :symbol) bb)))))
      (:char-code
       (when (and (= n 1) (eq op-sym 'cl:char-code)
                  (not (eq (ir-func-name fn) op-sym)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb (if (or (zerop (comp-env-safety env))
                                          (eq (ir-val-type (first vs)) :character))
                                      :unbox-char :checked-unbox-char)
                              :args vs :rep :tagged :type :fixnum) bb))))
      (:%code-char
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :box-char :args vs :rep :tagged :type :character) bb))))
      (:code-char
       (when (and (= n 1) (= (comp-env-safety env) 0))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :box-char :args vs :rep :tagged :type :character) bb))))
      (:values
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (if tail-p
             (progn
               (ir-emit fn bb :ret-mv :args vs :has-dst nil)
               (values t (emit-const-literal fn bb nil) bb))
             (values t (ir-emit fn bb :values :args vs :rep :tagged
                                :type (if vs (ir-val-type (first vs)) :null))
                     bb))))
      ;; ---- Arithmetic Builtins (Specialized by Optimizer when types known, Fast-Path otherwise!) ----
      (:+
       (cond
         ((= n 0) (values t (emit-const-literal fn (comp-env-cur-bb env) 0) (comp-env-cur-bb env)))
         ((= n 1)
          (multiple-value-bind (vs bb) (compile-args-list args env)
            (values t (first vs) bb)))
         (t
          (multiple-value-bind (vs bb) (compile-args-list args env)
            (let ((acc (first vs)))
              (dolist (x (cdr vs))
                (setf acc (ir-emit fn bb :add-generic :args (list acc x)
                                   :rep :tagged :type :number)))
              (values t acc bb))))))
      (:-
       (cond
         ((= n 1)
          (multiple-value-bind (vs bb) (compile-args-list args env)
            (let* ((x (first vs))
                   (ty (ir-val-type x)))
              (cond
                ((eq ty :double-float)
                 (values t (ir-emit fn bb :df-neg :args (list x)
                                    :rep :tagged :type :double-float) bb))
                ((eq ty :fixnum)
                 (let ((z (emit-const-literal fn bb 0)))
                   (values t (ir-emit fn bb :sub-generic :args (list z x)
                                      :rep :tagged :type :number) bb)))
                (t
                 (let* ((sym-v (emit-const-literal fn bb 'cl:-))
                        (call-op (if tail-p :tail-call-sym :call-sym)))
                   (values t (ir-emit fn bb call-op :args (list sym-v x)
                                      :aux 'cl:- :rep :tagged :type :number) bb)))))))
         ((>= n 2)
          (multiple-value-bind (vs bb) (compile-args-list args env)
            (let ((acc (first vs)))
              (dolist (x (cdr vs))
                (setf acc (ir-emit fn bb :sub-generic :args (list acc x)
                                   :rep :tagged :type :number)))
              (values t acc bb))))))
      (:*
       (cond
         ((= n 0) (values t (emit-const-literal fn (comp-env-cur-bb env) 1) (comp-env-cur-bb env)))
         ((= n 1)
          (multiple-value-bind (vs bb) (compile-args-list args env)
            (values t (first vs) bb)))
         (t
          (multiple-value-bind (vs bb) (compile-args-list args env)
            (let ((acc (first vs)))
              (dolist (x (cdr vs))
                (setf acc (ir-emit fn bb :mul-generic :args (list acc x)
                                   :rep :tagged :type :number)))
              (values t acc bb))))))
      (:/
       (when (= n 2)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :div-generic :args vs :rep :tagged :type :number) bb))))
      (:1+
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((one (emit-const-literal fn bb 1)))
             (values t (ir-emit fn bb :add-generic :args (list (first vs) one)
                                :rep :tagged :type :number) bb)))))
      (:1-
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((one (emit-const-literal fn bb 1)))
             (values t (ir-emit fn bb :sub-generic :args (list (first vs) one)
                                :rep :tagged :type :number) bb)))))
      ((:< :<= :> :>= := :/=)
       (when (= n 2)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :cmp-generic :args vs :aux kw :rep :tagged :type :symbol) bb))))
      (:reduce
       (when (and (eq op-sym 'cl:reduce) (= n 4) (eq (third args) :initial-value)
                  (literal-lambda (first args)) (not (env-notinline-p env op-sym)))
         (let ((seq (gensym "SEQUENCE")) (acc (gensym "ACC")) (i (gensym "INDEX"))
               (end (gensym "END")) (cur (gensym "LIST")) (x (gensym "ITEM"))
               (again (gensym "AGAIN")) (done (gensym "DONE"))
               (lam (literal-lambda (first args))))
           (multiple-value-bind (v bb)
               (compile-form
                `(let* ((,seq ,(second args)) (,acc ,(fourth args))
                        (,end (unless (listp ,seq) (length ,seq))) (,i 0) (,cur ,seq) (,x nil))
                   (declare (fixnum ,i))
                   (tagbody
                      ,again
                      (if ,end
                          (progn (when (>= ,i (the fixnum ,end)) (go ,done))
                                 (setq ,x (aref ,seq ,i)) (incf ,i))
                          (progn (unless (consp ,cur)
                                   (if (null ,cur) (go ,done) (cl-user::%type-error ,cur 'list)))
                                 (setq ,x (car (the cons ,cur)) ,cur (cdr (the cons ,cur)))))
                      (setq ,acc (,lam ,acc ,x))
                      (go ,again)
                      ,done)
                   ,acc)
                env tail-p)
             (return-from try-compile-builtin (values t v bb)))))
       (when (and (eq op-sym 'cl:reduce) (= n 2) (not (env-notinline-p env op-sym)))
         (let ((name (standard-call-name (first args) env)))
           (when (member name '(cl:+ cl:max cl:logxor cl:logand cl:logior))
             (multiple-value-bind (v bb)
                 (compile-form (list (ecase name (+ 'cl-user::%reduce-sum) (max 'cl-user::%reduce-max)
                                      (logxor 'cl-user::%reduce-xor) (logand 'cl-user::%reduce-and)
                                      (logior 'cl-user::%reduce-or))
                                     (second args)) env tail-p)
               (values t v bb))))))
      ((:oddp :evenp)
       (when (and (= n 1) (member op-sym '(cl:oddp cl:evenp)) (not (env-notinline-p env op-sym)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let* ((one (emit-const-literal fn bb 1))
                  (bit (ir-emit fn bb :logand-generic :args (list (first vs) one) :type :fixnum))
                  (want (if (eq op-sym 'cl:oddp) one (emit-const-literal fn bb 0))))
             (values t (ir-emit fn bb :eq :args (list bit want) :type :symbol) bb)))))
      (:zerop
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((z (emit-const-literal fn bb 0)))
             (values t (ir-emit fn bb :cmp-generic :args (list (first vs) z) :aux :=
                                :rep :tagged :type :symbol) bb)))))
      (:plusp
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((z (emit-const-literal fn bb 0)))
             (values t (ir-emit fn bb :cmp-generic :args (list (first vs) z) :aux :>
                                :rep :tagged :type :symbol) bb)))))
      (:minusp
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((z (emit-const-literal fn bb 0)))
             (values t (ir-emit fn bb :cmp-generic :args (list (first vs) z) :aux :<
                                :rep :tagged :type :symbol) bb)))))
      (:sqrt
       (when (= n 1)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :sqrt-generic :args vs :rep :tagged :type :number) bb))))
      (:aref
       (when (and (= n 3) (zerop (comp-env-safety env)) (eq op-sym 'cl:aref)
                  (symbolp (first args)))
         (let* ((decl (env-var-type env (first args)))
                (binding (env-find-var env (first args)))
                (ty (if (and binding (eq decl :top)) (var-binding-type binding) decl)))
           (when (and (consp ty) (eq (car ty) :matrix))
             (multiple-value-bind (vs bb) (compile-args-list args env)
               (let* ((data (ir-emit fn bb :matrix-storage :args (list (first vs)) :type (second ty)))
                      (stride (if (integerp (third ty))
                                  (emit-const-literal fn bb (third ty))
                                  (ir-emit fn bb :matrix-columns :args (list (first vs)) :type :fixnum)))
                      (row (ir-emit fn bb :mul-generic :args (list (second vs) stride) :type :fixnum))
                      (index (ir-emit fn bb :add-generic :args (list row (third vs)) :type :fixnum)))
                 (return-from try-compile-builtin
                   (values t (ir-emit fn bb :aref-generic :args (list data index)
                                      :type (specialized-vec-element-type (second ty))) bb)))))))
       (when (or (= n 2) (and (= n 3) (eq op-sym 'cl:aref)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb (if (= n 2) :aref-generic :aref2-generic)
                               :args vs :rep :tagged :type :top
                               :aux (when (and (= n 2) (zerop (comp-env-safety env))) :unchecked)) bb))))
      (:%aset
       (when (= n 3)
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (ir-emit fn bb :aset-generic :args vs :has-dst nil)
           (values t (third vs) bb))))
      ((:vector-push :vector-pop)
       (when (and (member op-sym '(cl:vector-push cl:vector-pop))
                  (= n (if (eq kw :vector-push) 2 1))
                  (not (env-notinline-p env op-sym)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb kw :args vs :rep :tagged :type :top) bb))))
      (:vector-push-extend
       (when (and (eq op-sym 'cl:vector-push-extend) (= n 2)
                  (not (eq (ir-func-name fn) 'col::%vpe2))
                  (not (eq (ir-func-name fn) 'cl:vector-push-extend)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :vector-push-extend
                              :args vs :rep :tagged :type :fixnum)
                   bb))))
      ((:logand :logior :logxor)
       (when (and (member op-sym '(cl:logand cl:logior cl:logxor))
                  (not (eq (ir-func-name fn) op-sym)))
         (cond
           ((= n 0)
            (values t (emit-const-literal fn (comp-env-cur-bb env) (if (eq kw :logand) -1 0))
                    (comp-env-cur-bb env)))
           ((= n 1)
            (multiple-value-bind (vs bb) (compile-args-list args env)
              (values t (first vs) bb)))
           (t
            (let ((gop (ecase kw
                         (:logand :logand-generic)
                         (:logior :logior-generic)
                         (:logxor :logxor-generic))))
              (multiple-value-bind (vs bb) (compile-args-list args env)
                (let ((acc (first vs)))
                  (dolist (x (cdr vs))
                    (setf acc (ir-emit fn bb gop :args (list acc x)
                                       :rep :tagged :type :integer)))
                  (values t acc bb))))))))
      (:ash
       (when (and (eq op-sym 'cl:ash) (= n 2)
                  (not (eq (ir-func-name fn) 'cl:ash)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :ash-generic :args vs :rep :tagged :type :integer) bb))))
      (:length
       (when (and (= n 1) (eq op-sym 'cl:length)
                  (not (member (ir-func-name fn) '(cl:length col::%subseq-length))))
         (let ((arg (first args)))
           (when (and (consp arg) (eq (car arg) 'cl:subseq)
                      (member (length arg) '(3 4))
                      (not (env-find-fn env 'cl:subseq))
                      (not (env-notinline-p env 'cl:subseq))
                      (not (assoc 'cl:subseq (comp-env-macros env))))
             (multiple-value-bind (vs bb)
                 (compile-args-list (list (second arg) (third arg) (fourth arg)) env)
               (let ((sym (emit-const-literal fn bb 'col::%subseq-length)))
                 (return-from try-compile-builtin
                   (values t (ir-emit fn bb (if tail-p :tail-call-sym :call-sym) :args (cons sym vs)
                                      :aux 'col::%subseq-length :type :fixnum) bb)))))
           (when (and (consp arg) (member (car arg) '(cl:list cl:list*))
                      (not (env-find-fn env (car arg))) (not (env-notinline-p env (car arg)))
                      (not (assoc (car arg) (comp-env-macros env)))
                      (or (eq (car arg) 'cl:list) (cdr arg)))
             (let ((elements (cdr arg)))
               (when (eq (car arg) 'cl:list*)
                 (let ((tail (car (last elements))))
                   (unless (and (consp tail) (eq (car tail) 'cl:list)
                                (not (env-find-fn env 'cl:list)) (not (env-notinline-p env 'cl:list))
                                (not (assoc 'cl:list (comp-env-macros env))))
                     (return-from try-compile-builtin (values nil nil nil)))
                   (setf elements (append (butlast elements) (cdr tail)))))
               (multiple-value-bind (vs bb) (compile-args-list elements env)
                 (return-from try-compile-builtin
                   (values t (emit-const-literal fn bb (length vs)) bb)))))
           (when (and (consp arg) (eq (car arg) 'cl:multiple-value-list)
                      (consp (cdr arg)) (null (cddr arg))
                      (not (env-find-fn env 'cl:multiple-value-list))
                      (not (assoc 'cl:multiple-value-list (comp-env-macros env))))
             (multiple-value-bind (v bb) (compile-form (second arg) env nil)
               (return-from try-compile-builtin
                 (values t (ir-emit fn bb :mv-count :args (list v) :type :fixnum) bb)))))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let ((def (ir-val-def (first vs))))
             (values t (case (and def (ir-insn-op def))
                         (:alloc-small-string (emit-const-literal fn bb (first (ir-insn-aux def))))
                         (:alloc-sized-sv (first (ir-insn-args def)))
                         (otherwise (ir-emit fn bb :length-generic :args vs :rep :tagged :type :fixnum))) bb)))))
      (:member
       (when (and (eq op-sym 'cl:member)
                  (not (member (ir-func-name fn)
                               '(cl:member col::%memq col::%memeql cl-user::%memq cl-user::%memeql))))
         (let ((test-kind (cond
                            ((= n 2) :eql)
                            ((and (= n 4) (eq (third args) :test))
                             (const-eq-test-kind (fourth args)))
                            (t nil))))
           (when test-kind
             (multiple-value-bind (q-ok clst) (quoted-const-list-p (second args))
               (cond
                 ((and q-ok (null clst))
                  (multiple-value-bind (xv bb) (compile-form (first args) env nil)
                    (declare (ignore xv))
                    (values t (emit-const-literal fn bb nil) bb)))
                 ((and q-ok (<= (length clst) 12)
                       (or (eq test-kind :eq) (all-eq-comparable-p clst)))
                  ;; Open-code inline eq chain returning exact matching tail!
                  (multiple-value-bind (xv cur-bb) (compile-form (first args) env nil)
                    (if (ir-block-terminated-p cur-bb)
                        (values t (emit-const-literal fn cur-bb nil) cur-bb)
                        (let* ((res-vid (new-local-var-id fn))
                               (join-bb (ir-new-block fn :mem-join))
                               (tail clst))
                          (loop while tail do
                            (let* ((k (car tail))
                                   (rest (cdr tail))
                                   (hit-bb (ir-new-block fn :mem-hit))
                                   (next-bb (ir-new-block fn :mem-next))
                                   (kv (emit-const-literal fn cur-bb k))
                                   (eqv (ir-emit fn cur-bb :eq :args (list xv kv)
                                                 :rep :tagged :type :symbol)))
                              (ir-emit fn cur-bb :cond-br :args (list eqv)
                                       :aux (cons hit-bb next-bb) :has-dst nil)
                              (let ((tv (emit-const-literal fn hit-bb tail)))
                                (ir-emit fn hit-bb :var-set :args (list tv) :aux res-vid :has-dst nil)
                                (ir-emit fn hit-bb :br :aux join-bb :has-dst nil))
                              (setf cur-bb next-bb
                                    tail rest)))
                          (let ((nv (emit-const-literal fn cur-bb nil)))
                            (ir-emit fn cur-bb :var-set :args (list nv) :aux res-vid :has-dst nil)
                            (ir-emit fn cur-bb :br :aux join-bb :has-dst nil))
                          (values t (ir-emit fn join-bb :var-get :aux res-vid :rep :tagged :type :list)
                                  join-bb)))))
                 ((and q-ok (> (length clst) 12) (all-non-empty-symbols-p clst))
                  ;; O(log N) first-byte binary dispatch returning exact matching tail!
                  (multiple-value-bind (xv cur-bb) (compile-form (first args) env nil)
                    (if (ir-block-terminated-p cur-bb)
                        (values t (emit-const-literal fn cur-bb nil) cur-bb)
                        (let ((res-vid (new-local-var-id fn))
                              (join-bb (ir-new-block fn :mem-join)))
                          (emit-symbol-set-dispatch fn cur-bb xv clst :res-vid res-vid :join-bb join-bb)
                          (values t (ir-emit fn join-bb :var-get :aux res-vid :rep :tagged :type :list)
                                  join-bb)))))
                 (t
                  (let ((helper (if (or (eq test-kind :eq)
                                        (and q-ok (all-eq-comparable-p clst)))
                                    'col::%memq
                                    'col::%memeql)))
                    (multiple-value-bind (vs bb) (compile-args-list (list (first args) (second args)) env)
                      (let* ((sym-v (emit-const-literal fn bb helper))
                             (call-op (if tail-p :tail-call-sym :call-sym)))
                        (values t (ir-emit fn bb call-op
                                           :args (list sym-v (first vs) (second vs))
                                           :aux helper
                                           :rep :tagged :type :list)
                                bb)))))))))))
      (:assoc
       (when (and (eq op-sym 'cl:assoc)
                  (not (member (ir-func-name fn)
                               '(cl:assoc col::%assq col::%asseql cl-user::%assq cl-user::%asseql))))
         (let ((test-kind (cond
                            ((= n 2) :eql)
                            ((and (= n 4) (eq (third args) :test))
                             (const-eq-test-kind (fourth args)))
                            (t nil))))
           (when test-kind
             (let ((helper (if (eq test-kind :eq) 'col::%assq 'col::%asseql)))
               (multiple-value-bind (vs bb) (compile-args-list (list (first args) (second args)) env)
                 (let* ((sym-v (emit-const-literal fn bb helper))
                        (call-op (if tail-p :tail-call-sym :call-sym)))
                   (values t (ir-emit fn bb call-op
                                      :args (list sym-v (first vs) (second vs))
                                      :aux helper
                                      :rep :tagged :type :list)
                           bb))))))))
      (:remove
       (when (and (eq op-sym 'cl:remove) (= n 2)
                  (not (eq (ir-func-name fn) 'col::%remove-eql2))
                  (not (env-notinline-p env op-sym)))
         (multiple-value-bind (v bb) (compile-form (cons 'col::%remove-eql2 args) env tail-p)
           (values t v bb))))
      (:adjoin
       (when (and (eq op-sym 'cl:adjoin) (= n 4) (eq (third args) :key)
                  (not (env-notinline-p env op-sym)))
         (let ((key (standard-call-name (fourth args) env)))
           (when key
             (let ((item (gensym)) (list (gensym)) (k (gensym)) (p (gensym)))
               (multiple-value-bind (v bb)
                   (compile-form
                    `(let* ((,item ,(first args)) (,list ,(second args))
                            (,k (,key ,item)))
                       (do ((,p ,list (cdr ,p))) ((null ,p) (cons ,item ,list))
                         (when (eql ,k (,key (car ,p)))
                           (cl-user::%check-proper-list (cdr ,p)) (return ,list)))) env tail-p)
                 (return-from try-compile-builtin (values t v bb)))))))
       (when (and (eq op-sym 'cl:adjoin)
                  (not (member (ir-func-name fn) '(cl:adjoin col::%adjoin-eq col::%adjoin-eql))))
         (let ((test-kind (cond
                            ((= n 2) :eql)
                            ((and (= n 4) (eq (third args) :test))
                             (const-eq-test-kind (fourth args)))
                            (t nil))))
           (when test-kind
             (let ((helper (if (eq test-kind :eq) 'col::%adjoin-eq 'col::%adjoin-eql)))
               (multiple-value-bind (vs bb) (compile-args-list (list (first args) (second args)) env)
                 (let* ((sym-v (emit-const-literal fn bb helper))
                        (call-op (if tail-p :tail-call-sym :call-sym)))
                   (values t (ir-emit fn bb call-op
                                      :args (list sym-v (first vs) (second vs))
                                      :aux helper
                                      :rep :tagged :type :cons)
                           bb))))))))
      (:delete
       (when (and (eq op-sym 'cl:delete) (>= n 2) (evenp n) (<= n 6)
                  (not (member (ir-func-name fn)
                               '(cl:delete col::%delq col::%deleql col::%delq-1 col::%deleql-1))))
         (let ((test-kind :eql) (has-test nil)
               (count-1 nil) (has-count nil)
               (ok t))
           (loop for p on (cddr args) by #'cddr do
             (let ((k (car p)) (v (cadr p)))
               (cond
                 ((and (eq k :test) (not has-test))
                  (setf has-test t test-kind (const-eq-test-kind v))
                  (unless test-kind (setf ok nil)))
                 ((and (eq k :count) (not has-count))
                  (setf has-count t)
                  (cond
                    ((eql v 1) (setf count-1 t))
                    ((null v) (setf count-1 nil))
                    (t (setf ok nil))))
                 (t (setf ok nil)))))
           (when ok
             (let* ((eq-p (or (eq test-kind :eq) (form-eq-comparable-const-p (first args))))
                    (helper (if count-1
                                (if eq-p 'col::%delq-1 'col::%deleql-1)
                                (if eq-p 'col::%delq 'col::%deleql))))
               (multiple-value-bind (vs bb) (compile-args-list (list (first args) (second args)) env)
                 (let* ((sym-v (emit-const-literal fn bb helper))
                        (call-op (if tail-p :tail-call-sym :call-sym)))
                   (values t (ir-emit fn bb call-op
                                      :args (list sym-v (first vs) (second vs))
                                      :aux helper :rep :tagged :type :top)
                           bb))))))))
      (:find
       (when (and (eq op-sym 'cl:find) (>= n 4) (evenp n) (<= n 6)
                  (not (member (ir-func-name fn)
                               '(cl:find col::%find-eq col::%find-key-eq col::%find-key-equal
                                 col::%find-slot-eq col::%find-slot-equal))))
         (let ((test-kind nil)
               (has-test nil)
               (key-form nil)
               (has-key nil)
               (ok t))
           (loop for p on (cddr args) by #'cddr do
             (let ((k (car p)) (v (cadr p)))
               (cond
                 ((and (eq k :test) (not has-test))
                  (setf has-test t test-kind (const-find-test-kind v))
                  (unless test-kind (setf ok nil)))
                 ((and (eq k :key) (not has-key))
                  (setf has-key t key-form v))
                 (t (setf ok nil)))))
           (when (and ok has-test)
             (cond
               ((not has-key)
                (when (eq test-kind :eq)
                  (multiple-value-bind (vs bb) (compile-args-list (list (first args) (second args)) env)
                    (let* ((sym-v (emit-const-literal fn bb 'col::%find-eq))
                           (call-op (if tail-p :tail-call-sym :call-sym)))
                      (values t (ir-emit fn bb call-op
                                         :args (list sym-v (first vs) (second vs))
                                         :aux 'col::%find-eq :rep :tagged :type :top)
                              bb)))))
               (t
                (let* ((ksym (const-fn-sym key-form env))
                       (acc-entry (and ksym (gethash ksym *compile-struct-accessors*))))
                  (if acc-entry
                      (let ((helper (if (eq test-kind :eq) 'col::%find-slot-eq 'col::%find-slot-equal)))
                        (multiple-value-bind (vs bb) (compile-args-list (list (first args) (second args)) env)
                          (let* ((sym-v (emit-const-literal fn bb helper))
                                 (idx-v (emit-const-literal fn bb (car acc-entry)))
                                 (call-op (if tail-p :tail-call-sym :call-sym)))
                            (values t (ir-emit fn bb call-op
                                               :args (list sym-v (first vs) (second vs) idx-v)
                                               :aux helper :rep :tagged :type :top)
                                    bb))))
                      (let ((helper (if (eq test-kind :eq) 'col::%find-key-eq 'col::%find-key-equal)))
                        (multiple-value-bind (vs bb)
                            (compile-args-list (list (first args) (second args) key-form) env)
                          (let* ((sym-v (emit-const-literal fn bb helper))
                                 (call-op (if tail-p :tail-call-sym :call-sym)))
                            (values t (ir-emit fn bb call-op
                                               :args (list sym-v (first vs) (second vs) (third vs))
                                               :aux helper :rep :tagged :type :top)
                                    bb))))))))))))
      ((:sort :stable-sort)
       (when (and (member op-sym '(cl:sort cl:stable-sort))
                  (not (member (ir-func-name fn) '(cl:sort cl:stable-sort col::%sort2 col::%sort-slot-lt))))
         (cond
           ((= n 2)
            (multiple-value-bind (vs bb) (compile-args-list args env)
              (let* ((sym-v (emit-const-literal fn bb 'col::%sort2))
                     (call-op (if tail-p :tail-call-sym :call-sym)))
                (values t (ir-emit fn bb call-op
                                   :args (list sym-v (first vs) (second vs))
                                   :aux 'col::%sort2 :rep :tagged :type :top)
                        bb))))
           ((and (= n 4) (eq (third args) :key)
                 (eq (const-fn-sym (second args) env) 'cl:<))
            (let* ((ksym (const-fn-sym (fourth args) env))
                   (acc-entry (and ksym (gethash ksym *compile-struct-accessors*))))
              (when acc-entry
                (multiple-value-bind (vs bb) (compile-args-list (list (first args)) env)
                  (let* ((sym-v (emit-const-literal fn bb 'col::%sort-slot-lt))
                         (idx-v (emit-const-literal fn bb (car acc-entry)))
                         (call-op (if tail-p :tail-call-sym :call-sym)))
                    (values t (ir-emit fn bb call-op
                                       :args (list sym-v (first vs) idx-v)
                                       :aux 'col::%sort-slot-lt :rep :tagged :type :top)
                            bb)))))))))
      ((:every :some :find-if :remove-if)
       (when (and (= n 2)
                  (member op-sym '(cl:every cl:some cl:find-if cl:remove-if))
                  (not (member (ir-func-name fn)
                               '(cl:every cl:some cl:find-if cl:remove-if
                                 col::%every2 col::%some2 col::%find-if2 col::%remove-if2))))
         (let ((helper (ecase kw
                         (:every 'col::%every2)
                         (:some 'col::%some2)
                         (:find-if 'col::%find-if2)
                         (:remove-if 'col::%remove-if2))))
           (multiple-value-bind (vs bb) (compile-args-list args env)
             (let* ((sym-v (emit-const-literal fn bb helper))
                    (call-op (if tail-p :tail-call-sym :call-sym)))
               (values t (ir-emit fn bb call-op
                                  :args (list sym-v (first vs) (second vs))
                                  :aux helper :rep :tagged :type :top)
                       bb))))))
      (:make-hash-table
       (when (and (eq op-sym 'cl:make-hash-table) (evenp n) (<= n 4)
                  (not (member (ir-func-name fn) '(cl:make-hash-table col::%make-ht-fast))))
         (let ((test-sym 'cl:eql)
               (has-test nil)
               (size-val 8)
               (has-size nil)
               (ok t))
           (loop for p on args by #'cddr do
             (let ((k (car p)) (v (cadr p)))
               (cond
                 ((and (eq k :test) (not has-test))
                  (setf has-test t)
                  (let ((ts (and (consp v) (= (length v) 2)
                                 (or (sym-named-p (car v) "QUOTE") (sym-named-p (car v) "FUNCTION"))
                                 (symbolp (second v)) (second v))))
                    (if (member ts '(cl:eq cl:eql cl:equal cl:equalp))
                        (setf test-sym ts)
                        (setf ok nil))))
                 ((and (eq k :size) (not has-size))
                  (setf has-size t)
                  (if (and (integerp v) (<= 0 v +col-fixnum-max+))
                      (setf size-val v)
                      (setf ok nil)))
                 (t (setf ok nil)))))
           (when ok
             (let* ((bb (comp-env-cur-bb env))
                    (sym-v (emit-const-literal fn bb 'col::%make-ht-fast))
                    (tn-v (emit-const-literal fn bb test-sym))
                    (sz-v (emit-const-literal fn bb size-val))
                    (call-op (if tail-p :tail-call-sym :call-sym)))
               (values t (ir-emit fn bb call-op
                                  :args (list sym-v tn-v sz-v)
                                  :aux 'col::%make-ht-fast :rep :tagged :type :top)
                       bb))))))
      (:make-string
       (when (and (eq op-sym 'cl:make-string)
                  (or (= n 1) (and (= n 3) (eq (second args) :initial-element)
                                    (characterp (third args))))
                  (typep (first args) '(integer 0 96)))
         (let ((bb (comp-env-cur-bb env)))
           (values t (ir-emit fn bb :alloc-small-string
                              :aux (list (first args) (char-code (or (third args) #\Space)))
                              :type :simple-string) bb))))
      (:vector
       (when (and (eq op-sym 'cl:vector) (<= n 16) (not (env-notinline-p env op-sym)))
         (multiple-value-bind (items bb) (compile-args-list args env)
           (let* ((word (emit-const-literal fn bb 8))
                  (size (emit-const-literal fn bb n))
                  (vec (ir-emit fn bb :alloc-vec :args (list word size word) :type :simple-vector)))
             (loop for item in items for i from 0 do
               (ir-emit fn bb :svset :args (list vec (emit-const-literal fn bb i) item) :has-dst nil))
             (values t vec bb)))))
      (:make-array
       (when (and (eq op-sym 'cl:make-array)
                  (not (member (ir-func-name fn) '(cl:make-array col::%make-displaced-vector)))
                  (or (and (= n 3) (eq (second args) :displaced-to))
                      (and (= n 5)
                           (or (and (eq (second args) :displaced-to) (eq (fourth args) :displaced-index-offset))
                               (and (eq (second args) :displaced-index-offset) (eq (fourth args) :displaced-to))))))
         (multiple-value-bind (vs bb) (compile-args-list (if (= n 3)
                                                            (list (first args) (third args))
                                                            (list (first args) (third args) (fifth args))) env)
           (let* ((target-first (eq (second args) :displaced-to))
                  (target (if target-first (second vs) (third vs)))
                  (offset (if (= n 3) (emit-const-literal fn bb 0)
                              (if target-first (third vs) (second vs))))
                  (sym (emit-const-literal fn bb 'col::%make-displaced-vector)))
             (return-from try-compile-builtin
               (values t (ir-emit fn bb (if tail-p :tail-call-sym :call-sym)
                                  :args (list sym (first vs) target offset)
                                  :aux 'col::%make-displaced-vector :type :array) bb)))))
       (when (and (eq op-sym 'cl:make-array) (= n 3)
                  (eq (second args) :initial-contents)
                  (not (member (ir-func-name fn) '(cl:make-array col::%make-sv-contents))))
         (when (typep (first args) '(integer 0 16))
           (multiple-value-bind (vs bb) (compile-args-list (list (third args)) env)
             (return-from try-compile-builtin
               (values t (ir-emit fn bb :alloc-list-vector :args vs :aux (first args) :type :vector) bb))))
         (multiple-value-bind (vs bb)
             (compile-args-list (list (first args) (third args)) env)
           (let ((sym-v (emit-const-literal fn bb 'col::%make-sv-contents)))
             (return-from try-compile-builtin
               (values t (ir-emit fn bb (if tail-p :tail-call-sym :call-sym)
                                  :args (cons sym-v vs)
                                  :aux 'col::%make-sv-contents :rep :tagged :type :top)
                       bb)))))
       (when (and (eq op-sym 'cl:make-array) (>= n 1) (oddp n)
                  (not (member (ir-func-name fn)
                               '(cl:make-array col::%make-sv-init col::%make-u8-init
                                 col::%make-u32-init col::%make-i64-init col::%make-f64-init
                                 col::%make-adj-vec))))
         (let ((et-kind :t) (has-et nil)
               (ie-form nil) (has-ie nil)
               (adj-val nil) (has-adj nil)
               (fp-form nil) (has-fp nil)
               (ok t))
           (loop for p on (cdr args) by #'cddr do
             (let ((k (car p)) (v (cadr p)))
               (cond
                 ((and (eq k :element-type) (not has-et))
                  (setf has-et t)
                  (cond
                    ((or (eq v t) (equal v '(quote t))) (setf et-kind :t))
                    ((and (consp v) (sym-named-p (car v) "QUOTE") (= (length v) 2))
                     (let ((q (second v)))
                       (cond
                         ((eq q t) (setf et-kind :t))
                         ((equal q '(unsigned-byte 8)) (setf et-kind :u8))
                         ((equal q '(unsigned-byte 32)) (setf et-kind :u32))
                         ((or (equal q '(signed-byte 64)) (eq q 'fixnum)) (setf et-kind :i64))
                         ((eq q 'double-float) (setf et-kind :f64))
                         ((eq q 'bit) (setf et-kind :bit))
                         ((member q '(base-char standard-char)) (setf et-kind :bchar))
                         ((eq q 'character) (setf et-kind :char))
                         (t (setf ok nil)))))
                    (t (setf ok nil))))
                 ((and (eq k :initial-element) (not has-ie))
                  (setf has-ie t ie-form v))
                 ((and (eq k :adjustable) (not has-adj))
                  (setf has-adj t)
                  (if (or (eq v t) (null v))
                      (setf adj-val v)
                      (setf ok nil)))
                 ((and (eq k :fill-pointer) (not has-fp))
                  (setf has-fp t fp-form v))
                 (t (setf ok nil)))))
           (when ok
             (let* ((dim (first args))
                    (dims (and (consp dim)
                               (cond ((eq (car dim) 'quote) (and (listp (second dim)) (second dim)))
                                     ((and (eq (car dim) 'cl:list) (not (env-find-fn env 'cl:list))
                                           (not (env-notinline-p env 'cl:list))
                                           (not (assoc 'cl:list (comp-env-macros env))))
                                      (cdr dim))))))
               (when (and (consp dims) (consp (cdr dims)) (null (cddr dims)) (not adj-val) (not has-fp)
                          (member et-kind '(:t :bit :f64 :u8 :i64 :u32 :char :bchar)))
                 (let* ((et (ecase et-kind (:t :simple-vector) (:bit :simple-bit-vec) (:f64 :vec-f64)
                                           (:u8 :vec-u8) (:i64 :vec-i64) (:u32 :vec-u32)
                                           (:char :simple-string) (:bchar :simple-bstring)))
                        (wt (ecase et-kind (:t 8) (:bit 11) (:f64 12) (:u8 19) (:i64 14) (:u32 17) (:char 10) (:bchar 9)))
                        (cols (second dims)) (rows (first dims)))
                   (when (or (eq (car dim) 'cl:list) (every #'integerp dims))
                     (multiple-value-bind (vs bb)
                         (compile-args-list (list rows cols wt (if has-ie ie-form nil) has-ie) env)
                       (let ((callee (emit-const-literal fn bb 'col::%make-matrix)))
                         (return-from try-compile-builtin
                           (values t (ir-emit fn bb (if tail-p :tail-call-sym :call-sym)
                                              :args (cons callee vs) :aux 'col::%make-matrix
                                              :type (list :matrix et (if (integerp cols) cols '*)
                                                          (if (integerp rows) rows '*))) bb))))))))
             (cond
               ((and (not adj-val) (not has-fp) (member et-kind '(:t :u8 :u32 :i64 :f64)))
                (let* ((helper (ecase et-kind
                                 (:t 'col::%make-sv-init)
                                 (:u8 'col::%make-u8-init)
                                 (:u32 'col::%make-u32-init)
                                 (:i64 'col::%make-i64-init)
                                 (:f64 'col::%make-f64-init)))
                       (init-expr (if has-ie
                                      ie-form
                                      (ecase et-kind
                                        (:t nil)
                                        ((:u8 :u32 :i64) 0)
                                        (:f64 0.0d0)))))
                  (multiple-value-bind (vs bb)
                      (compile-args-list (list (first args) init-expr) env)
                    (when (and (eq et-kind :t) (typep (first args) '(integer 0 #x3fffffff)))
                      (return-from try-compile-builtin
                        (values t (ir-emit fn bb :alloc-sized-sv :args vs
                                           :aux col-abi::+rt-alloc-filled-sv+ :type :simple-vector) bb)))
                    (when (and (eq et-kind :f64) (typep (first args) '(integer 0 #x3fffffff))
                               (eq (ir-val-type (second vs)) :double-float))
                      (return-from try-compile-builtin
                        (values t (ir-emit fn bb :alloc-sized-f64 :args vs
                                           :aux col-abi::+rt-alloc-filled-f64+ :type :vector) bb)))
                    (let* ((sym-v (emit-const-literal fn bb helper))
                           (call-op (if tail-p :tail-call-sym :call-sym)))
                      (values t (ir-emit fn bb call-op
                                         :args (list sym-v (first vs) (second vs))
                                         :aux helper :rep :tagged
                                         :type (if (type-subtypep (ir-val-type (first vs)) :integer)
                                                   (case et-kind
                                                     (:i64 :checked-i64-vector)
                                                     (:u8 :checked-u8-vector)
                                                     (t :vector))
                                                   :vector))
                              bb)))))
               ((and (eq et-kind :bit) (not adj-val) (not has-fp))
                (multiple-value-bind (vs bb) (compile-args-list args env)
                  (let ((callee (emit-const-literal fn bb op-sym)))
                    (values t (ir-emit fn bb (if tail-p :tail-call-sym :call-sym)
                                       :args (cons callee vs) :aux op-sym
                                       :type (if (type-subtypep (ir-val-type (first vs)) :number)
                                                 :simple-bit-vec :array)) bb))))
               ((and adj-val (not has-ie) (not (eq et-kind :bit)))
                (let ((wt (ecase et-kind (:t 8) (:bchar 9) (:char 10) (:f64 12) (:i64 14) (:u32 17) (:u8 19)))
                      (esz (ecase et-kind (:t 8) (:bchar 1) (:char 4) (:f64 8) (:i64 8) (:u32 4) (:u8 1))))
                  (multiple-value-bind (vs bb)
                      (compile-args-list (list (first args) (if has-fp fp-form nil)) env)
                    (let* ((sym-v (emit-const-literal fn bb 'col::%make-adj-vec))
                           (wt-v (emit-const-literal fn bb wt))
                           (esz-v (emit-const-literal fn bb esz))
                           (call-op (if tail-p :tail-call-sym :call-sym)))
                      (values t (ir-emit fn bb call-op
                                         :args (list sym-v wt-v esz-v (first vs) (second vs))
                                         :aux 'col::%make-adj-vec :rep :tagged :type :vector)
                              bb))))))))))
      (:gethash
       (when (and (eq op-sym 'cl:gethash) (or (= n 2) (= n 3)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let* ((sym-v (emit-const-literal fn bb 'col::%gethash3))
                  (def-v (if (= n 3) (third vs) (emit-const-literal fn bb nil)))
                  (call-op (if tail-p :tail-call-sym :call-sym)))
             (values t (ir-emit fn bb call-op
                                :args (list sym-v (first vs) (second vs) def-v)
                                :aux 'col::%gethash3
                                :rep :tagged :type :top)
                     bb)))))
      ((:mapcan :mapcon)
       (when (and (member op-sym '(cl:mapcan cl:mapcon)) (= n 2)
                  (not (env-notinline-p env op-sym)))
         (let* ((arg (first args))
                (lambda-form (if (and (consp arg) (eq (car arg) 'function))
                                 (second arg) arg)))
           (when (and (consp lambda-form) (eq (car lambda-form) 'lambda))
             ;; Feed a fresh MAPCAR result straight into the concatenation tail.
             (let* ((body (third lambda-form))
                    (tail (gensym "TAIL"))
                    (ll (second lambda-form))
                    (inner (and (eq kw :mapcan) (= (length lambda-form) 3)
                                (consp ll) (null (cdr ll)) (symbolp (car ll))
                                (not (member (car ll) lambda-list-keywords))
                                (consp body) (eq (car body) 'cl:mapcar)
                                (not (env-find-fn env 'cl:mapcar))
                                (not (assoc 'cl:mapcar (comp-env-macros env)))
                                (not (env-notinline-p env 'cl:mapcar))
                                (inline-list-map 'cl:mapcar (cdr body) env tail))))
               (when inner
                 (let ((head (gensym "HEAD")))
                   (multiple-value-bind (v bb)
                       (compile-form
                        `(let* ((,head (cons nil nil)) (,tail ,head))
                           ,(inline-list-map 'cl:mapc
                                             (list `(lambda ,(second lambda-form) ,inner) (second args)) env)
                           (cdr ,head)) env tail-p)
                     (return-from try-compile-builtin (values t v bb))))))
             (labels ((singleton-or-nil-p (form)
                        (or (null form)
                            (and (consp form)
                                 (case (car form)
                                   (cl:list (and (= (length form) 2)
                                                 (not (env-find-fn env 'cl:list))))
                                   (cl:if (and (singleton-or-nil-p (third form))
                                               (singleton-or-nil-p (fourth form)))))))))
               (when (and (= (length lambda-form) 3)
                          (singleton-or-nil-p (third lambda-form)))
                 (let ((cur (gensym)) (head (gensym)) (tail (gensym))
                       (chunk (gensym)) (again (gensym)) (done (gensym)))
                   (multiple-value-bind (v end)
                       (compile-form
                        `(let* ((,cur ,(second args)) (,head (cons nil nil)) (,tail ,head))
                           (tagbody
                              ,again
                              (when (null ,cur) (go ,done))
                              ,@(when (eq kw :mapcon)
                                  `((unless (consp ,cur) (cl-user::%type-error ,cur 'list))))
                              (let ((,chunk (,lambda-form ,(if (eq kw :mapcon) cur `(car ,cur)))))
                                (when ,chunk
                                  (rplacd ,tail ,chunk)
                                  (setq ,tail ,chunk)))
                              (setq ,cur (cdr ,cur))
                              (go ,again)
                              ,done)
                           (cdr ,head))
                        env tail-p)
                     (return-from try-compile-builtin (values t v end))))))
             (when (and (eq kw :mapcan) (not (env-find-fn env 'cl:mapcar))
                        (not (assoc 'cl:mapcar (comp-env-macros env))))
               (multiple-value-bind (v bb)
                   (compile-form `(cl-user::%nconc-list (mapcar ,@args)) env tail-p)
                 (values t v bb)))))))
      (:mapcar
       (when (and (eq op-sym 'cl:mapcar) (= n 2)
                  (not (eq (ir-func-name fn) 'cl-user::%mapcar1))
                  (not (eq (ir-func-name fn) 'cl:mapcar)))
         (let* ((fn-arg (first args))
                (fn-sym (and (consp fn-arg)
                             (sym-named-p (car fn-arg) "FUNCTION")
                             (= (length fn-arg) 2)
                             (symbolp (second fn-arg))
                             (second fn-arg))))
           (if (and fn-sym
                    (not (env-find-fn env fn-sym))
                    (not (gethash fn-sym *compile-macros*))
                    (not (member (sym-kw fn-sym)
                                 '(:quote :progn :if :let :let* :setq :function :lambda
                                   :flet :labels :block :return-from :tagbody :go :catch
                                   :throw :unwind-protect :multiple-value-call
                                   :multiple-value-prog1 :multiple-value-bind :the
                                   :locally :eval-when :load-time-value :symbol-macrolet
                                   :macrolet :progv))))
               (multiple-value-bind (inputs cur-bb)
                   (compile-args-list (if (zerop (comp-env-safety env)) (cdr args) args) env)
                 (if (ir-block-terminated-p cur-bb)
                     (values t (emit-const-literal fn cur-bb nil) cur-bb)
                     (let* ((callee (and (cdr inputs) (first inputs)))
                            (lst-val (if callee (second inputs) (first inputs)))
                            (p-vid (new-local-var-id fn))
                            (head-vid (new-local-var-id fn))
                            (tail-vid (new-local-var-id fn))
                            (nil-v (emit-const-literal fn cur-bb nil))
                            (hdr-bb (ir-new-block fn :mapcar-hdr))
                            (body-bb (ir-new-block fn :mapcar-body))
                            (first-bb (ir-new-block fn :mapcar-first))
                            (next-bb (ir-new-block fn :mapcar-next))
                            (step-bb (ir-new-block fn :mapcar-step))
                            (exit-bb (ir-new-block fn :mapcar-exit))
                            (self-p (and (eq fn-sym (ir-func-name fn))
                                         (not (ir-func-has-varargs-p fn))
                                         (= (ir-func-min-args fn) 1))))
                       (ir-emit fn cur-bb :var-set :args (list lst-val) :aux p-vid :has-dst nil)
                       (ir-emit fn cur-bb :var-set :args (list nil-v) :aux head-vid :has-dst nil)
                       (ir-emit fn cur-bb :var-set :args (list nil-v) :aux tail-vid :has-dst nil)
                       (ir-emit fn cur-bb :br :aux hdr-bb :has-dst nil)
                       ;; hdr-bb: branch directly on p (non-nil -> body-bb, nil -> exit-bb)
                       (let ((p (ir-emit fn hdr-bb :var-get :aux p-vid :rep :tagged :type :list)))
                         (ir-emit fn hdr-bb :cond-br :args (list p) :aux (cons body-bb exit-bb) :has-dst nil))
                       ;; body-bb: elem = (car p); r = (fn-sym elem); cell = (cons r nil)
                       (let* ((p (ir-emit fn body-bb :var-get :aux p-vid :rep :tagged :type :cons))
                              (checked (if callee (ir-emit fn body-bb :check-list :args (list p) :type :list) p))
                              (elem (ir-emit fn body-bb :car :args (list checked) :rep :tagged :type :top))
                              (r (cond (callee (ir-emit fn body-bb :call :args (list callee elem)))
                                       (self-p (ir-emit fn body-bb :call-self :args (list elem) :aux fn))
                                       (t (let ((sym-v (emit-const-literal fn body-bb fn-sym)))
                                            (ir-emit fn body-bb :call-sym :args (list sym-v elem)
                                                     :aux fn-sym)))))
                              (cell (ir-emit fn body-bb :cons
                                             :args (list r (emit-const-literal fn body-bb nil))
                                             :rep :tagged :type :cons))
                              (t0 (ir-emit fn body-bb :var-get :aux tail-vid :rep :tagged :type :list)))
                         (ir-emit fn body-bb :cond-br :args (list t0) :aux (cons next-bb first-bb) :has-dst nil)
                         ;; first-bb
                         (ir-emit fn first-bb :var-set :args (list cell) :aux head-vid :has-dst nil)
                         (ir-emit fn first-bb :var-set :args (list cell) :aux tail-vid :has-dst nil)
                         (ir-emit fn first-bb :br :aux step-bb :has-dst nil)
                         ;; next-bb
                         (ir-emit fn next-bb :rplacd :args (list t0 cell) :has-dst nil)
                         (ir-emit fn next-bb :var-set :args (list cell) :aux tail-vid :has-dst nil)
                         (ir-emit fn next-bb :br :aux step-bb :has-dst nil)
                         ;; step-bb
                         (let ((nxt (ir-emit fn step-bb :cdr :args (list p) :rep :tagged :type :list)))
                           (ir-emit fn step-bb :var-set :args (list nxt) :aux p-vid :has-dst nil)
                           (ir-emit fn step-bb :br :aux hdr-bb :has-dst nil)))
                       ;; exit-bb
                       (values t (ir-emit fn exit-bb :var-get :aux head-vid :rep :tagged :type :list) exit-bb))))
               (multiple-value-bind (vs bb) (compile-args-list args env)
                 (let* ((sym-v (emit-const-literal fn bb 'cl-user::%mapcar1))
                        (call-op (if tail-p :tail-call-sym :call-sym)))
                   (values t (ir-emit fn bb call-op
                                      :args (list sym-v (first vs) (second vs))
                                      :aux 'cl-user::%mapcar1
                                      :rep :tagged :type :list)
                           bb)))))))
      (:get
       (when (and (eq op-sym 'cl:get) (= n 2)
                  (not (eq (ir-func-name fn) 'cl-user::%get2))
                  (not (eq (ir-func-name fn) 'cl:get)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let* ((sym-v (emit-const-literal fn bb 'cl-user::%get2))
                  (call-op (if tail-p :tail-call-sym :call-sym)))
             (values t (ir-emit fn bb call-op
                                :args (list sym-v (first vs) (second vs))
                                :aux 'cl-user::%get2
                                :rep :tagged :type :top)
                     bb)))))
      (:getf
       (when (and (eq op-sym 'cl:getf) (= n 2)
                  (not (eq (ir-func-name fn) 'cl-user::%getf2))
                  (not (eq (ir-func-name fn) 'cl:getf)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (let* ((sym-v (emit-const-literal fn bb 'cl-user::%getf2))
                  (call-op (if tail-p :tail-call-sym :call-sym)))
             (values t (ir-emit fn bb call-op
                                :args (list sym-v (first vs) (second vs))
                                :aux 'cl-user::%getf2
                                :rep :tagged :type :top)
                     bb)))))
      (:make-array
       (when (and (eq op-sym 'cl:make-array) (>= n 1) (oddp n))
         (let ((et-spec t)
               (simple-ok t)
               (kw-tail (cdr args)))
           (loop while (and kw-tail simple-ok) do
             (let ((k (first kw-tail))
                   (v (second kw-tail)))
               (cond
                 ((eq k :element-type)
                  (cond
                    ((and (consp v) (eq (car v) 'quote) (= (length v) 2))
                     (setf et-spec (second v)))
                    ((eq v t) (setf et-spec t))
                    (t (setf simple-ok nil))))
                 ((member k '(:initial-element :initial-contents))
                  nil)
                 ((and (member k '(:adjustable :fill-pointer :displaced-to)) (null v))
                  nil)
                 (t (setf simple-ok nil)))
               (setf kw-tail (cddr kw-tail))))
           (when simple-ok
             (multiple-value-bind (vs bb) (compile-args-list args env)
               (let* ((dim-v (first vs))
                      (res-ty (if (or (type-subtypep (ir-val-type dim-v) :integer)
                                      (and (ir-val-const-p dim-v)
                                           (integerp (ir-val-const-val dim-v))))
                                  (parse-cl-type `(simple-array ,et-spec (*)))
                                  :array))
                      (sym-v (emit-const-literal fn bb op-sym))
                      (call-op (if tail-p :tail-call-sym :call-sym)))
                 (values t (ir-emit fn bb call-op
                                    :args (cons sym-v vs)
                                    :aux op-sym
                                    :rep :tagged :type res-ty)
                         bb)))))))
      (:symbol-value
       (when (and (eq op-sym 'cl:symbol-value) (not (env-notinline-p env op-sym))
                  (= n 1) (consp (first args)) (eq (caar args) 'quote)
                  (= (length (first args)) 2) (symbolp (second (first args))) (second (first args)))
         (multiple-value-bind (vs bb) (compile-args-list args env)
           (values t (ir-emit fn bb :checked-sym-val :args vs :aux (second (first args))) bb))))
      (:typep
       (when (and *jit-runtime-mode* (eq op-sym 'cl:typep) (= n 2)
                  (not (env-notinline-p env op-sym)) (symbolp (second args))
                  (fboundp 'cl-user::%cached-named-typep))
         (let* ((name (second args)) (binding (env-find-var env name))
                (init (and binding (eq (var-binding-kind binding) :local)
                           (eq (var-binding-owner-fn binding) fn) (var-binding-val binding)))
                (def (and init (ir-val-def init)))
                (literal (when (and def (eq (ir-insn-op def) :const-pool))
                           (aref (ir-func-consts fn) (ir-insn-aux def)))))
           (multiple-value-bind (value bb)
               (compile-form
                (if (and literal (symbolp literal) *analysis-active*
                         (not (and *mutated-vars* (gethash name *mutated-vars*))))
                    `(typep ,(first args) ',literal)
                    `(cl-user::%cached-named-typep ,@args (load-time-value (list nil))))
                env tail-p)
             (values t value bb)))))
      (:funcall
       (when (and (eq op-sym 'cl:funcall) (not (env-notinline-p env op-sym)))
         (when (and (consp (first args)) (eq (caar args) 'cl:funcall))
           (let ((expanded (inline-curried-call args env)))
             (when expanded
               (multiple-value-bind (v bb) (compile-form expanded env tail-p)
                 (return-from try-compile-builtin (values t v bb))))))
         (let ((lam (literal-lambda (first args))))
           (when lam
             (multiple-value-bind (v bb) (compile-form (cons lam (cdr args)) env tail-p)
               (return-from try-compile-builtin (values t v bb)))))
         (when (and (= n 3) (equal (first args) '(function (setf symbol-value)))
                    (not (env-find-fn env '(setf symbol-value)))
                    (not (env-notinline-p env '(setf symbol-value))))
           (let* ((form (third args))
                  (vb (and (symbolp form) (env-find-var env form)))
                  (init (and vb (eq (var-binding-kind vb) :local)
                             (not (and *mutated-vars* (gethash form *mutated-vars*)))
                             (var-binding-val vb)))
                  (def (and init (ir-val-def init)))
                  (sym (if (and def (eq (ir-insn-op def) :const-pool)
                                (eq (var-binding-owner-fn vb) fn))
                           (aref (ir-func-consts fn) (ir-insn-aux def))
                           (and (consp form) (eq (car form) 'quote) (second form)))))
             (when (and sym (symbolp sym) (gethash sym *compile-specials*) (not (constantp sym)))
               (multiple-value-bind (vs bb) (compile-args-list (cdr args) env)
                 (ir-emit fn bb :sym-set-val :args (reverse vs) :has-dst nil)
                 (return-from try-compile-builtin (values t (first vs) bb))))))
         (when (and (= n 3)
                    (member (first args) '((function (setf car)) (function (setf cdr))) :test #'equal)
                    (not (env-find-fn env (second (first args))))
                    (not (env-notinline-p env (second (first args)))))
           (let ((v (gensym)) (c (gensym))
                 (mutator (if (eq (second (second (first args))) 'car) 'rplaca 'rplacd)))
             (multiple-value-bind (r bb)
                 (compile-form `(let ((,v ,(second args)) (,c ,(third args)))
                                  (,mutator ,c ,v) ,v) env tail-p)
               (return-from try-compile-builtin (values t r bb))))))
       (when (and *jit-runtime-mode* (eq op-sym 'cl:funcall) (symbolp (first args))
                  (fboundp 'cl-user::%expand-gf-call))
         (let* ((binding (env-find-var env (first args)))
                (v (and binding (eq (var-binding-kind binding) :local) (var-binding-val binding)))
                (def (and v (ir-val-def v)))
                (name (and def (eq (ir-insn-op def) :sym-fn) (ir-insn-aux def))))
           (when (and name (not (env-notinline-p env name))
                      (eq (compiler-macro-function name) (symbol-function 'cl-user::%expand-gf-call)))
             (let* ((form `(funcall (function ,name) ,@(cdr args)))
                    (expanded (cl-user::%expand-gf-call form nil (first args))))
               (unless (eq expanded form)
                 (multiple-value-bind (v bb) (compile-form expanded env tail-p)
                   (return-from try-compile-builtin (values t v bb))))))))
       (when (and (= n 4) (eq op-sym 'cl:funcall)
                  (equal (first args) '(function (setf gethash)))
                  (not (env-notinline-p env op-sym))
                  (notany (lambda (name) (or (env-find-fn env name) (env-notinline-p env name)))
                          '(cons gethash (setf gethash))))
         (let ((value (second args)) (key (third args)) (table (fourth args)))
           (when (and (consp value) (eq (car value) 'cons) (= (length value) 3)
                      (equal (third value) (list 'gethash key table))
                      (every (lambda (var)
                               (let ((binding (and (symbolp var) (env-find-var env var))))
                                 (and binding (eq (var-binding-kind binding) :local))))
                             (list (second value) key table))
                      (not (assoc 'gethash (comp-env-macros env)))
                      (not (assoc 'cons (comp-env-macros env))))
             (multiple-value-bind (r bb)
                 (compile-form `(col::%ht-push ,(second value) ,key ,table) env tail-p)
               (return-from try-compile-builtin (values t r bb))))))
       (when (and (= n 4) (eq op-sym 'cl:funcall)
                  (equal (first args) '(function (setf svref)))
                  (not (env-find-fn env '(setf svref)))
                  (not (env-notinline-p env '(setf svref))))
         (multiple-value-bind (vs bb) (compile-args-list (cdr args) env)
           (return-from try-compile-builtin
             (values t (ir-emit fn bb :checked-svset :args vs :type (ir-val-type (first vs))) bb))))
       (when (>= n 1)
         (let* ((farg (first args))
                (setter-acc
                  (when (and (= n 3)
                             (consp farg) (sym-named-p (car farg) "FUNCTION")
                             (= (length farg) 2)
                             (consp (second farg)) (sym-named-p (car (second farg)) "SETF")
                             (= (length (second farg)) 2)
                             (symbolp (second (second farg)))
                             (not (env-find-fn env (second farg)))
                             (not (equal (ir-func-name fn) (second farg))))
                    (second (second farg))))
                (slot-idx (and setter-acc (gethash setter-acc *compile-struct-setters*))))
           (when (and (>= (comp-env-safety env) 1)
                      (consp farg) (eq (car farg) 'quote)
                      (consp (cdr farg)) (null (cddr farg))
                      (second farg) (symbolp (second farg)))
             (multiple-value-bind (vs bb) (compile-args-list (cdr args) env)
               (let* ((name (second farg))
                      (sym (emit-const-literal fn bb name))
                      (op (if tail-p :tail-call-sym :call-sym)))
                 (return-from try-compile-builtin
                   (values t (ir-emit fn bb op :args (cons sym vs) :aux name
                                      :rep :tagged :type :top) bb)))))
           (if slot-idx
               (multiple-value-bind (vs bb) (compile-args-list (cdr args) env)
                 (let ((idx-v (emit-const-literal fn bb slot-idx)))
                   (ir-emit fn bb :inst-set :args (list (second vs) idx-v (first vs)) :has-dst nil)
                   (values t (first vs) bb)))
               (multiple-value-bind (vs bb) (compile-args-list args env)
                 (let ((op (if tail-p :tail-call :call)))
                   (values t (ir-emit fn bb op :args vs :rep :tagged :type :top) bb)))))))
      ((:%hash-base-codes :%hash-wide-codes)
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :hash-string-codes :args vs :aux (eq kw :%hash-wide-codes)
                            :rep :tagged :type :fixnum) bb)))
      (:%long-octets=
       (multiple-value-bind (vs bb) (compile-args-list args env)
         (values t (ir-emit fn bb :long-octets= :args vs :rep :tagged :type :symbol) bb)))
      (t (values nil nil nil)))))

;;; ============================================================================
;;; Special Forms & General Expression Compilation
;;; ============================================================================

(defun specialize-double-recursion (name params forms)
  ;; Prove the result and every recursive argument double under the entry guard.
  (let ((form (first forms)) (worker (gensym "DOUBLE-WORKER"))
        (recursive nil) (float-literal nil))
    (unless (and (null (cdr forms)) (consp form) (eq (first form) 'block)
                 (eq (second form) name) (= (length form) 3))
      (return-from specialize-double-recursion forms))
    (labels ((number-form (x)
               (cond ((member x params :test #'eq) x)
                     ((typep x 'double-float) (setf float-literal t) x)
                     ((atom x) (return-from specialize-double-recursion forms))
                     ((and (eq (car x) name) (= (length (cdr x)) (length params)))
                      (setf recursive t)
                      `(the double-float (,worker ,@(mapcar #'number-form (cdr x)))))
                     ((and (member (car x) '(+ - *)) (= (length x) 3))
                      (cons (car x) (mapcar #'number-form (cdr x))))
                     ((and (eq (car x) 'if) (= (length x) 4)
                           (consp (second x)) (= (length (second x)) 3)
                           (member (car (second x)) '(< <= = > >=)))
                      `(if (,(car (second x)) ,@(mapcar #'number-form (cdr (second x))))
                           ,(number-form (third x)) ,(number-form (fourth x))))
                     (t (return-from specialize-double-recursion forms)))))
      (let ((fast (number-form (third form))))
        (if (and recursive float-literal)
            (list `(block ,name
                     (if (and ,@(loop for p in params collect `(typep ,p 'double-float)))
                         (labels ((,worker ,params (declare (double-float ,@params)) ,fast))
                           (,worker ,@params))
                         ,(third form))))
            forms)))))

(defun compact-closure-captures (fn bindings)
  ;; Nested closures materialize their captures with ENV-REF in this function.
  (when (and bindings (not (ir-func-local-funcs fn)))
    (let ((refs nil) (indices (make-array (length bindings) :initial-element nil)) (next 0))
      (loop for bb across (ir-func-blocks fn) do
        (loop for insn across (ir-block-insns bb) when (eq (ir-insn-op insn) :env-ref) do
          (push insn refs)
          (setf (aref indices (ir-insn-aux insn)) t)))
      (setq bindings (loop for vb in bindings for i from 0 when (aref indices i) collect vb
                           and do (setf (aref indices i) next) (incf next)))
      (dolist (insn refs) (setf (ir-insn-aux insn) (aref indices (ir-insn-aux insn))))
      (setf (ir-func-env-count fn) next)))
  bindings)

(defun compile-lambda (name ll body outer-env &key is-local)
  "Compile (lambda ll . body) into an ir-func. Returns (values ir-func env-capture-vals)."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((pll (parse-ordinary-lambda-list ll))
         (req (parsed-ll-req pll))
         (opt (parsed-ll-opt pll))
         (rest-var (parsed-ll-rest pll))
         (keys (parsed-ll-key pll))
         (aux (parsed-ll-aux pll))
         (has-varargs (or opt rest-var (parsed-ll-key-p pll)))
         (min-args (length req))
         (max-args (if (or rest-var (parsed-ll-key-p pll)) nil (+ min-args (length opt))))
         (needs-arg-save (or rest-var
                             (parsed-ll-key-p pll)
                             (and opt (or (null max-args) (> max-args 6))))))
    (multiple-value-bind (decls doc body-forms) (split-declarations-and-body body t)
      (when (and name (symbolp name) (null decls) (null (comp-env-cur-fn outer-env))
                 (null (comp-env-fns outer-env)) (null (comp-env-macros outer-env))
                 req (equal req ll) (notany (lambda (p) (env-special-p outer-env p)) req))
        (setf body-forms (specialize-double-recursion name req body-forms)))
      ;; If top-level (no analysis active), run capture/mutation analysis!
      (let* ((run-analysis (not *analysis-active*))
             (inner-fn (make-ir-func name
                                     :speed (comp-env-speed outer-env)
                                     :safety (comp-env-safety outer-env)
                                     :debug (comp-env-debug outer-env)))
             (entry-bb (ir-func-entry-block inner-fn)))
        (setf (ir-func-docstring inner-fn) doc
              (ir-func-lambda-list inner-fn) ll
              (ir-func-min-args inner-fn) min-args
              (ir-func-max-args inner-fn) max-args
              (ir-func-has-varargs-p inner-fn) has-varargs
              (ir-func-needs-arg-save-p inner-fn) needs-arg-save
              (ir-func-is-local-p inner-fn) is-local
              (ir-func-parent-func inner-fn) (comp-env-cur-fn outer-env))

        ;; Build closure captures from outer-env!
        (let ((capture-bindings nil)
              (capture-src-bindings nil)
              (env-idx 0)
              (outer-vars (comp-env-vars outer-env)))
          (when outer-vars
            (dolist (vb outer-vars)
              (when (and (not (eq (var-binding-kind vb) :symbol-macro))
                         (let ((vn (var-binding-name vb)))
                           (not (dolist (cb capture-bindings nil)
                                  (when (eq (var-binding-name cb) vn) (return t))))))
                ;; Only capture if outer var is actually captured (or always if no analysis ran)
                (when (or (not *analysis-active*)
                          (and *captured-vars* (gethash (var-binding-name vb) *captured-vars*)))
                  (let ((new-kind (case (var-binding-kind vb)
                                    ((:cell :env-cell) :env-cell)
                                    (t :env))))
                    (push (make-var-binding :name (var-binding-name vb)
                                            :kind new-kind
                                            :var-id env-idx
                                            :type (var-binding-type vb)
                                            :owner-fn inner-fn)
                          capture-bindings)
                    (push vb capture-src-bindings)
                    (incf env-idx))))))
          (setf capture-bindings (nreverse capture-bindings)
                capture-src-bindings (nreverse capture-src-bindings)
                (ir-func-env-count inner-fn) env-idx)

          ;; Build inner compilation environment
          (let* ((sym-macs (when outer-vars
                             (let ((acc nil))
                               (dolist (vb outer-vars)
                                 (when (eq (var-binding-kind vb) :symbol-macro)
                                   (push vb acc)))
                               (nreverse acc))))
                 (base-env (make-comp-env
                            :vars (if sym-macs
                                      (append capture-bindings sym-macs)
                                      capture-bindings)
                            :fns (comp-env-fns outer-env)
                            :macros (comp-env-macros outer-env)
                            :blocks (comp-env-blocks outer-env)
                            :tagbodies (comp-env-tagbodies outer-env)
                            :specials (comp-env-specials outer-env)
                            :types (comp-env-types outer-env)
                            :notinline (comp-env-notinline outer-env)
                            :speed (comp-env-speed outer-env)
                            :safety (comp-env-safety outer-env)
                            :debug (comp-env-debug outer-env)
                            :bind-depth 0
                            :unwind-depth 0
                            :uwp-depth 0
                            :cur-fn inner-fn
                            :cur-bb entry-bb))
                 (body-env (apply-declarations base-env decls t)))
            (setf (ir-func-speed inner-fn) (comp-env-speed body-env)
                  (ir-func-safety inner-fn) (comp-env-safety body-env)
                  (ir-func-debug inner-fn) (comp-env-debug body-env))

            (let ((*analysis-active* t)
                  (*mutated-vars* *mutated-vars*)
                  (*captured-vars* *captured-vars*)
                  (*escaping-blocks* *escaping-blocks*)
                  (*escaping-tags* *escaping-tags*)
                  (*macroexpand-cache* (if run-analysis
                                           (cons nil nil)
                                           *macroexpand-cache*))
                  (*compiler-macro-cache* (if run-analysis
                                              (cons nil nil)
                                              *compiler-macro-cache*)))
              (when run-analysis
                (let ((init-bound (copy-list req)))
                  (dolist (o opt)
                    (push (first o) init-bound)
                    (when (third o) (push (third o) init-bound)))
                  (when rest-var (push rest-var init-bound))
                  (dolist (k keys)
                    (push (second k) init-bound)
                    (when (fourth k) (push (fourth k) init-bound)))
                  (dolist (a aux)
                    (push (first a) init-bound))
                  (multiple-value-setq (*mutated-vars* *captured-vars* *escaping-blocks* *escaping-tags*)
                    (analyze-mutated-and-captured body-forms body-env init-bound))))

              ;; Emit ALL incoming register args (:arg, :opt-arg, :nargs) at top of entry-bb
              ;; before any :cell-make or :bind-special so live ranges & GC masks are exact!
              (let ((cur-env body-env)
                    (cur-bb entry-bb)
                    (n-special-binds 0)
                    (param-vals nil)
                    (opt-nargs-val nil)
                    (opt-arg-vals nil))
                (loop for r in req for idx from 0 do
                  (let* ((ty (env-var-type cur-env r outer-env))
                         (pv (ir-emit inner-fn cur-bb :arg :aux idx :rep :tagged :type ty)))
                    (push pv param-vals)))
                (setf param-vals (nreverse param-vals))
                (setf (ir-func-params inner-fn) param-vals)
                (when (and opt (not needs-arg-save))
                  (setf opt-nargs-val (ir-emit inner-fn cur-bb :nargs :rep :i64 :type :fixnum))
                  (let ((ovs nil))
                    (loop for opt-spec in opt for idx from min-args do
                      (let* ((ovar (first opt-spec))
                             (ty (env-var-type cur-env ovar outer-env)))
                        (push (ir-emit inner-fn cur-bb :opt-arg :aux idx :rep :tagged :type ty) ovs)))
                    (setf opt-arg-vals (nreverse ovs))))

                ;; Bind required parameters
                (loop for r in req for pv in param-vals do
                  (let ((ty (env-var-type cur-env r outer-env)))
                    (multiple-value-bind (ne sb)
                        (bind-new-var (env-with-bb cur-env cur-bb) r pv :decl-type ty)
                      (setf cur-env ne)
                      (when sb (incf n-special-binds)))))

                ;; Bind &optional parameters
                (when opt
                  (let ((nargs-val (or opt-nargs-val
                                       (ir-emit inner-fn cur-bb :nargs :rep :i64 :type :fixnum)))
                        (opt-cur opt-arg-vals))
                    (loop for (ovar oinit osvar) in opt for idx from min-args do
                      (let* ((ty (env-var-type cur-env ovar outer-env))
                             (vid (new-local-var-id inner-fn))
                             (svid (when osvar (new-local-var-id inner-fn)))
                             (then-bb (ir-new-block inner-fn :opt-supplied))
                             (else-bb (ir-new-block inner-fn :opt-default))
                             (join-bb (ir-new-block inner-fn :opt-join))
                             (idx-v (ir-emit inner-fn cur-bb :const-i64 :aux idx :rep :i64 :type :fixnum)))
                        (setf (ir-val-const-p idx-v) t (ir-val-const-val idx-v) idx)
                        (let ((cmp (ir-emit inner-fn cur-bb :icmp-bool :args (list nargs-val idx-v) :aux :>
                                            :rep :tagged :type :symbol)))
                          (ir-emit inner-fn cur-bb :cond-br :args (list cmp)
                                   :aux (cons then-bb else-bb) :has-dst nil))
                        ;; Supplied branch
                        (let ((av (if opt-cur
                                      (prog1 (car opt-cur) (setf opt-cur (cdr opt-cur)))
                                      (ir-emit inner-fn then-bb :arg-dyn :aux idx :rep :tagged :type ty))))
                          (ir-emit inner-fn then-bb :var-set :args (list av) :aux vid :has-dst nil)
                          (when svid
                            (let ((tv (emit-const-literal inner-fn then-bb t)))
                              (ir-emit inner-fn then-bb :var-set :args (list tv) :aux svid :has-dst nil)))
                          (ir-emit inner-fn then-bb :br :aux join-bb :has-dst nil))
                        ;; Default branch
                        (multiple-value-bind (dv d-bb)
                            (compile-form oinit (copy-env cur-env :cur-bb else-bb) nil)
                          (ir-emit inner-fn d-bb :var-set :args (list dv) :aux vid :has-dst nil)
                          (when svid
                            (let ((nv (emit-const-literal inner-fn d-bb nil)))
                              (ir-emit inner-fn d-bb :var-set :args (list nv) :aux svid :has-dst nil)))
                          (ir-emit inner-fn d-bb :br :aux join-bb :has-dst nil))
                        (setf cur-bb join-bb)
                        (let ((final-v (ir-emit inner-fn cur-bb :var-get :aux vid :rep :tagged :type ty)))
                          (multiple-value-bind (ne sb)
                              (bind-new-var (env-with-bb cur-env cur-bb) ovar final-v :decl-type ty)
                            (setf cur-env ne)
                            (when sb (incf n-special-binds))))
                        (when osvar
                          (let ((final-sv (ir-emit inner-fn cur-bb :var-get :aux svid :rep :tagged :type :symbol)))
                            (multiple-value-bind (ne sb)
                                (bind-new-var (env-with-bb cur-env cur-bb) osvar final-sv :decl-type :symbol)
                              (setf cur-env ne)
                              (when sb (incf n-special-binds)))))))))

                ;; Bind &rest parameter (build list from args[rest-start .. nargs-1])
                (when rest-var
                  (let* ((rest-start (+ min-args (length opt)))
                         (rv (ir-emit inner-fn cur-bb :rest-list :aux rest-start
                                      :rep :tagged :type :list)))
                    (multiple-value-bind (ne sb)
                        (bind-new-var (env-with-bb cur-env cur-bb) rest-var rv :decl-type :list)
                      (setf cur-env ne)
                      (when sb (incf n-special-binds)))))

                ;; Bind &key parameters (and validate keyword args when safety > 0)
                (when (parsed-ll-key-p pll)
                  (let* ((key-start (+ min-args (length opt)))
                         (validate-p (> (comp-env-safety cur-env) 0))
                         (allow-other-p (parsed-ll-allow-other-keys-p pll))
                         (check-unknown-p (and validate-p (not allow-other-p))))
                    (if (or (>= (length keys) 2) validate-p)
                        ;; Single-pass O(M) keyword argument scan (leftmost keyword wins!)
                        (let* ((nkeys (length keys))
                               (scan-vids (loop repeat nkeys collect (new-local-var-id inner-fn)))
                               (aok-vid (when check-unknown-p (new-local-var-id inner-fn)))
                               (bad-vid (when check-unknown-p (new-local-var-id inner-fn)))
                               (idx-vid (new-local-var-id inner-fn))
                               (nargs-v (ir-emit inner-fn cur-bb :nargs :rep :i64 :type :fixnum))
                               (unb-v (ir-emit inner-fn cur-bb :const-tagged :aux +unbound+ :rep :tagged :type :top))
                               (start-tag (emit-const-literal inner-fn cur-bb key-start))
                               (ks-i64 (ir-emit inner-fn cur-bb :const-i64 :aux key-start :rep :i64 :type :fixnum))
                               (zero-i64 (ir-emit inner-fn cur-bb :const-i64 :aux 0 :rep :i64 :type :fixnum))
                               (has-kw-bb (ir-new-block inner-fn :key-has-kw))
                               (hdr-bb (ir-new-block inner-fn :key-scan-hdr))
                               (body-bb (ir-new-block inner-fn :key-scan-body))
                               (step-bb (ir-new-block inner-fn :key-scan-step))
                               (post-bb (ir-new-block inner-fn :key-post-scan))
                               (done-bb (ir-new-block inner-fn :key-scan-done)))
                          (setf (ir-val-const-p ks-i64) t (ir-val-const-val ks-i64) key-start
                                (ir-val-const-p zero-i64) t (ir-val-const-val zero-i64) 0)
                          (dolist (sv scan-vids)
                            (ir-emit inner-fn cur-bb :var-set :args (list unb-v) :aux sv :has-dst nil))
                          (when check-unknown-p
                            (ir-emit inner-fn cur-bb :var-set :args (list unb-v) :aux aok-vid :has-dst nil)
                            (ir-emit inner-fn cur-bb :var-set :args (list unb-v) :aux bad-vid :has-dst nil))
                          ;; Fast skip when no keyword arguments supplied (nargs <= key-start)
                          (let* ((rem-i64 (ir-emit inner-fn cur-bb :isub :args (list nargs-v ks-i64) :rep :i64 :type :fixnum))
                                 (any-kw (ir-emit inner-fn cur-bb :icmp-bool :args (list rem-i64 zero-i64)
                                                  :aux :> :rep :tagged :type :symbol)))
                            (ir-emit inner-fn cur-bb :cond-br :args (list any-kw)
                                     :aux (cons has-kw-bb done-bb) :has-dst nil)
                            ;; Odd keyword count check when validate-p
                            (if validate-p
                                (let ((one-odd (ir-emit inner-fn has-kw-bb :const-i64 :aux 1 :rep :i64 :type :fixnum))
                                      (odd-bb (ir-new-block inner-fn :key-odd-err))
                                      (even-bb (ir-new-block inner-fn :key-even)))
                                  (setf (ir-val-const-p one-odd) t (ir-val-const-val one-odd) 1)
                                  (let* ((lsb (ir-emit inner-fn has-kw-bb :iand :args (list rem-i64 one-odd) :rep :i64 :type :fixnum))
                                         (is-odd (ir-emit inner-fn has-kw-bb :icmp-bool :args (list lsb zero-i64)
                                                          :aux :/= :rep :tagged :type :symbol)))
                                    (ir-emit inner-fn has-kw-bb :cond-br :args (list is-odd)
                                             :aux (cons odd-bb even-bb) :has-dst nil)
                                    (let ((err-sym-v (emit-const-literal inner-fn odd-bb 'cl-user::%key-odd-error))
                                          (fn-name-v (emit-const-literal inner-fn odd-bb name)))
                                      (ir-emit inner-fn odd-bb :call-sym :args (list err-sym-v fn-name-v)
                                               :aux 'cl-user::%key-odd-error :rep :tagged :type :top)
                                      (ir-emit inner-fn odd-bb :ret :args (list (emit-const-literal inner-fn odd-bb nil)) :has-dst nil))
                                    (ir-emit inner-fn even-bb :var-set :args (list start-tag) :aux idx-vid :has-dst nil)
                                    (ir-emit inner-fn even-bb :br :aux hdr-bb :has-dst nil)))
                                (progn
                                  (ir-emit inner-fn has-kw-bb :var-set :args (list start-tag) :aux idx-vid :has-dst nil)
                                  (ir-emit inner-fn has-kw-bb :br :aux hdr-bb :has-dst nil))))
                          ;; hdr-bb: while idx + 1 < nargs
                          (let* ((idx-tag (ir-emit inner-fn hdr-bb :var-get :aux idx-vid :rep :tagged :type :fixnum))
                                 (idx-i64 (ir-emit inner-fn hdr-bb :unbox-fixnum :args (list idx-tag) :rep :i64 :type :fixnum))
                                 (one-i64 (ir-emit inner-fn hdr-bb :const-i64 :aux 1 :rep :i64 :type :fixnum)))
                            (setf (ir-val-const-p one-i64) t (ir-val-const-val one-i64) 1)
                            (let* ((idx1-i64 (ir-emit inner-fn hdr-bb :iadd :args (list idx-i64 one-i64) :rep :i64 :type :fixnum))
                                   (has-pair (ir-emit inner-fn hdr-bb :icmp-bool :args (list idx1-i64 nargs-v)
                                                      :aux :< :rep :tagged :type :symbol)))
                              (ir-emit inner-fn hdr-bb :cond-br :args (list has-pair)
                                       :aux (cons body-bb post-bb) :has-dst nil)
                              ;; body-bb: load k = arg[idx], v = arg[idx+1], dispatch on k
                              (let* ((k-val (ir-emit inner-fn body-bb :arg-dyn-idx :args (list idx-i64)
                                                     :rep :tagged :type :top))
                                     (v-val (ir-emit inner-fn body-bb :arg-dyn-idx :args (list idx1-i64)
                                                     :rep :tagged :type :top))
                                     (miss-bb (if check-unknown-p
                                                  (ir-new-block inner-fn :key-miss)
                                                  step-bb))
                                     (chk-bb body-bb))
                                (if (= nkeys 0)
                                    (ir-emit inner-fn chk-bb :br :aux miss-bb :has-dst nil)
                                    (loop for k in keys for sv in scan-vids for j from 0 do
                                      (let* ((kw (first k))
                                             (next-bb (if (< j (1- nkeys))
                                                          (ir-new-block inner-fn :key-chk)
                                                          miss-bb))
                                             (hit-bb (ir-new-block inner-fn :key-hit))
                                             (set-bb (ir-new-block inner-fn :key-set))
                                             (kw-v (emit-const-literal inner-fn chk-bb kw))
                                             (eqv (ir-emit inner-fn chk-bb :eq :args (list k-val kw-v)
                                                           :rep :tagged :type :symbol)))
                                        (ir-emit inner-fn chk-bb :cond-br :args (list eqv)
                                                 :aux (cons hit-bb next-bb) :has-dst nil)
                                        ;; Only store if still +unbound+ (leftmost keyword wins!)
                                        (let* ((cur-v (ir-emit inner-fn hit-bb :var-get :aux sv :rep :tagged :type :top))
                                               (still-unb (ir-emit inner-fn hit-bb :eq-imm :args (list cur-v)
                                                                   :aux +unbound+ :rep :tagged :type :symbol)))
                                          (ir-emit inner-fn hit-bb :cond-br :args (list still-unb)
                                                   :aux (cons set-bb step-bb) :has-dst nil))
                                        (ir-emit inner-fn set-bb :var-set :args (list v-val) :aux sv :has-dst nil)
                                        (when (and check-unknown-p (eq kw :allow-other-keys))
                                          (ir-emit inner-fn set-bb :var-set :args (list v-val) :aux aok-vid :has-dst nil))
                                        (ir-emit inner-fn set-bb :br :aux step-bb :has-dst nil)
                                        (setf chk-bb next-bb))))
                                ;; miss-bb: check :allow-other-keys else record unknown key
                                (when check-unknown-p
                                  (let* ((aok-kw-v (emit-const-literal inner-fn miss-bb :allow-other-keys))
                                         (is-aok (ir-emit inner-fn miss-bb :eq :args (list k-val aok-kw-v)
                                                          :rep :tagged :type :symbol))
                                         (aok-hit-bb (ir-new-block inner-fn :key-aok-hit))
                                         (aok-set-bb (ir-new-block inner-fn :key-aok-set))
                                         (bad-hit-bb (ir-new-block inner-fn :key-bad-hit))
                                         (bad-set-bb (ir-new-block inner-fn :key-bad-set)))
                                    (ir-emit inner-fn miss-bb :cond-br :args (list is-aok)
                                             :aux (cons aok-hit-bb bad-hit-bb) :has-dst nil)
                                    ;; Record leftmost :allow-other-keys value
                                    (let* ((cur-aok (ir-emit inner-fn aok-hit-bb :var-get :aux aok-vid :rep :tagged :type :top))
                                           (aok-unb (ir-emit inner-fn aok-hit-bb :eq-imm :args (list cur-aok)
                                                             :aux +unbound+ :rep :tagged :type :symbol)))
                                      (ir-emit inner-fn aok-hit-bb :cond-br :args (list aok-unb)
                                               :aux (cons aok-set-bb step-bb) :has-dst nil))
                                    (ir-emit inner-fn aok-set-bb :var-set :args (list v-val) :aux aok-vid :has-dst nil)
                                    (ir-emit inner-fn aok-set-bb :br :aux step-bb :has-dst nil)
                                    ;; Record leftmost unknown key
                                    (let* ((cur-bad (ir-emit inner-fn bad-hit-bb :var-get :aux bad-vid :rep :tagged :type :top))
                                           (bad-unb (ir-emit inner-fn bad-hit-bb :eq-imm :args (list cur-bad)
                                                             :aux +unbound+ :rep :tagged :type :symbol)))
                                      (ir-emit inner-fn bad-hit-bb :cond-br :args (list bad-unb)
                                               :aux (cons bad-set-bb step-bb) :has-dst nil))
                                    (ir-emit inner-fn bad-set-bb :var-set :args (list k-val) :aux bad-vid :has-dst nil)
                                    (ir-emit inner-fn bad-set-bb :br :aux step-bb :has-dst nil))))
                              ;; step-bb: idx += 2
                              (let ((two-i64 (ir-emit inner-fn step-bb :const-i64 :aux 2 :rep :i64 :type :fixnum)))
                                (setf (ir-val-const-p two-i64) t (ir-val-const-val two-i64) 2)
                                (let* ((nxt-i64 (ir-emit inner-fn step-bb :iadd :args (list idx-i64 two-i64)
                                                         :rep :i64 :type :fixnum))
                                       (nxt-tag (ir-emit inner-fn step-bb :box-fixnum :args (list nxt-i64)
                                                         :rep :tagged :type :fixnum)))
                                  (ir-emit inner-fn step-bb :var-set :args (list nxt-tag) :aux idx-vid :has-dst nil)
                                  (ir-emit inner-fn step-bb :br :aux hdr-bb :has-dst nil)))))
                          ;; post-bb: if unknown key seen and leftmost :allow-other-keys is unbound/nil -> signal error!
                          (if check-unknown-p
                              (let* ((bad-v (ir-emit inner-fn post-bb :var-get :aux bad-vid :rep :tagged :type :top))
                                     (no-bad (ir-emit inner-fn post-bb :eq-imm :args (list bad-v)
                                                      :aux +unbound+ :rep :tagged :type :symbol))
                                     (chk-aok-bb (ir-new-block inner-fn :key-chk-aok))
                                     (chk-aok2-bb (ir-new-block inner-fn :key-chk-aok2))
                                     (unk-err-bb (ir-new-block inner-fn :key-unk-err)))
                                (ir-emit inner-fn post-bb :cond-br :args (list no-bad)
                                         :aux (cons done-bb chk-aok-bb) :has-dst nil)
                                (let* ((aok-v (ir-emit inner-fn chk-aok-bb :var-get :aux aok-vid :rep :tagged :type :top))
                                       (aok-unb (ir-emit inner-fn chk-aok-bb :eq-imm :args (list aok-v)
                                                         :aux +unbound+ :rep :tagged :type :symbol)))
                                  (ir-emit inner-fn chk-aok-bb :cond-br :args (list aok-unb)
                                           :aux (cons unk-err-bb chk-aok2-bb) :has-dst nil)
                                  ;; aok-v is bound; if non-nil allow, if nil signal error!
                                  (ir-emit inner-fn chk-aok2-bb :cond-br :args (list aok-v)
                                           :aux (cons done-bb unk-err-bb) :has-dst nil))
                                (let ((err-sym-v (emit-const-literal inner-fn unk-err-bb 'cl-user::%key-unknown-error))
                                      (fn-name-v (emit-const-literal inner-fn unk-err-bb name)))
                                  (ir-emit inner-fn unk-err-bb :call-sym :args (list err-sym-v fn-name-v bad-v)
                                           :aux 'cl-user::%key-unknown-error :rep :tagged :type :top)
                                  (ir-emit inner-fn unk-err-bb :ret :args (list (emit-const-literal inner-fn unk-err-bb nil)) :has-dst nil)))
                              (ir-emit inner-fn post-bb :br :aux done-bb :has-dst nil))
                          ;; done-bb: evaluate defaults left-to-right and bind variables
                          (setf cur-bb done-bb)
                          (loop for k in keys for sv in scan-vids do
                            (destructuring-bind (kw kvar kinit ksvar) k
                              (declare (ignore kw))
                              (let* ((ty (env-var-type cur-env kvar outer-env))
                                     (vid (new-local-var-id inner-fn))
                                     (svid (when ksvar (new-local-var-id inner-fn)))
                                     (found-v (ir-emit inner-fn cur-bb :var-get :aux sv :rep :tagged :type :top))
                                     (is-unb (ir-emit inner-fn cur-bb :eq-imm :args (list found-v)
                                                      :aux +unbound+ :rep :tagged :type :symbol))
                                     (def-bb (ir-new-block inner-fn :key-default))
                                     (sup-bb (ir-new-block inner-fn :key-supplied))
                                     (join-bb (ir-new-block inner-fn :key-join)))
                                (ir-emit inner-fn cur-bb :cond-br :args (list is-unb)
                                         :aux (cons def-bb sup-bb) :has-dst nil)
                                (ir-emit inner-fn sup-bb :var-set :args (list found-v) :aux vid :has-dst nil)
                                (when svid
                                  (ir-emit inner-fn sup-bb :var-set
                                           :args (list (emit-const-literal inner-fn sup-bb t))
                                           :aux svid :has-dst nil))
                                (ir-emit inner-fn sup-bb :br :aux join-bb :has-dst nil)
                                (multiple-value-bind (dv d-bb)
                                    (compile-form kinit (copy-env cur-env :cur-bb def-bb) nil)
                                  (ir-emit inner-fn d-bb :var-set :args (list dv) :aux vid :has-dst nil)
                                  (when svid
                                    (ir-emit inner-fn d-bb :var-set
                                             :args (list (emit-const-literal inner-fn d-bb nil))
                                             :aux svid :has-dst nil))
                                  (ir-emit inner-fn d-bb :br :aux join-bb :has-dst nil))
                                (setf cur-bb join-bb)
                                (let ((fv (ir-emit inner-fn cur-bb :var-get :aux vid :rep :tagged :type ty)))
                                  (multiple-value-bind (ne sb)
                                      (bind-new-var (env-with-bb cur-env cur-bb) kvar fv :decl-type ty)
                                    (setf cur-env ne)
                                    (when sb (incf n-special-binds))))
                                (when ksvar
                                  (let ((fsv (ir-emit inner-fn cur-bb :var-get :aux svid :rep :tagged :type :symbol)))
                                    (multiple-value-bind (ne sb)
                                        (bind-new-var (env-with-bb cur-env cur-bb) ksvar fsv :decl-type :symbol)
                                      (setf cur-env ne)
                                      (when sb (incf n-special-binds)))))))))
                        ;; Single &key parameter (safety 0): compact :key-lookup
                        (dolist (k keys)
                          (destructuring-bind (kw kvar kinit ksvar) k
                            (let* ((ty (env-var-type cur-env kvar outer-env))
                                   (vid (new-local-var-id inner-fn))
                                   (svid (when ksvar (new-local-var-id inner-fn)))
                                   (kw-v (emit-const-literal inner-fn cur-bb kw))
                                   (found-v (ir-emit inner-fn cur-bb :key-lookup
                                                     :args (list kw-v) :aux key-start
                                                     :rep :tagged :type :top))
                                   (is-unb (ir-emit inner-fn cur-bb :eq-imm
                                                    :args (list found-v) :aux +unbound+
                                                    :rep :tagged :type :symbol))
                                   (def-bb (ir-new-block inner-fn :key-default))
                                   (sup-bb (ir-new-block inner-fn :key-supplied))
                                   (join-bb (ir-new-block inner-fn :key-join)))
                              (ir-emit inner-fn cur-bb :cond-br :args (list is-unb)
                                       :aux (cons def-bb sup-bb) :has-dst nil)
                              (ir-emit inner-fn sup-bb :var-set :args (list found-v) :aux vid :has-dst nil)
                              (when svid
                                (ir-emit inner-fn sup-bb :var-set
                                         :args (list (emit-const-literal inner-fn sup-bb t))
                                         :aux svid :has-dst nil))
                              (ir-emit inner-fn sup-bb :br :aux join-bb :has-dst nil)
                              (multiple-value-bind (dv d-bb)
                                  (compile-form kinit (copy-env cur-env :cur-bb def-bb) nil)
                                (ir-emit inner-fn d-bb :var-set :args (list dv) :aux vid :has-dst nil)
                                (when svid
                                  (ir-emit inner-fn d-bb :var-set
                                           :args (list (emit-const-literal inner-fn d-bb nil))
                                           :aux svid :has-dst nil))
                                (ir-emit inner-fn d-bb :br :aux join-bb :has-dst nil))
                              (setf cur-bb join-bb)
                              (let ((fv (ir-emit inner-fn cur-bb :var-get :aux vid :rep :tagged :type ty)))
                                (multiple-value-bind (ne sb)
                                    (bind-new-var (env-with-bb cur-env cur-bb) kvar fv :decl-type ty)
                                  (setf cur-env ne)
                                  (when sb (incf n-special-binds))))
                              (when ksvar
                                (let ((fsv (ir-emit inner-fn cur-bb :var-get :aux svid :rep :tagged :type :symbol)))
                                  (multiple-value-bind (ne sb)
                                      (bind-new-var (env-with-bb cur-env cur-bb) ksvar fsv :decl-type :symbol)
                                    (setf cur-env ne)
                                    (when sb (incf n-special-binds)))))))))))

                ;; Bind &aux parameters
                (dolist (a aux)
                  (destructuring-bind (avar ainit) a
                    (multiple-value-bind (av next-bb)
                        (compile-form ainit (env-with-bb cur-env cur-bb) nil)
                      (setf cur-bb next-bb)
                      (multiple-value-bind (ne sb)
                          (bind-new-var (env-with-bb cur-env cur-bb) avar av
                                        :decl-type (env-var-type cur-env avar outer-env))
                        (setf cur-env ne)
                        (when sb (incf n-special-binds))))))

                ;; Compile body in tail position (unless we have special bindings to unbind)
                (let ((body-tail-p (= n-special-binds 0)))
                  (multiple-value-bind (res-val end-bb)
                      (compile-progn body-forms (env-with-bb (hide-special-lexicals cur-env) cur-bb) body-tail-p)
                    (unless (ir-block-terminated-p end-bb)
                      (when (> n-special-binds 0)
                        (ir-emit inner-fn end-bb :unbind-special :aux n-special-binds :has-dst nil))
                      (ir-emit inner-fn end-bb :ret :args (list res-val) :has-dst nil))))))

            ;; Return compiled ir-func + list of outer var-bindings to capture!
            (values inner-fn (compact-closure-captures inner-fn capture-src-bindings))))))))

(defun emit-closure-allocation (outer-env inner-fn capture-src-bindings)
  "Emit :make-closure in OUTER-ENV capturing CAPTURE-SRC-BINDINGS."
  (let* ((outer-fn (comp-env-cur-fn outer-env))
         (bb (comp-env-cur-bb outer-env))
         (cap-vals
           (mapcar (lambda (vb)
                     (ecase (var-binding-kind vb)
                       (:local
                        (ir-emit outer-fn bb :var-get :aux (var-binding-var-id vb)
                                 :rep :tagged :type (var-binding-type vb)))
                       (:cell (var-binding-val vb))
                       ((:env :env-cell)
                        (ir-emit outer-fn bb :env-ref :aux (var-binding-var-id vb)
                                 :rep :tagged :type :top))))
                   capture-src-bindings)))
    (push inner-fn (ir-func-sub-funcs outer-fn))
    (ir-emit outer-fn bb :make-closure :args cap-vals :aux inner-fn
             :rep :tagged :type :function)))

(defun try-inline-struct-constructor (ctor-info args env)
  "Inline a recognized defstruct :boa or :key constructor directly into :struct-layout + :alloc-instance + :inst-set."
  (let* ((fn (comp-env-cur-fn env))
         (kind (first ctor-info))
         (sname (second ctor-info))
         (nslots (third ctor-info)))
    (ecase kind
      (:boa-lambda
       (let* ((ll (fourth ctor-info)) (rest args) (bindings nil) (params nil))
         (flet ((bind (param form)
                  (let ((var (gensym)))
                    (push (list var form) bindings)
                    (unless (assoc param params) (push (cons param var) params)))))
           (dolist (p (parsed-ll-req ll))
             (unless rest (return-from try-inline-struct-constructor nil))
             (bind p (pop rest)))
           (dolist (p (parsed-ll-opt ll))
             (bind (first p) (if rest (pop rest) (second p))))
           (when (oddp (length rest)) (return-from try-inline-struct-constructor nil))
           (loop for (kw value) on rest by #'cddr for p = (assoc kw (parsed-ll-key ll))
                 do (unless (and (keywordp kw) p) (return-from try-inline-struct-constructor nil))
                    (bind (second p) value))
           (dolist (p (parsed-ll-key ll))
             (unless (assoc (second p) params) (bind (second p) (third p))))
           (let ((obj (gensym)))
             (multiple-value-bind (v bb)
                 (compile-form
                  `(let* (,@(nreverse bindings)
                          (,obj (cl-user::%alloc-instance (cl-user::%get-struct-layout ',sname) ,nslots)))
                     ,@(loop for ex in (fifth ctor-info) for i from 0
                             collect `(cl-user::%inst-set ,obj ,i ,(or (cdr (assoc ex params)) ex)))
                     ,obj)
                  env nil)
               (values t v bb))))))
      (:boa
       (let ((arity (fourth ctor-info))
             (specs (fifth ctor-info)))
         (when (= (length args) arity)
           (multiple-value-bind (arg-vals cur-bb) (compile-args-list args env)
             (if (ir-block-terminated-p cur-bb)
                 (values t (emit-const-literal fn cur-bb nil) cur-bb)
                 (let* ((lay-v (ir-emit fn cur-bb :struct-layout :aux sname :rep :tagged :type :top))
                        (n-v (emit-const-literal fn cur-bb nslots))
                        (st-v (ir-emit fn cur-bb :alloc-instance :args (list lay-v n-v)
                                       :rep :tagged :type :instance))
                        (idx 0))
                   (dolist (spec specs)
                     (if (eq (car spec) :param)
                         (let ((v (nth (cdr spec) arg-vals)))
                           (unless (and (ir-val-const-p v) (null (ir-val-const-val v)))
                             (let ((iv (emit-const-literal fn cur-bb idx)))
                               (ir-emit fn cur-bb :inst-set :args (list st-v iv v) :has-dst nil))))
                         (let ((cv (cdr spec)))
                           (unless (null cv)
                             (let ((iv (emit-const-literal fn cur-bb idx))
                                   (vv (emit-const-literal fn cur-bb cv)))
                               (ir-emit fn cur-bb :inst-set :args (list st-v iv vv) :has-dst nil)))))
                     (incf idx))
                   (values t st-v cur-bb)))))))
      (:key
       (let ((entries (fourth ctor-info)))
         (when (evenp (length args))
           ;; Validate all keyword literals and verify every omitted slot has a constant default!
           (let ((ok t))
             (loop for p on args by #'cddr do
               (let ((k (car p)))
                 (unless (and (keywordp k)
                              (dolist (e entries)
                                (when (eq (second e) k) (return t))))
                   (setf ok nil)
                   (return))))
             (when ok
               (dolist (ent entries)
                 (unless (third ent)
                   (let ((kw (second ent))
                         (found nil))
                     (loop for p on args by #'cddr do
                       (when (eq (car p) kw)
                         (setf found t)
                         (return)))
                     (unless found
                       (setf ok nil)
                       (return))))))
             (when ok
               (let ((cur-bb (comp-env-cur-bb env))
                     (slot-vals (make-array nslots :initial-element '%kf-unset)))
                 ;; Evaluate all value forms strictly left-to-right; leftmost keyword wins!
                 (loop for p on args by #'cddr do
                   (let* ((k (car p))
                          (ent (dolist (e entries)
                                 (when (eq (second e) k) (return e))))
                          (si (the fixnum (first ent))))
                     (multiple-value-bind (v next-bb)
                         (compile-form (cadr p) (env-with-bb env cur-bb) nil)
                       (setf cur-bb next-bb)
                       (when (eq (svref slot-vals si) '%kf-unset)
                         (setf (svref slot-vals si) v)))))
                 (if (ir-block-terminated-p cur-bb)
                     (values t (emit-const-literal fn cur-bb nil) cur-bb)
                     (let* ((lay-v (ir-emit fn cur-bb :struct-layout :aux sname :rep :tagged :type :top))
                            (n-v (emit-const-literal fn cur-bb nslots))
                            (st-v (ir-emit fn cur-bb :alloc-instance :args (list lay-v n-v)
                                           :rep :tagged :type :instance)))
                       (dolist (ent entries)
                         (let* ((si (the fixnum (first ent)))
                                (sv (svref slot-vals si)))
                           (if (not (eq sv '%kf-unset))
                               (unless (and (ir-val-const-p sv) (null (ir-val-const-val sv)))
                                 (let ((iv (emit-const-literal fn cur-bb si)))
                                   (ir-emit fn cur-bb :inst-set :args (list st-v iv sv) :has-dst nil)))
                               (let ((cv (fourth ent)))
                                 (unless (null cv)
                                   (let ((iv (emit-const-literal fn cur-bb si))
                                         (vv (emit-const-literal fn cur-bb cv)))
                                     (ir-emit fn cur-bb :inst-set :args (list st-v iv vv) :has-dst nil)))))))
                       (values t st-v cur-bb))))))))))))

(defun key-fast-worker-sym (fname)
  (let* ((pkg (symbol-package fname))
         (pname (if pkg (package-name pkg) "UNINTERNED")))
    (intern (concatenate 'string "%KF-" pname "::" (symbol-name fname))
            (find-package "CL-USER"))))

(defun analyze-key-fast-defun (fname ll)
  "If (defun FNAME LL ...) has only required + &key params (no &optional, &rest, &body,
   &aux, &allow-other-keys), return
   (values worker-sym worker-ll kf-info wrapper-args prelude-bindings); else NIL."
  (when (and (symbolp fname)
             (not (keywordp fname))
             (let ((sn (symbol-name fname)))
               (not (and (>= (length sn) 4)
                         (char= (char sn 0) #\%)
                         (char= (char sn 1) #\K)
                         (char= (char sn 2) #\F)
                         (char= (char sn 3) #\-)))))
    (let ((parsed (parse-ordinary-lambda-list ll)))
      (when (and (parsed-ll-key-p parsed)
                 (parsed-ll-key parsed)
                 (null (parsed-ll-opt parsed))
                 (null (parsed-ll-rest parsed))
                 (null (parsed-ll-aux parsed))
                 (not (parsed-ll-allow-other-keys-p parsed)))
        (let* ((req (parsed-ll-req parsed))
               (keys (parsed-ll-key parsed))
               (n-req (length req))
               (pos n-req)
               (worker-params (copy-list req))
               (wrapper-args (copy-list req))
               (key-entries nil)
               (prelude nil)
               (ok t))
          (dolist (k keys)
            (destructuring-bind (kw kvar kinit ksvar) k
              (multiple-value-bind (const-p cval) (const-initform-p kinit)
                (cond
                  ((and const-p (symbolp kvar) (or (null ksvar) (symbolp ksvar)))
                   (let ((val-pos pos)
                         (svar-pos nil))
                     (setf worker-params (nconc worker-params (list kvar))
                           wrapper-args (nconc wrapper-args (list kvar)))
                     (incf pos)
                     (when ksvar
                       (setf svar-pos pos)
                       (setf worker-params (nconc worker-params (list ksvar))
                             wrapper-args (nconc wrapper-args (list ksvar)))
                       (incf pos))
                     (push (list kw val-pos cval svar-pos) key-entries)))
                  ((and (symbolp kvar) (null ksvar))
                   (let ((val-pos pos)
                         (psym (make-symbol (concatenate 'string "KFP-" (symbol-name kvar)))))
                     (setf worker-params (nconc worker-params (list psym))
                           wrapper-args (nconc wrapper-args (list kvar)))
                     (incf pos)
                     (push (list kvar `(if (eq ,psym '%kf-default-sentinel%) ,kinit ,psym)) prelude)
                     (push (list kw val-pos '%kf-default-sentinel% nil) key-entries)))
                  (t (setf ok nil))))))
          (when (and ok (<= pos 16))
            (let* ((wsym (key-fast-worker-sym fname))
                   (kf-info (list wsym n-req pos (nreverse key-entries))))
              (values wsym worker-params kf-info wrapper-args (nreverse prelude)))))))))

(defun try-compile-key-fast-call (kf-info args env tail-p)
  "Compile a direct call to a known &key function directly to its positional worker."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((wsym (first kf-info))
         (n-req (the fixnum (second kf-info)))
         (n-total (the fixnum (third kf-info)))
         (entries (fourth kf-info))
         (n-args (length args)))
    (declare (type fixnum n-req n-total n-args))
    (when (and (>= n-args n-req) (evenp (- n-args n-req)))
      (let ((kw-tail (nthcdr n-req args))
            (ok t))
        (loop for p on kw-tail by #'cddr do
          (let ((k (car p))
                (vf (cadr p)))
            (unless (and (keywordp k)
                         (not (and (consp vf) (eq (car vf) 'quote)
                                   (eq (cadr vf) '%kf-default-sentinel%)))
                         (dolist (ent entries)
                           (when (eq (car ent) k)
                             (return t))))
              (setf ok nil)
              (return))))
        (when ok
          (let ((fn (comp-env-cur-fn env))
                (cur-bb (comp-env-cur-bb env))
                (pos-vals (make-array n-total :initial-element '%kf-unset)))
            ;; 1. Evaluate required args strictly left-to-right
            (let ((cur args))
              (dotimes (i n-req)
                (multiple-value-bind (v nbb)
                    (compile-form (car cur) (env-with-bb env cur-bb) nil)
                  (setf (svref pos-vals i) v
                        cur-bb nbb
                        cur (cdr cur))
                  (when (ir-block-terminated-p cur-bb)
                    (return-from try-compile-key-fast-call
                      (values t (emit-const-literal fn cur-bb nil) cur-bb))))))
            ;; 2. Evaluate keyword value forms strictly left-to-right; leftmost keyword wins
            (loop for p on kw-tail by #'cddr do
              (let* ((k (car p))
                     (vform (cadr p))
                     (ent (dolist (e entries)
                            (when (eq (car e) k) (return e)))))
                (multiple-value-bind (v nbb)
                    (compile-form vform (env-with-bb env cur-bb) nil)
                  (setf cur-bb nbb)
                  (when (ir-block-terminated-p cur-bb)
                    (return-from try-compile-key-fast-call
                      (values t (emit-const-literal fn cur-bb nil) cur-bb)))
                  (let ((vpos (the fixnum (second ent))))
                    (when (eq (svref pos-vals vpos) '%kf-unset)
                      (setf (svref pos-vals vpos) v))))))
            ;; 3. Fill default values and supplied-p flags
            (dolist (ent entries)
              (let ((vpos (the fixnum (second ent)))
                    (cval (third ent))
                    (spos (fourth ent)))
                (if (not (eq (svref pos-vals vpos) '%kf-unset))
                    (when spos
                      (setf (svref pos-vals spos) (emit-const-literal fn cur-bb t)))
                    (progn
                      (setf (svref pos-vals vpos) (emit-const-literal fn cur-bb cval))
                      (when spos
                        (setf (svref pos-vals spos) (emit-const-literal fn cur-bb nil)))))))
            ;; 4. Emit direct positional call (or direct self-call if inside worker)
            (let ((arg-list nil))
              (loop for i from (1- n-total) downto 0 do
                (push (svref pos-vals i) arg-list))
              (if (eq (ir-func-name fn) wsym)
                  (let ((call-op (if tail-p :tail-call-self :call-self)))
                    (values t (ir-emit fn cur-bb call-op :args arg-list :aux fn
                                       :rep :tagged :type :top)
                            cur-bb))
                  (let* ((sym-v (emit-const-literal fn cur-bb wsym))
                         (call-op (if tail-p :tail-call-sym :call-sym)))
                    (values t (ir-emit fn cur-bb call-op :args (cons sym-v arg-list)
                                       :aux wsym :rep :tagged :type :top)
                            cur-bb))))))))))

(defun ll-bound-var-names (ll)
  "Extract all variable symbols bound by a CL lambda-list LL (for shadowing tracking)."
  (let ((res nil) (state :req))
    (dolist (item ll res)
      (cond
        ((member item '(&optional &rest &body &key &aux &allow-other-keys &whole &environment))
         (setf state item))
        ((eq state :req)
         (when (symbolp item) (push item res)))
        ((member state '(&rest &body &whole &environment))
         (when (symbolp item) (push item res)))
        ((eq state '&optional)
         (cond
           ((symbolp item) (push item res))
           ((consp item)
            (when (symbolp (first item)) (push (first item) res))
            (when (and (cddr item) (symbolp (third item))) (push (third item) res)))))
        ((eq state '&key)
         (cond
           ((symbolp item) (push item res))
           ((consp item)
            (let ((v (first item)))
              (cond
                ((symbolp v) (push v res))
                ((and (consp v) (symbolp (second v))) (push (second v) res))))
            (when (and (cddr item) (symbolp (third item))) (push (third item) res)))))
        ((eq state '&aux)
         (cond
           ((symbolp item) (push item res))
           ((and (consp item) (symbolp (first item))) (push (first item) res))))))))

(defun spread-local-name (op args)
  (and (eq op 'cl:apply) (consp (cdr args))
       (consp (first args)) (eq (caar args) 'function)
       (null (cddar args)) (symbolp (second (first args)))
       (second (first args))))

(defun analyze-local-fdefs (fdefs is-labels body env)
  "Conservatively check if FDEFS in FLET/LABELS are non-escaping local functions
   that can be lambda-lifted to direct :call-local/:tail-call-local targets.
   Returns alist ((fname . cap-names) ...) if liftable, or NIL."
  (when (null fdefs) (return-from analyze-local-fdefs nil))
  ;; Skip if any symbol-macro is active in env
  (dolist (vb (comp-env-vars env))
    (when (eq (var-binding-kind vb) :symbol-macro)
      (return-from analyze-local-fdefs nil)))
  (let ((arity-map nil)
        (fnames nil)
        (outer-var-order nil)
        (outer-var-set (make-hash-table :test 'eq))
        (direct-caps (make-hash-table :test 'eq))
        (direct-calls (make-hash-table :test 'eq))
        (inner-bound-all (make-hash-table :test 'eq)))
    ;; A lifted function receives its trailing &REST list as one positional argument.
    (dolist (fd fdefs)
      (unless (and (consp fd) (>= (length fd) 2) (symbolp (first fd)) (listp (second fd)))
        (return-from analyze-local-fdefs nil))
      (let ((fname (first fd))
            (ll (second fd)))
        (when (find-if (lambda (d) (and (consp d) (eq (car d) 'special)))
                       (split-declarations-and-body (cddr fd) t))
          (return-from analyze-local-fdefs nil))
        (when (member fname fnames :test #'eq)
          (return-from analyze-local-fdefs nil))
        (let ((rest (member '&rest ll)))
          (when (and rest (or (/= (length rest) 2) (eq (second rest) '&rest)))
            (return-from analyze-local-fdefs nil))
          (push (list fname (if rest (position '&rest ll) (length ll)) rest) arity-map))
        (dolist (p (remove '&rest ll))
          (when (or (not (symbolp p)) (null p) (eq p t)
                    (keywordp p)
                    (member (sym-kw p) '(:&optional :&rest :&body :&key :&aux :&allow-other-keys :&whole :&environment))
                    (env-special-p env p))
            (return-from analyze-local-fdefs nil)))
        (push fname fnames)
        (setf (gethash fname inner-bound-all) (copy-list ll))))
    ;; Collect outer lexical variables in deterministic order
    (dolist (vb (comp-env-vars env))
      (let ((nm (var-binding-name vb)))
        (unless (gethash nm outer-var-set)
          (setf (gethash nm outer-var-set) t)
          (push nm outer-var-order))))
    (setf outer-var-order (nreverse outer-var-order))
    ;; Recursive AST walker
    (labels ((nested-vars (ll)
               ;; Initializers can call a local function from a separate code object.
               (when (some #'consp ll) (return-from analyze-local-fdefs nil))
               (ll-bound-var-names ll))
             (record-cap (cur-fd sym)
               (when (and cur-fd (gethash sym outer-var-set))
                 (pushnew sym (gethash cur-fd direct-caps) :test #'eq)))
             (walk-forms (forms cur-fd bound shadowed-fns local-blocks local-tags in-closure)
               (dolist (f forms)
                 (walk f cur-fd bound shadowed-fns local-blocks local-tags in-closure)))
             (walk (form cur-fd bound shadowed-fns local-blocks local-tags in-closure)
               (let ((exp (if (and (consp form) (symbolp (car form))
                                   (eq (sym-kw (car form)) :multiple-value-bind))
                              form
                              (col-macroexpand form env))))
                 (cond
                   ((or (null exp) (eq exp t)) nil)
                   ((symbolp exp)
                    (when (and cur-fd (not (member exp bound :test #'eq)))
                      (record-cap cur-fd exp)))
                   ((not (consp exp)) nil)
                   ((consp (car exp))
                    (if (sym-named-p (caar exp) "LAMBDA")
                        (progn
                          (walk-forms (cdr exp) cur-fd bound shadowed-fns local-blocks local-tags in-closure)
                          (let* ((ll (second (car exp)))
                                 (lvars (nested-vars ll))
                                 (nb (append lvars bound)))
                            (multiple-value-bind (d doc lb) (split-declarations-and-body (cddr (car exp)) t)
                              (declare (ignore d doc))
                              (walk-forms lb cur-fd nb shadowed-fns local-blocks local-tags t))))
                        (return-from analyze-local-fdefs nil)))
                   (t
                    (let* ((op (car exp))
                           (args (cdr exp))
                           (kw (sym-kw op)))
                      (let* ((name (spread-local-name op args))
                             (entry (and name (or (null cur-fd) is-labels)
                                         (not (member op fnames)) (not (env-find-fn env op))
                                         (not (env-notinline-p env op))
                                         (not (member op shadowed-fns)) (not (member name shadowed-fns))
                                         (assoc name arity-map))))
                        (when (and (third entry) (not in-closure)
                                   (>= (- (length args) 2) (second entry)))
                          (when cur-fd (pushnew name (gethash cur-fd direct-calls)))
                          (return-from walk
                            (walk-forms (cdr args) cur-fd bound shadowed-fns local-blocks local-tags nil))))
                      (case kw
                        ((:quote :declare) nil)
                        (:the
                         (walk (second args) cur-fd bound shadowed-fns local-blocks local-tags in-closure))
                        ((:progn :if :catch :throw :multiple-value-prog1 :multiple-value-call :progv)
                         (walk-forms args cur-fd bound shadowed-fns local-blocks local-tags in-closure))
                        (:locally
                         (multiple-value-bind (d doc lb) (split-declarations-and-body args)
                           (declare (ignore d doc))
                           (walk-forms lb cur-fd bound shadowed-fns local-blocks local-tags in-closure)))
                        (:eval-when
                         (when (or (member :execute (first args)) (member 'eval (first args)))
                           (walk-forms (cdr args) cur-fd bound shadowed-fns local-blocks local-tags in-closure)))
                        ((:macrolet :symbol-macrolet :load-time-value)
                         (return-from analyze-local-fdefs nil))
                        (:setq
                         (loop for (var val-form) on args by #'cddr do
                           (when (and cur-fd (symbolp var) (not (member var bound :test #'eq)))
                             (record-cap cur-fd var))
                           (walk val-form cur-fd bound shadowed-fns local-blocks local-tags in-closure)))
                        (:let
                         (let ((bindings (first args))
                               (nb bound))
                           (dolist (b bindings)
                             (when (consp b)
                               (walk (second b) cur-fd bound shadowed-fns local-blocks local-tags in-closure))
                             (let ((v (if (consp b) (car b) b)))
                               (push v nb)
                               (when cur-fd (pushnew v (gethash cur-fd inner-bound-all) :test #'eq))))
                           (multiple-value-bind (d doc lb) (split-declarations-and-body (cdr args))
                             (declare (ignore d doc))
                             (walk-forms lb cur-fd nb shadowed-fns local-blocks local-tags in-closure))))
                        (:let*
                         (let ((bindings (first args))
                               (nb bound))
                           (dolist (b bindings)
                             (when (consp b)
                               (walk (second b) cur-fd nb shadowed-fns local-blocks local-tags in-closure))
                             (let ((v (if (consp b) (car b) b)))
                               (push v nb)
                               (when cur-fd (pushnew v (gethash cur-fd inner-bound-all) :test #'eq))))
                           (multiple-value-bind (d doc lb) (split-declarations-and-body (cdr args))
                             (declare (ignore d doc))
                             (walk-forms lb cur-fd nb shadowed-fns local-blocks local-tags in-closure))))
                        (:multiple-value-bind
                         (walk (second args) cur-fd bound shadowed-fns local-blocks local-tags in-closure)
                         (let ((nb bound))
                           (dolist (v (first args))
                             (push v nb)
                             (when cur-fd (pushnew v (gethash cur-fd inner-bound-all) :test #'eq)))
                           (multiple-value-bind (d doc lb) (split-declarations-and-body (cddr args))
                             (declare (ignore d doc))
                             (walk-forms lb cur-fd nb shadowed-fns local-blocks local-tags in-closure))))
                        (:block
                         (walk-forms (cdr args) cur-fd bound shadowed-fns
                                     (cons (first args) local-blocks) local-tags in-closure))
                        (:return-from
                         (when (and cur-fd (not (member (first args) local-blocks :test #'eq)))
                           (return-from analyze-local-fdefs nil))
                         (when (cdr args)
                           (walk (second args) cur-fd bound shadowed-fns local-blocks local-tags in-closure)))
                        (:tagbody
                         (let ((nt local-tags))
                           (dolist (it args)
                             (when (or (symbolp it) (integerp it)) (push it nt)))
                           (dolist (it args)
                             (unless (or (symbolp it) (integerp it))
                               (walk it cur-fd bound shadowed-fns local-blocks nt in-closure)))))
                        (:go
                         (when (and cur-fd (not (member (first args) local-tags :test #'eql)))
                           (return-from analyze-local-fdefs nil)))
                        (:function
                         (let ((fspec (first args)))
                           (cond
                             ((symbolp fspec)
                              (when (and (or (null cur-fd) is-labels)
                                         (not (member fspec shadowed-fns :test #'eq))
                                         (assoc fspec arity-map :test #'eq))
                                (return-from analyze-local-fdefs nil))
                              (when (and cur-fd (not (member fspec shadowed-fns :test #'eq)))
                                (let ((ofb (env-find-fn env fspec)))
                                  (when (and ofb (eq (fn-binding-kind ofb) :closure))
                                    (record-cap cur-fd (var-binding-name (fn-binding-var-binding ofb)))))))
                             ((and (consp fspec) (sym-named-p (car fspec) "SETF"))
                              (when (and (or (null cur-fd) is-labels)
                                         (not (member fspec shadowed-fns :test #'equal))
                                         (assoc fspec arity-map :test #'equal))
                                (return-from analyze-local-fdefs nil))
                              (when (and cur-fd (not (member fspec shadowed-fns :test #'equal)))
                                (let ((ofb (env-find-fn env fspec)))
                                  (when (and ofb (eq (fn-binding-kind ofb) :closure))
                                    (record-cap cur-fd (var-binding-name (fn-binding-var-binding ofb)))))))
                             ((and (consp fspec) (sym-named-p (car fspec) "LAMBDA"))
                              (let* ((lvars (nested-vars (second fspec)))
                                     (nb (append lvars bound)))
                                (multiple-value-bind (d doc lb) (split-declarations-and-body (cddr fspec) t)
                                  (declare (ignore d doc))
                                  (walk-forms lb cur-fd nb shadowed-fns local-blocks local-tags t)))))))
                        (:lambda
                         (let* ((lvars (nested-vars (first args)))
                                (nb (append lvars bound)))
                           (multiple-value-bind (d doc lb) (split-declarations-and-body (cdr args) t)
                             (declare (ignore d doc))
                             (walk-forms lb cur-fd nb shadowed-fns local-blocks local-tags t))))
                        (:unwind-protect
                         (walk (first args) cur-fd bound shadowed-fns local-blocks local-tags in-closure)
                         (walk-forms (cdr args) cur-fd bound shadowed-fns local-blocks local-tags t))
                        ((:flet :labels)
                         (let* ((nfdefs (first args))
                                (nis-lab (eq kw :labels))
                                (nshadow shadowed-fns))
                           (dolist (nfd nfdefs)
                             (when (and (consp nfd) (symbolp (first nfd)))
                               (push (first nfd) nshadow)))
                           (dolist (nfd nfdefs)
                             (when (and (consp nfd) (>= (length nfd) 2))
                               (let* ((lvars (nested-vars (second nfd)))
                                      (nb (append lvars bound)))
                                 (multiple-value-bind (d doc lb) (split-declarations-and-body (cddr nfd) t)
                                   (declare (ignore d doc))
                                   (walk-forms lb cur-fd nb (if nis-lab nshadow shadowed-fns)
                                               (cons (first nfd) local-blocks) local-tags t)))))
                           (multiple-value-bind (d doc lb) (split-declarations-and-body (cdr args))
                             (declare (ignore d doc))
                             (walk-forms lb cur-fd bound nshadow local-blocks local-tags in-closure))))
                        (otherwise
                         (walk-forms args cur-fd bound shadowed-fns local-blocks local-tags in-closure)
                         (when (and (symbolp op) (not (member op shadowed-fns :test #'eq)))
                           (let ((ae (and (or (null cur-fd) is-labels)
                                          (assoc op arity-map :test #'eq))))
                             (cond
                               (ae
                                (when (or in-closure
                                          (if (third ae) (< (length args) (second ae))
                                              (/= (length args) (second ae))))
                                  (return-from analyze-local-fdefs nil))
                                (when (and cur-fd is-labels)
                                  (pushnew op (gethash cur-fd direct-calls) :test #'eq)))
                               (t
                                (let ((ofb (env-find-fn env op)))
                                  (when (and ofb cur-fd)
                                    (cond
                                      ((eq (fn-binding-kind ofb) :local)
                                       (when in-closure
                                         (return-from analyze-local-fdefs nil))
                                       (dolist (cn (fn-binding-cap-names ofb))
                                         (when (member cn bound :test #'eq)
                                           (return-from analyze-local-fdefs nil))
                                         (record-cap cur-fd cn)))
                                      ((eq (fn-binding-kind ofb) :closure)
                                       (record-cap cur-fd (var-binding-name (fn-binding-var-binding ofb)))))))))))))))))))
      ;; Walk each fdef body
      (dolist (fd fdefs)
        (let ((fname (first fd))
              (ll (second fd)))
          (multiple-value-bind (d doc lb) (split-declarations-and-body (cddr fd) t)
            (declare (ignore d doc))
            (walk-forms lb fname ll nil (list fname) nil nil))))
      ;; Walk outer body
      (walk-forms body nil nil nil nil nil nil)
      ;; Transitive closure of captures across mutually recursive labels calls
      (when is-labels
        (let ((changed t))
          (loop while changed do
            (setf changed nil)
            (dolist (f fnames)
              (let ((fcaps (gethash f direct-caps)))
                (dolist (g (gethash f direct-calls))
                  (dolist (c (gethash g direct-caps))
                    (unless (member c fcaps :test #'eq)
                      (push c fcaps)
                      (setf (gethash f direct-caps) fcaps
                            changed t)))))))))
      ;; Validate shadowing, order captures deterministically, and check total arity <= 12
      (let ((result nil))
        (dolist (fd fdefs (nreverse result))
          (let* ((fname (first fd))
                 (raw-caps (gethash fname direct-caps))
                 (ib (gethash fname inner-bound-all))
                 (ordered nil))
            (dolist (c raw-caps)
              (when (member c ib :test #'eq)
                (return-from analyze-local-fdefs nil)))
            (dolist (ov outer-var-order)
              (when (member ov raw-caps :test #'eq)
                (push ov ordered)))
            (setf ordered (nreverse ordered))
            (when (> (+ (length (second fd)) (length ordered)) 12)
              (return-from analyze-local-fdefs nil))
            (push (cons fname ordered) result)))))))

(defun compile-local-lambda (lf fname ll body outer-env cap-names)
  "Compile a lambda-lifted local function body into pre-created IR-FUNC LF."
  (multiple-value-bind (decls doc body-forms)
      (split-declarations-and-body body t)
    (declare (ignore doc))
    (let* ((entry-bb (ir-func-entry-block lf))
           (base-env (make-comp-env
                      :vars nil
                      :fns (comp-env-fns outer-env)
                      :macros (comp-env-macros outer-env)
                      :blocks (comp-env-blocks outer-env)
                      :tagbodies (comp-env-tagbodies outer-env)
                      :specials (comp-env-specials outer-env)
                      :types (comp-env-types outer-env)
                      :notinline (comp-env-notinline outer-env)
                      :speed (comp-env-speed outer-env)
                      :safety (comp-env-safety outer-env)
                      :debug (comp-env-debug outer-env)
                      :bind-depth 0
                      :unwind-depth 0
                      :uwp-depth 0
                      :cur-fn lf
                      :cur-bb entry-bb))
           (cur-env (apply-declarations base-env decls))
           (cur-bb entry-bb)
           (n-req (length ll))
           (param-vals nil)
           (cap-vals nil))
      (setf (ir-func-speed lf) (comp-env-speed cur-env)
            (ir-func-safety lf) (comp-env-safety cur-env)
            (ir-func-debug lf) (comp-env-debug cur-env))
      ;; Emit incoming :arg instructions for req params [0..n-req-1] and lifted caps [n-req..total-1]
      (loop for r in ll for idx from 0 do
        (let* ((ty (env-var-type cur-env r outer-env))
               (pv (ir-emit lf cur-bb :arg :aux idx :rep :tagged :type ty)))
          (push pv param-vals)))
      (setf param-vals (nreverse param-vals))
      (loop for cn in cap-names for idx from n-req do
        (let* ((ovb (env-find-var outer-env cn))
               (ty (if (and ovb (member (var-binding-kind ovb) '(:local :env)))
                       (var-binding-type ovb)
                       :top))
               (pv (ir-emit lf cur-bb :arg :aux idx :rep :tagged :type ty)))
          (push (cons cn (cons ovb pv)) cap-vals)))
      (setf cap-vals (nreverse cap-vals))
      (setf (ir-func-params lf) (append param-vals (mapcar #'cddr cap-vals)))
      ;; Bind lifted capture variables first
      (dolist (ce cap-vals)
        (let* ((cn (car ce))
               (ovb (cadr ce))
               (pv (cddr ce)))
          (if (and ovb (member (var-binding-kind ovb) '(:cell :env-cell)))
              (let ((vb (make-var-binding :name cn :kind :cell :val pv
                                          :type (var-binding-type ovb) :owner-fn lf)))
                (setf cur-env (env-with-var cur-env vb)))
              (let* ((vid (new-local-var-id lf))
                     (ty (if ovb (var-binding-type ovb) :top))
                     (vb (make-var-binding :name cn :kind :local :var-id vid
                                           :type ty :owner-fn lf)))
                (ir-emit lf cur-bb :var-set :args (list pv) :aux vid :has-dst nil)
                (setf cur-env (env-with-var cur-env vb))))))
      ;; Bind required parameters
      (loop for r in ll for pv in param-vals do
        (let ((ty (env-var-type cur-env r outer-env)))
          (multiple-value-bind (ne sb)
              (bind-new-var (env-with-bb cur-env cur-bb) r pv :decl-type ty)
            (declare (ignore sb))
            (setf cur-env ne))))
      ;; Compile body in tail position (wrapped in implicit (block fname ...))
      (let ((wbody `((block ,fname ,@body-forms))))
        (multiple-value-bind (res-val end-bb)
            (compile-progn wbody (env-with-bb cur-env cur-bb) t)
          (unless (ir-block-terminated-p end-bb)
            (ir-emit lf end-bb :ret :args (list res-val) :has-dst nil))))
      lf)))

(defun check-direct-lambda-call-args (lam ll call-args)
  "Emit a compile-time warning when a direct ((lambda ...) args...) call has invalid arity or unknown keyword arguments."
  (when *jit-runtime-mode*
    (let* ((pll (parse-ordinary-lambda-list ll))
           (nargs (length call-args))
           (nreq (length (parsed-ll-req pll)))
           (nopt (length (parsed-ll-opt pll)))
           (nfix (+ nreq nopt)))
      (cond
        ((< nargs nreq)
         (cl:warn "Too few arguments (~D, expected at least ~D) in call to ~S" nargs nreq lam))
        ((and (null (parsed-ll-rest pll)) (not (parsed-ll-key-p pll)) (> nargs nfix))
         (cl:warn "Too many arguments (~D, expected at most ~D) in call to ~S" nargs nfix lam))
        ((and (parsed-ll-key-p pll) (not (parsed-ll-allow-other-keys-p pll)) (> nargs nfix))
         (let ((kargs (nthcdr nfix call-args)))
           (if (oddp (length kargs))
               (cl:warn "Odd number of keyword arguments in call to ~S" lam)
               (let ((allow-other nil)
                     (allowed-keys (mapcar #'first (parsed-ll-key pll))))
                 (loop for (kf vf) on kargs by #'cddr do
                   (let ((kw (cond ((keywordp kf) kf)
                                   ((and (consp kf) (eq (car kf) 'quote) (consp (cdr kf))
                                         (null (cddr kf)) (symbolp (second kf)))
                                    (second kf)))))
                     (when (eq kw :allow-other-keys)
                       (unless (or (null vf)
                                   (and (consp vf) (eq (car vf) 'quote) (null (second vf))))
                         (setf allow-other t)))))
                 (unless allow-other
                   (loop for (kf) on kargs by #'cddr do
                     (let ((kw (cond ((keywordp kf) kf)
                                     ((and (consp kf) (eq (car kf) 'quote) (consp (cdr kf))
                                           (null (cddr kf)) (symbolp (second kf)))
                                      (second kf)))))
                       (when (and kw
                                  (not (eq kw :allow-other-keys))
                                  (not (member kw allowed-keys :test #'eq)))
                         (cl:warn "Unknown keyword argument ~S in call to ~S" kw lam)))))))))))))

(defun compile-form (form env tail-p)
  "Compile FORM in ENV; returns (values result-ir-val next-bb)."
  (declare (optimize (speed 3) (safety 0)))
  (let ((fn (comp-env-cur-fn env))
        (bb (comp-env-cur-bb env)))
    ;; Fast path for self-evaluating literals (skip macroexpand!)
    (when (or (null form) (eq form t) (numberp form) (characterp form)
              (stringp form) (keywordp form) (vectorp form))
      (return-from compile-form (values (emit-const-literal fn bb form) bb)))
    (let* ((orig-op-kw (when (and (consp form) (symbolp (car form)))
                         (sym-kw (car form))))
           (exp (if (eq orig-op-kw :multiple-value-bind)
                    form
                    (col-macroexpand form env))))
      (cond
        ;; Self-evaluating literals (after macroexpansion)
        ((or (null exp) (eq exp t) (numberp exp) (characterp exp)
             (stringp exp) (keywordp exp) (vectorp exp))
         (values (emit-const-literal fn bb exp) bb))
        ;; Variable reference
        ((symbolp exp)
         (values (emit-var-read env exp) bb))
        ;; ((lambda ...) args...)
        ((and (consp exp) (consp (car exp)) (sym-named-p (caar exp) "LAMBDA"))
         (let* ((lam (car exp))
                (ll (second lam))
                (body (cddr lam)))
           (check-direct-lambda-call-args lam ll (cdr exp))
           ;; Direct inline LET for simple fixed-arity ((lambda (x y) body) a b)
           (if (and (every #'symbolp ll)
                    (notany (lambda (s) (member (sym-kw s) '(:&optional :&rest :&body :&key :&aux))) ll)
                    (= (length ll) (length (cdr exp))))
               (multiple-value-bind (decls doc forms) (split-declarations-and-body body t)
                 (declare (ignore doc))
                 (compile-form `(let ,(mapcar #'list ll (cdr exp)) (declare ,@decls) ,@forms) env tail-p))
               (multiple-value-bind (cf caps) (compile-lambda nil ll body env)
                 (let ((clos (emit-closure-allocation env cf caps)))
                   (multiple-value-bind (arg-vals next-bb) (compile-args-list (cdr exp) env)
                     (let ((op (if tail-p :tail-call :call)))
                       (values (ir-emit fn next-bb op :args (cons clos arg-vals)
                                        :rep :tagged :type :top)
                               next-bb))))))))
        ((and (consp exp) (not (symbolp (car exp))))
         (let ((name (car exp)))
           (if (and (consp name) (eq (car name) 'setf) (consp (cdr name))
                    (symbolp (second name)) (null (cddr name)))
               (compile-form `(funcall (function ,name) ,@(cdr exp)) env tail-p)
               (error 'cl-user::simple-program-error :format-control "Invalid function name ~S"
                      :format-arguments (list name)))))
        ((not (consp exp))
         (values (emit-const-literal fn bb exp) bb))
        ;; Special forms & function calls
        (t
         (let* ((op (car exp))
                (args (cdr exp))
                (op-kw (if (eq exp form) orig-op-kw (sym-kw op))))
           (case op-kw
             (:quote
              (values (emit-const-literal fn bb (first args)) bb))

             (:progn
              (compile-progn args env tail-p))

             (:if
              (let* ((test-form (first args))
                     (then-form (second args))
                     (else-form (third args)))
                (when (or (eq test-form t) (null test-form))
                  (return-from compile-form (compile-form (if test-form then-form else-form) env tail-p)))
                (multiple-value-bind (mem-x mem-list) (match-eq-member-const-list test-form env)
                  (if mem-list
                      (multiple-value-bind (x-val cur-bb) (compile-form mem-x env nil)
                        (let ((then-bb (ir-new-block fn :if-then))
                              (else-bb (ir-new-block fn :if-else))
                              (join-bb (unless tail-p (ir-new-block fn :if-join)))
                              (res-vid (unless tail-p (new-local-var-id fn))))
                          (unless (ir-block-terminated-p cur-bb)
                            (if (and (> (length mem-list) 12) (all-non-empty-symbols-p mem-list))
                                (emit-symbol-set-dispatch fn cur-bb x-val mem-list
                                                          :hit-bb then-bb :miss-bb else-bb)
                                (let ((tail mem-list))
                                  (loop while tail do
                                    (let* ((k (car tail))
                                           (rest (cdr tail))
                                           (next-bb (if rest (ir-new-block fn :mem-next) else-bb))
                                           (kv (emit-const-literal fn cur-bb k))
                                           (eqv (ir-emit fn cur-bb :eq :args (list x-val kv)
                                                         :rep :tagged :type :symbol)))
                                      (ir-emit fn cur-bb :cond-br :args (list eqv)
                                               :aux (cons then-bb next-bb) :has-dst nil)
                                      (setf cur-bb next-bb
                                            tail rest))))))
                          (multiple-value-bind (tv t-end)
                              (compile-form then-form (env-with-bb env then-bb) tail-p)
                            (unless (ir-block-terminated-p t-end)
                              (if tail-p
                                  (ir-emit fn t-end :ret :args (list tv) :has-dst nil)
                                  (progn
                                    (ir-emit fn t-end :var-set :args (list tv) :aux res-vid :has-dst nil)
                                    (ir-emit fn t-end :br :aux join-bb :has-dst nil)))))
                          (multiple-value-bind (ev e-end)
                              (compile-form else-form (env-with-bb env else-bb) tail-p)
                            (unless (ir-block-terminated-p e-end)
                              (if tail-p
                                  (ir-emit fn e-end :ret :args (list ev) :has-dst nil)
                                  (progn
                                    (ir-emit fn e-end :var-set :args (list ev) :aux res-vid :has-dst nil)
                                    (ir-emit fn e-end :br :aux join-bb :has-dst nil)))))
                          (if tail-p
                              (values (emit-const-literal fn cur-bb nil) cur-bb)
                              (values (ir-emit fn join-bb :var-get :aux res-vid :rep :tagged :type :top)
                                      join-bb))))
                      (multiple-value-bind (test-val test-bb)
                          (compile-form test-form env nil)
                        (let ((then-bb (ir-new-block fn :if-then))
                              (else-bb (ir-new-block fn :if-else))
                              (join-bb (unless tail-p (ir-new-block fn :if-join)))
                              (res-vid (unless tail-p (new-local-var-id fn))))
                          (ir-emit fn test-bb :cond-br :args (list test-val)
                                   :aux (cons then-bb else-bb) :has-dst nil)
                          (multiple-value-bind (tv t-end)
                              (compile-form then-form (env-with-bb env then-bb) tail-p)
                            (unless (ir-block-terminated-p t-end)
                              (if tail-p
                                  (ir-emit fn t-end :ret :args (list tv) :has-dst nil)
                                  (progn
                                    (ir-emit fn t-end :var-set :args (list tv) :aux res-vid :has-dst nil)
                                    (ir-emit fn t-end :br :aux join-bb :has-dst nil)))))
                          (multiple-value-bind (ev e-end)
                              (compile-form else-form (env-with-bb env else-bb) tail-p)
                            (unless (ir-block-terminated-p e-end)
                              (if tail-p
                                  (ir-emit fn e-end :ret :args (list ev) :has-dst nil)
                                  (progn
                                    (ir-emit fn e-end :var-set :args (list ev) :aux res-vid :has-dst nil)
                                    (ir-emit fn e-end :br :aux join-bb :has-dst nil)))))
                          (if tail-p
                              (values (emit-const-literal fn test-bb nil) test-bb)
                              (values (ir-emit fn join-bb :var-get :aux res-vid :rep :tagged :type :top)
                                      join-bb))))))))

             (:let
              (let ((bindings (first args)))
                (multiple-value-bind (decls doc body)
                    (split-declarations-and-body (cdr args))
                  (declare (ignore doc))
                  ;; Evaluate all init forms in outer env
                  (let ((cur-bb bb)
                        (init-pairs nil))
                    (dolist (b bindings)
                      (let ((v (if (consp b) (car b) b))
                            (init (if (consp b) (second b) nil)))
                        (multiple-value-bind (iv next-bb)
                            (compile-form (primary-value-form init env) (env-with-bb env cur-bb) nil)
                          (push (cons v iv) init-pairs)
                          (setf cur-bb next-bb))))
                    (setf init-pairs (nreverse init-pairs))
                    (let ((body-env (apply-declarations (env-with-bb env cur-bb) decls))
                          (n-spec 0))
                      (dolist (p init-pairs)
                        (let ((sym (car p)) (iv (cdr p)))
                          (multiple-value-bind (ne sb)
                              (bind-new-var body-env sym iv :decl-type (env-var-type body-env sym env))
                            (setf body-env ne)
                            (when sb (incf n-spec)))))
                      (multiple-value-bind (res end-bb)
                          (compile-progn body body-env (and tail-p (= n-spec 0)))
                        (when (and (> n-spec 0) (not (ir-block-terminated-p end-bb)))
                          (ir-emit fn end-bb :unbind-special :aux n-spec :has-dst nil))
                        (values res end-bb)))))))

             (:let*
              (let ((bindings (first args)))
                (multiple-value-bind (decls doc body)
                    (split-declarations-and-body (cdr args))
                  (declare (ignore doc))
                  (let* ((decl-env (apply-declarations env decls t))
                         (cur-env (copy-env decl-env :types (comp-env-types env)))
                         (n-spec 0))
                    (dolist (b bindings)
                      (let ((v (if (consp b) (car b) b))
                            (init (if (consp b) (second b) nil)))
                        (multiple-value-bind (iv next-bb)
                            (compile-form (primary-value-form init cur-env) cur-env nil)
                          (multiple-value-bind (ne sb)
                              (bind-new-var (env-with-bb cur-env next-bb) v iv
                                            :decl-type (env-var-type decl-env v env))
                            (setf cur-env ne)
                            (when sb (incf n-spec))))))
                    (multiple-value-bind (res end-bb)
                        (compile-progn body (hide-special-lexicals cur-env) (and tail-p (= n-spec 0)))
                      (when (and (> n-spec 0) (not (ir-block-terminated-p end-bb)))
                        (ir-emit fn end-bb :unbind-special :aux n-spec :has-dst nil))
                      (values res end-bb))))))

             (:setq
              (if (null args)
                  (values (emit-const-literal fn bb nil) bb)
                  (let ((cur-bb bb)
                        (last-val nil))
                    (loop for (var val-form) on args by #'cddr do
                      ;; Check for symbol-macro!
                      (multiple-value-bind (exp-var is-sm) (col-macroexpand-1 var env)
                        (if is-sm
                            (multiple-value-setq (last-val cur-bb)
                              (compile-form `(setf ,exp-var ,val-form)
                                            (env-with-bb env cur-bb) nil))
                            (multiple-value-bind (v next-bb)
                                (compile-form val-form (env-with-bb env cur-bb) nil)
                              (setf last-val (emit-var-write (env-with-bb env next-bb) var v)
                                    cur-bb next-bb)))))
                    ;; SETQ returns only the primary value of its last assignment.
                    (values (if (ir-val-const-p last-val)
                                last-val
                                (ir-emit fn cur-bb :copy :args (list last-val)
                                         :type (ir-val-type last-val)))
                            cur-bb))))

             (:function
              (let ((fspec (first args)))
                (cond
                  ((and (consp fspec) (sym-named-p (car fspec) "LAMBDA"))
                   (multiple-value-bind (cf caps)
                       (compile-lambda nil (second fspec) (cddr fspec) env)
                     (values (emit-closure-allocation env cf caps) bb)))
                  ((symbolp fspec)
                   (let ((fb (env-find-fn env fspec)))
                     (cond
                       ((and fb (eq (fn-binding-kind fb) :closure))
                        (let ((vb (fn-binding-var-binding fb)))
                          (values (emit-var-read env (var-binding-name vb)) bb)))
                       (t
                        (let ((sv (emit-const-literal fn bb fspec)))
                          (values (ir-emit fn bb :sym-fn :args (list sv)
                                           :aux (when (> (comp-env-safety env) 0) fspec)
                                           :rep :tagged :type :function) bb))))))
                  ((and (consp fspec) (sym-named-p (car fspec) "SETF"))
                   (let ((fb (env-find-fn env fspec)))
                     (cond
                       ((and fb (eq (fn-binding-kind fb) :closure))
                        (let ((vb (fn-binding-var-binding fb)))
                          (values (emit-var-read env (var-binding-name vb)) bb)))
                       (t
                        (let ((sv (emit-const-literal fn bb (second fspec))))
                          (values (ir-emit fn bb :sym-setf-fn :args (list sv)
                                           :aux (when (> (comp-env-safety env) 0) fspec)
                                           :rep :tagged :type :function) bb))))))
                  (t (error "Unsupported FUNCTION designator: ~S" fspec)))))

             (:lambda
              (multiple-value-bind (cf caps)
                  (compile-lambda nil (first args) (cdr args) env)
                (values (emit-closure-allocation env cf caps) bb)))

             ((:flet :labels)
              (let ((fdefs (first args))
                    (is-labels (eq (sym-kw op) :labels)))
                (multiple-value-bind (decls doc body)
                    (split-declarations-and-body (cdr args))
                  (declare (ignore doc))
                  (let* ((inner-env (shadow-function-macros env fdefs))
                         (body-env (apply-declarations inner-env decls))
                         (lifted-caps (unless (comp-env-specials body-env)
                                        (analyze-local-fdefs fdefs is-labels body env))))
                    (if lifted-caps
                        ;; Lambda-lift non-escaping local functions to direct calls.
                        (let ((new-fbs nil)
                              (lf-entries nil))
                          (loop for fd in fdefs
                                for cap-entry in lifted-caps do
                            (let* ((fname (first fd))
                                   (ll (remove '&rest (second fd)))
                                   (restp (member '&rest (second fd)))
                                   (caps (cdr cap-entry))
                                   (arity (length ll))
                                   (total (+ arity (length caps)))
                                   (lf (make-ir-func (list :local fname)
                                                     :speed (comp-env-speed body-env)
                                                     :safety (comp-env-safety body-env)
                                                     :debug (comp-env-debug body-env))))
                              (setf (ir-func-lambda-list lf) ll
                                    (ir-func-min-args lf) total
                                    (ir-func-max-args lf) total
                                    (ir-func-is-local-p lf) t
                                    (ir-func-parent-func lf) fn
                                    (ir-func-consts lf) (ir-func-consts fn)
                                    (ir-func-const-map lf)
                                    (or (ir-func-const-map fn)
                                        (setf (ir-func-const-map fn) (cons nil nil))))
                              (push lf (ir-func-local-funcs fn))
                              (let ((fb (make-fn-binding :name fname :kind :local :ir-fn lf
                                                         :min-args (if restp (1- arity) arity)
                                                         :max-args (unless restp arity) :cap-names caps)))
                                (push fb new-fbs)
                                (push (list fd lf caps) lf-entries))))
                          (let ((lifted-env (copy-env body-env
                                                      :fns (append new-fbs (comp-env-fns body-env)))))
                            (dolist (entry (nreverse lf-entries))
                              (destructuring-bind (fd lf caps) entry
                                (compile-local-lambda lf (first fd) (ir-func-lambda-list lf) (cddr fd)
                                                      (if is-labels (copy-env inner-env :fns (comp-env-fns lifted-env)) env)
                                                      caps)))
                            (compile-progn body lifted-env tail-p)))
                        ;; General path: heap-allocated closures (escaping / varargs / complex)
                        (let ((cur-env inner-env)
                              (new-fns nil)
                              (cell-bindings nil))
                          ;; For LABELS, pre-allocate mutable cells for all mutually recursive closures!
                          (when is-labels
                            (dolist (fd fdefs)
                              (let* ((fname (first fd))
                                     (gname (gensym (format nil "FN-~A-" fname)))
                                     (nil-v (emit-const-literal fn bb nil))
                                     (cell (ir-emit fn bb :cell-make :args (list nil-v)
                                                    :rep :tagged :type :top))
                                     (vb (make-var-binding :name gname :kind :cell :val cell
                                                           :type :function :owner-fn fn))
                                     (fb (make-fn-binding :name fname :kind :closure :var-binding vb)))
                                (unless *captured-vars* (setf *captured-vars* (make-hash-table :test 'eq)))
                                (setf (gethash gname *captured-vars*) t)
                                (push (cons fd (cons vb fb)) cell-bindings)
                                (setf cur-env (copy-env cur-env
                                                        :vars (cons vb (comp-env-vars cur-env))
                                                        :fns (cons fb (comp-env-fns cur-env)))))))
                          (if is-labels
                              (progn
                                (dolist (entry (nreverse cell-bindings))
                                  (destructuring-bind (fd . (vb . fb)) entry
                                    (declare (ignore fb))
                                    (let* ((fname (first fd))
                                           (bname (if (consp fname) (second fname) fname)))
                                      (multiple-value-bind (fd-decls fd-doc fd-forms)
                                          (split-declarations-and-body (cddr fd) t)
                                        (declare (ignore fd-doc))
                                        (let ((wbody `(,@(when fd-decls `((declare ,@fd-decls)))
                                                       (block ,bname ,@fd-forms))))
                                          (multiple-value-bind (cf caps)
                                              (compile-lambda fname (second fd) wbody cur-env)
                                            (let ((clos (emit-closure-allocation cur-env cf caps)))
                                              (ir-emit fn bb :cell-set :args (list (var-binding-val vb) clos)
                                                       :has-dst nil))))))))
                                (compile-progn body (apply-declarations cur-env decls) tail-p))
                              ;; FLET: compile each fn in outer env, bind in body-env
                              (progn
                                (dolist (fd fdefs)
                                  (let* ((fname (first fd))
                                         (bname (if (consp fname) (second fname) fname))
                                         (gname (gensym (format nil "FN-~A-" fname))))
                                    (unless *captured-vars* (setf *captured-vars* (make-hash-table :test 'eq)))
                                    (setf (gethash gname *captured-vars*) t)
                                    (multiple-value-bind (fd-decls fd-doc fd-forms)
                                        (split-declarations-and-body (cddr fd) t)
                                      (declare (ignore fd-doc))
                                      (let ((wbody `(,@(when fd-decls `((declare ,@fd-decls)))
                                                     (block ,bname ,@fd-forms))))
                                        (multiple-value-bind (cf caps)
                                            (compile-lambda fname (second fd) wbody env)
                                          (let* ((clos (emit-closure-allocation env cf caps))
                                                 (vid (new-local-var-id fn))
                                                 (vb (make-var-binding :name gname :kind :local :var-id vid
                                                                       :type :function :owner-fn fn))
                                                 (fb (make-fn-binding :name fname :kind :closure :var-binding vb)))
                                            (ir-emit fn bb :var-set :args (list clos) :aux vid :has-dst nil)
                                            (push (cons vb fb) new-fns)))))))
                                (let ((flet-env body-env))
                                  (dolist (p new-fns)
                                    (setf flet-env (copy-env flet-env
                                                             :vars (cons (car p) (comp-env-vars flet-env))
                                                             :fns (cons (cdr p) (comp-env-fns flet-env)))))
                                  (compile-progn body flet-env tail-p))))))))))

             (:block
              (let* ((bname (first args))
                     (body (cdr args))
                     (escaping (and *escaping-blocks* (gethash bname *escaping-blocks*)))
                     (exit-bb (ir-new-block fn :block-exit))
                     (land-bb (when escaping (ir-new-block fn :block-land)))
                     (res-vid (new-local-var-id fn))
                     (tag-sym (when escaping (gensym (format nil "BLK-~A-" bname))))
                     (tag-val (when escaping
                                (ir-emit fn bb :cons
                                         :args (list (emit-const-literal fn bb bname)
                                                     (emit-const-literal fn bb nil))
                                         :rep :tagged :type :cons))))
                (let* ((env-with-tag env))
                  (when escaping
                    (unless *captured-vars* (setf *captured-vars* (make-hash-table :test 'eq)))
                    (setf (gethash tag-sym *captured-vars*) t)
                    (setf env-with-tag (bind-new-var env tag-sym tag-val :decl-type :cons))
                    (ir-emit fn bb :unwind-push :args (list tag-val)
                             :aux (list +unwind-block+ land-bb res-vid) :has-dst nil)
                    (let ((cv (ir-emit fn land-bb :catch-val :rep :tagged :type :top)))
                      (ir-emit fn land-bb :var-set :args (list cv) :aux res-vid :has-dst nil)
                      (ir-emit fn land-bb :br :aux exit-bb :has-dst nil)))
                  (let* ((blk (make-block-binding :name bname :target-bb exit-bb
                                                  :result-var-id res-vid :owner-fn fn
                                                  :escaping-p escaping :tag-val tag-sym
                                                  :bind-depth (comp-env-bind-depth env-with-tag)
                                                  :unwind-depth (comp-env-unwind-depth env-with-tag)
                                                  :uwp-depth (comp-env-uwp-depth env-with-tag)
                                                  :tail-p (and tail-p (not escaping))))
                         (new-env (copy-env env-with-tag
                                            :blocks (cons blk (comp-env-blocks env-with-tag))
                                            :unwind-depth (if escaping
                                                              (1+ (comp-env-unwind-depth env-with-tag))
                                                              (comp-env-unwind-depth env-with-tag)))))
                    (multiple-value-bind (val end-bb)
                        (compile-progn body new-env (and tail-p (not escaping)))
                      (unless (ir-block-terminated-p end-bb)
                        (when escaping
                          (ir-emit fn end-bb :unwind-pop :has-dst nil))
                        (ir-emit fn end-bb :var-set :args (list val) :aux res-vid :has-dst nil)
                        (ir-emit fn end-bb :br :aux exit-bb :has-dst nil)))
                    (values (ir-emit fn exit-bb :var-get :aux res-vid :rep :tagged :type :top)
                            exit-bb)))))

             (:return-from
              (let* ((bname (first args))
                     (val-form (second args))
                     (blk (env-find-block env bname)))
                (unless blk
                  (error "RETURN-FROM unknown block ~S" bname))
                ;; A local single-value exit can pop its cleanup and call it
                ;; with the same dynamic bindings as the protected form.
                (when (and *protected-cleanup* (literal-return-p exp)
                           (eq fn (block-binding-owner-fn blk)))
                  (destructuring-bind (outer closure) *protected-cleanup*
                    (when (and (eq fn (comp-env-cur-fn outer))
                               (= (comp-env-unwind-depth env) (1+ (comp-env-unwind-depth outer)))
                               (= (comp-env-bind-depth env) (comp-env-bind-depth outer))
                               (= (comp-env-uwp-depth env) (1+ (comp-env-uwp-depth outer)))
                               (= (block-binding-uwp-depth blk) (comp-env-uwp-depth outer)))
                      (ir-emit fn bb :unwind-pop :has-dst nil)
                      (ir-emit fn bb :call :args (list closure))
                      (let ((*protected-cleanup* nil))
                        (return-from compile-form
                          (compile-form exp (copy-env env :unwind-depth (comp-env-unwind-depth outer)
                                                         :uwp-depth (comp-env-uwp-depth outer))
                                        tail-p))))))
                (let* ((local-p (and (or (not (block-binding-escaping-p blk)) (constantp val-form))
                                     (eq (block-binding-owner-fn blk) fn)
                                     (= (comp-env-uwp-depth env) (block-binding-uwp-depth blk))))
                       (db (if local-p (- (comp-env-bind-depth env) (block-binding-bind-depth blk)) 0))
                       (du (if local-p (- (comp-env-unwind-depth env) (block-binding-unwind-depth blk)) 0))
                       (tail-ret-p (and local-p (block-binding-tail-p blk) (= db 0) (= du 0)))
                       (nl-tag-v (unless local-p
                                   (emit-var-read env (block-binding-tag-val blk)))))
                  (multiple-value-bind (val cur-bb)
                      (compile-form val-form env tail-ret-p)
                    (cond
                      (tail-ret-p
                       (unless (ir-block-terminated-p cur-bb)
                         (ir-emit fn cur-bb :ret :args (list val) :has-dst nil)))
                      (local-p
                       (unless (ir-block-terminated-p cur-bb)
                         ;; Pure local jump! Unwind any inner dynamic bindings and catch/block frames first
                         (when (> db 0)
                           (ir-emit fn cur-bb :unbind-special :aux db :has-dst nil))
                         (dotimes (i du)
                           (declare (ignore i))
                           (ir-emit fn cur-bb :unwind-pop :has-dst nil))
                         (ir-emit fn cur-bb :var-set :args (list val)
                                  :aux (block-binding-result-var-id blk) :has-dst nil)
                         (ir-emit fn cur-bb :br :aux (block-binding-target-bb blk) :has-dst nil)))
                      (t
                       (unless (ir-block-terminated-p cur-bb)
                         ;; Non-local exit via throw trampoline (preserves multiple values)!
                         (ir-emit fn cur-bb :throw :args (list nl-tag-v val)
                                  :aux +unwind-block+ :has-dst nil))))
                    (values (emit-const-literal fn cur-bb nil) cur-bb)))))

             (:tagbody
              (let* ((items args)
                     (tags nil))
                ;; Pre-create basic blocks for all tags
                (dolist (item items)
                  (when (or (symbolp item) (integerp item))
                    (push (cons item (ir-new-block fn (format nil "TAG-~A" item))) tags)))
                (let* ((ordered-tags (nreverse tags))
                       (escaping (and ordered-tags
                                      *escaping-tags*
                                      (dolist (pair ordered-tags nil)
                                        (when (gethash (car pair) *escaping-tags*)
                                          (return t)))))
                       (tag-vals (when escaping
                                   (let ((i 0) (acc nil))
                                     (dolist (pair ordered-tags (nreverse acc))
                                       (push (cons (car pair) i) acc)
                                       (incf i)))))
                       (tag-sym (when escaping (gensym "TB-")))
                       (env-with-tag env))
                  (when escaping
                    (let* ((land-bb (ir-new-block fn :tagbody-land))
                           (disp-bb (ir-new-block fn :tagbody-disp))
                           (tag-val (ir-emit fn bb :cons
                                             :args (list (emit-const-literal fn bb :tagbody)
                                                         (emit-const-literal fn bb nil))
                                             :rep :tagged :type :cons)))
                      (unless *captured-vars* (setf *captured-vars* (make-hash-table :test 'eq)))
                      (setf (gethash tag-sym *captured-vars*) t)
                      (setf env-with-tag (bind-new-var env tag-sym tag-val :decl-type :cons))
                      (ir-emit fn bb :unwind-push :args (list tag-val)
                               :aux (list +unwind-block+ land-bb nil) :has-dst nil)
                      ;; Landing pad catches tag index, re-pushes this tagbody's unwind frame,
                      ;; and dispatches to the target tag's basic block!
                      (let ((cv (ir-emit fn land-bb :catch-val :rep :tagged :type :top)))
                        (ir-emit fn land-bb :br :aux disp-bb :has-dst nil)
                        (let ((tag-v2 (emit-var-read (env-with-bb env-with-tag disp-bb) tag-sym)))
                          (ir-emit fn disp-bb :unwind-push :args (list tag-v2)
                                   :aux (list +unwind-block+ land-bb nil) :has-dst nil))
                        (let ((cur-disp disp-bb)
                              (idx 0))
                          (do ((rest ordered-tags (cdr rest)))
                              ((null (cdr rest))
                               (ir-emit fn cur-disp :br :aux (cdar rest) :has-dst nil))
                            (let* ((tbb (cdar rest))
                                   (next-disp (ir-new-block fn :tagbody-disp))
                                   (idx-v (emit-const-literal fn cur-disp idx))
                                   (cmp (ir-emit fn cur-disp :eq :args (list cv idx-v)
                                                 :rep :tagged :type :boolean)))
                              (ir-emit fn cur-disp :cond-br :args (list cmp)
                                       :aux (cons tbb next-disp) :has-dst nil)
                              (setf cur-disp next-disp)
                              (incf idx)))))))
                  (let* ((inner-unwind-depth (if escaping
                                                 (1+ (comp-env-unwind-depth env-with-tag))
                                                 (comp-env-unwind-depth env-with-tag)))
                         (tb (make-tagbody-binding :owner-fn fn
                                                   :escaping-p escaping
                                                   :tags ordered-tags
                                                   :tag-vals tag-vals
                                                   :tag-sym tag-sym
                                                   :bind-depth (comp-env-bind-depth env-with-tag)
                                                   :unwind-depth inner-unwind-depth
                                                   :uwp-depth (comp-env-uwp-depth env-with-tag)))
                         (tb-env (copy-env env-with-tag
                                           :tagbodies (cons tb (comp-env-tagbodies env-with-tag))
                                           :unwind-depth inner-unwind-depth))
                         (cur-bb bb))
                    (dolist (item items)
                      (cond
                        ((or (symbolp item) (integerp item))
                         (let ((tbb (cdr (assoc item ordered-tags :test #'eql))))
                           (unless (ir-block-terminated-p cur-bb)
                             (ir-emit fn cur-bb :br :aux tbb :has-dst nil))
                           (setf cur-bb tbb)))
                        (t
                         (multiple-value-bind (v next-bb)
                             (compile-form item (env-with-bb tb-env cur-bb) nil)
                           (declare (ignore v))
                           (setf cur-bb next-bb)))))
                    (when (and escaping (not (ir-block-terminated-p cur-bb)))
                      (ir-emit fn cur-bb :unwind-pop :has-dst nil))
                    (values (emit-const-literal fn cur-bb nil) cur-bb)))))

             (:go
              (let ((tag (first args)))
                (multiple-value-bind (tb tbb) (env-find-tag env tag)
                  (unless tb (error "GO to unknown tag ~S" tag))
                  (let ((local-p (and (eq (tagbody-binding-owner-fn tb) fn)
                                      (= (comp-env-uwp-depth env) (tagbody-binding-uwp-depth tb)))))
                    (unless (ir-block-terminated-p bb)
                      (if local-p
                          (let ((db (- (comp-env-bind-depth env) (tagbody-binding-bind-depth tb)))
                                (du (- (comp-env-unwind-depth env) (tagbody-binding-unwind-depth tb))))
                            (when (> db 0)
                              (ir-emit fn bb :unbind-special :aux db :has-dst nil))
                            (dotimes (i du)
                              (declare (ignore i))
                              (ir-emit fn bb :unwind-pop :has-dst nil))
                            (ir-emit fn bb :br :aux tbb :has-dst nil))
                          (let* ((idx (cdr (assoc tag (tagbody-binding-tag-vals tb) :test #'eql)))
                                 (tag-v (emit-var-read (env-with-bb env bb)
                                                       (tagbody-binding-tag-sym tb)))
                                 (idx-v (emit-const-literal fn bb idx)))
                            (ir-emit fn bb :throw :args (list tag-v idx-v)
                                     :aux +unwind-block+ :has-dst nil)))))
                  (values (emit-const-literal fn bb nil) bb))))

             (:catch
              (let* ((tag-form (first args))
                     (body (cdr args)))
                (when (and body (or (keywordp tag-form)
                                    (and (consp tag-form) (eq (car tag-form) 'quote)
                                         (symbolp (second tag-form)))))
                  (setq body (append (butlast body) (list (catch-tail-form (car (last body)) tag-form)))))
                (multiple-value-bind (tag-val cur-bb) (compile-form tag-form env nil)
                  (let ((exit-bb (ir-new-block fn :catch-exit))
                        (land-bb (ir-new-block fn :catch-land))
                        (res-vid (new-local-var-id fn)))
                    (ir-emit fn cur-bb :unwind-push :args (list tag-val)
                             :aux (list +unwind-catch+ land-bb res-vid) :has-dst nil)
                    (let ((cv (ir-emit fn land-bb :catch-val :rep :tagged :type :top)))
                      (ir-emit fn land-bb :var-set :args (list cv) :aux res-vid :has-dst nil)
                      (ir-emit fn land-bb :br :aux exit-bb :has-dst nil))
                    (let ((body-env (copy-env env :cur-bb cur-bb
                                                  :unwind-depth (1+ (comp-env-unwind-depth env)))))
                      (multiple-value-bind (val end-bb) (compile-progn body body-env nil)
                        (unless (ir-block-terminated-p end-bb)
                          (ir-emit fn end-bb :unwind-pop :has-dst nil)
                          (ir-emit fn end-bb :var-set :args (list val) :aux res-vid :has-dst nil)
                          (ir-emit fn end-bb :br :aux exit-bb :has-dst nil))))
                    (values (ir-emit fn exit-bb :var-get :aux res-vid :rep :tagged :type :top)
                            exit-bb)))))

             (:throw
              (multiple-value-bind (tag-val bb1) (compile-form (first args) env nil)
                (multiple-value-bind (res-val bb2)
                    (compile-form (second args) (env-with-bb env bb1) nil)
                  (ir-emit fn bb2 :throw :args (list tag-val res-val)
                           :aux +unwind-catch+ :has-dst nil)
                  (values (emit-const-literal fn bb2 nil) bb2))))

             (:unwind-protect
              (let* ((prot-form (first args))
                     (cleanup-forms (cdr args)))
                (when (and (explicit-values-p prot-form env)
                           (every (lambda (arg) (nontransferring-value-p arg env)) (cdr prot-form)))
                  (let ((vars (loop for arg in (cdr prot-form) collect (gensym "VALUE"))))
                    (return-from compile-form
                      (compile-form `(let ,(mapcar #'list vars (cdr prot-form))
                                       ,@cleanup-forms (values ,@vars)) env tail-p))))
                ;; Compile cleanup forms as a 0-arg closure!
                (multiple-value-bind (cf caps) (compile-lambda nil nil cleanup-forms env)
                  (let ((cleanup-clos (emit-closure-allocation env cf caps)))
                    (ir-emit fn bb :unwind-push :args (list cleanup-clos)
                             :aux (list +unwind-protect+ nil nil) :has-dst nil)
                    (let ((*protected-cleanup* (list env cleanup-clos))
                          (prot-env (copy-env env :unwind-depth (1+ (comp-env-unwind-depth env))
                                                  :uwp-depth (1+ (comp-env-uwp-depth env)))))
                      (multiple-value-bind (res end-bb) (compile-form prot-form prot-env nil)
                        (unless (ir-block-terminated-p end-bb)
                          (ir-emit fn end-bb :unwind-pop :has-dst nil)
                          (let* ((single (or (ir-val-const-p res)
                                             (single-valued-fallthrough-p prot-form env)
                                             (and (ir-val-def res)
                                                  (eq (ir-insn-op (ir-val-def res)) :copy))
                                             (single-valued-numeric-result-p res)))
                                 (saved (unless single
                                          (ir-emit fn end-bb :mv-save-all :args (list res)
                                                   :rep :tagged :type :simple-vector))))
                            (ir-emit fn end-bb :call :args (list cleanup-clos)
                                     :rep :tagged :type :top)
                            (return-from compile-form
                              (values (ir-emit fn end-bb (if single :copy :mv-restore-all)
                                               :args (list (or saved res))
                                               :rep :tagged :type (ir-val-type res))
                                      end-bb))))
                        (values res end-bb)))))))

             (:multiple-value-prog1
              (let ((first-form (first args))
                    (rest-forms (cdr args)))
                (multiple-value-bind (v1 bb1) (compile-form first-form env nil)
                  (let ((saved (ir-emit fn bb1 :mv-save-all :args (list v1)
                                        :rep :tagged :type :simple-vector)))
                    (multiple-value-bind (v2 bb2)
                        (compile-progn rest-forms (env-with-bb env bb1) nil)
                      (declare (ignore v2))
                      (let ((restored (ir-emit fn bb2 :mv-restore-all :args (list saved)
                                               :rep :tagged :type (ir-val-type v1))))
                        (values restored bb2)))))))

             (:multiple-value-call
              (let ((fn-form (first args))
                    (val-forms (cdr args)))
                (when (and (consp val-forms) (null (cdr val-forms))
                           (eq (standard-call-name fn-form env) 'cl:list))
                  (multiple-value-bind (v end) (compile-form (car val-forms) env nil)
                    (return-from compile-form
                      (values (unless (ir-block-terminated-p end)
                                (ir-emit fn end :mv-save-all :args (list v)
                                         :aux :list :rep :tagged :type :list))
                              end))))
                (let* ((name (standard-call-name fn-form env))
                       (expanded (or (conditional-values-call fn-form val-forms env)
                                     (and name (not (eq name (ir-func-name fn)))
                                          (fixed-multiple-value-call name val-forms env)))))
                  (when expanded (return-from compile-form (compile-form expanded env tail-p))))
                (multiple-value-bind (fn-val cur-bb) (compile-form fn-form env nil)
                  (unless (type-subtypep (ir-val-type fn-val) :function)
                    (let ((cf-sym-v (emit-const-literal fn cur-bb 'cl-user::%coerce-fn)))
                      (setf fn-val (ir-emit fn cur-bb :call-sym :args (list cf-sym-v fn-val)
                                            :aux 'cl-user::%coerce-fn
                                            :rep :tagged :type :function))))
                  (when (and (every (lambda (form) (and (consp form) (eq (car form) 'cl:values)))
                                    val-forms)
                             (not (env-find-fn env 'cl:values))
                             (not (assoc 'cl:values (comp-env-macros env)))
                             (not (gethash 'cl:values *compile-macros*))
                             (not (and *jit-runtime-mode* (macro-function 'cl:values)))
                             (not (env-notinline-p env 'cl:values)))
                    (let* ((arguments (loop for form in val-forms append (cdr form)))
                           (name (standard-call-name fn-form env)))
                      (when (and name (cdr arguments) (not (eq name (ir-func-name fn))))
                        (multiple-value-bind (handled value end)
                            (try-compile-builtin name arguments (env-with-bb env cur-bb) tail-p)
                          (when handled (return-from compile-form (values value end)))))
                      (multiple-value-bind (vals call-bb)
                          (compile-args-list arguments (env-with-bb env cur-bb))
                        (return-from compile-form
                          (values (unless (ir-block-terminated-p call-bb)
                                    (ir-emit fn call-bb (if tail-p :tail-call :call)
                                             :args (cons fn-val vals) :rep :tagged :type :top))
                                  call-bb)))))
                  (let ((mv-vecs nil))
                    (dolist (vf val-forms)
                      (multiple-value-bind (v next-bb)
                          (compile-form vf (env-with-bb env cur-bb) nil)
                        (let ((mv (ir-emit fn next-bb :mv-save-all :args (list v)
                                           :rep :tagged :type :simple-vector)))
                          (push mv mv-vecs)
                          (setf cur-bb next-bb))))
                    (values (ir-emit fn cur-bb :mv-call :args (cons fn-val (nreverse mv-vecs))
                                     :rep :tagged :type :top)
                            cur-bb)))))

             (:multiple-value-bind
              ;; Direct fast-path compilation of multiple-value-bind!
              (let ((vars (first args))
                    (val-form (second args))
                    (body (cddr args)))
                (multiple-value-bind (decls doc body-forms)
                    (split-declarations-and-body body)
                  (declare (ignore doc))
                  (multiple-value-bind (v0 cur-bb) (compile-form val-form env nil)
                    (let ((vals (list v0))
                          (single (single-valued-numeric-result-p v0)))
                      (loop for i from 1 below (length vars) do
                        (push (if single (emit-const-literal fn cur-bb nil)
                                  (ir-emit fn cur-bb :mv-ref :args (list v0) :aux i :rep :tagged :type :top))
                              vals))
                      (setf vals (nreverse vals))
                      (let ((body-env (apply-declarations (env-with-bb env cur-bb) decls))
                            (n-spec 0))
                        (loop for sym in vars for mv in vals do
                          (multiple-value-bind (ne sb)
                              (bind-new-var body-env sym mv :decl-type (env-var-type body-env sym env))
                            (setf body-env ne)
                            (when sb (incf n-spec))))
                        (multiple-value-bind (res end-bb)
                            (compile-progn body-forms body-env (and tail-p (= n-spec 0)))
                          (when (and (> n-spec 0) (not (ir-block-terminated-p end-bb)))
                            (ir-emit fn end-bb :unbind-special :aux n-spec :has-dst nil))
                          (values res end-bb))))))))

             (:the
              (let ((ty (parse-cl-type (first args)))
                    (subform (second args)))
                (multiple-value-bind (val next-bb) (compile-form subform env tail-p)
                  (let* ((old-ty (ir-val-type val))
                         (met (type-meet old-ty ty))
                         (new-ty (if (eq met :bottom) ty met)))
                    (if (and (symbolp subform) (not (eq new-ty old-ty)))
                        (let ((copy-v (ir-emit fn next-bb :copy
                                               :args (list val)
                                               :rep (ir-val-rep val)
                                               :type new-ty)))
                          (values copy-v next-bb))
                        (progn
                          (setf (ir-val-type val) new-ty)
                          (values val next-bb)))))))

             (:locally
              (multiple-value-bind (decls doc body)
                  (split-declarations-and-body args)
                (declare (ignore doc))
                (compile-progn body (apply-declarations env decls) tail-p)))

             (:symbol-macrolet
              (let ((bindings (first args)))
                (multiple-value-bind (decls doc body)
                    (split-declarations-and-body (cdr args))
                  (declare (ignore doc))
                  (let ((new-vars (comp-env-vars env)))
                    (dolist (b bindings)
                      (check-symbol-macro-binding (first b) env decls)
                      (push (make-var-binding :name (first b) :kind :symbol-macro
                                              :expansion (second b))
                            new-vars))
                    (compile-progn body (apply-declarations (copy-env env :vars new-vars) decls)
                                   tail-p)))))

             (:macrolet
              (let ((mdefs (first args)))
                (multiple-value-bind (decls doc body)
                    (split-declarations-and-body (cdr args))
                  (declare (ignore doc))
                  (let ((new-macs (get-or-compile-macrolet-macros exp mdefs env)))
                    (compile-progn body (apply-declarations (copy-env env :macros new-macs) decls)
                                   tail-p)))))

             (:eval-when
              (let ((sits (first args)))
                (if (or (member :execute sits) (member 'eval sits))
                    (compile-progn (cdr args) env tail-p)
                    (values (emit-const-literal fn bb nil) bb))))

             (:load-time-value
              (cond
                (*fasl-ltv-collector*
                 (let ((marker (funcall *fasl-ltv-collector* (first args))))
                   (values (emit-const-literal fn bb marker) bb)))
                (*jit-runtime-mode*
                 (let ((val (eval (first args))))
                   (values (emit-const-literal fn bb val) bb)))
                (t
                 (compile-form (first args) (make-comp-env :cur-fn fn :cur-bb bb
                                                           :speed (comp-env-speed env)
                                                           :safety (comp-env-safety env))
                               nil))))

             (:progv
              (multiple-value-bind (syms-v bb1) (compile-form (first args) env nil)
                (multiple-value-bind (vals-v bb2)
                    (compile-form (second args) (env-with-bb env bb1) nil)
                  (let ((saved-bsp (ir-emit fn bb2 :save-bind-sp :rep :i64 :type :fixnum)))
                    (ir-emit fn bb2 :progv-bind :args (list syms-v vals-v) :has-dst nil)
                    (multiple-value-bind (res end-bb)
                        (compile-progn (cddr args) (copy-env env :cur-bb bb2
                                                                 :uwp-depth (1+ (comp-env-uwp-depth env)))
                                       nil)
                      (unless (ir-block-terminated-p end-bb)
                        (ir-emit fn end-bb :restore-bind-sp :args (list saved-bsp) :has-dst nil))
                      (values res end-bb))))))

             ;; ---- Regular Function Calls (with Builtins, Self-Recursion, Local Fns!) ----
             (otherwise
              (let* ((direct (env-find-fn env op))
                     (name (and (not direct) (spread-local-name op args)))
                     (spread (and name (env-find-fn env name)))
                     (local-fb (or direct
                                   (and spread (eq (fn-binding-kind spread) :local)
                                        (null (fn-binding-max-args spread))
                                        (>= (- (length args) 2) (fn-binding-min-args spread))
                                        spread))))
                (cond
                  ;; 1. Local flet/labels function call
                  (local-fb
                   (multiple-value-bind (arg-vals cur-bb) (compile-args-list (if direct args (cdr args)) env)
                     (if (eq (fn-binding-kind local-fb) :local)
                         (let ((cap-vals nil)
                               (call-op (if tail-p :tail-call-local :call-local)))
                           (unless (fn-binding-max-args local-fb)
                             (let* ((required (fn-binding-min-args local-fb))
                                    (rest (if direct (emit-const-literal fn cur-bb nil)
                                              (car (last arg-vals)))))
                               (unless direct
                                 (setq arg-vals (butlast arg-vals))
                                 (let ((check 'cl-user::%apply-list-length))
                                   (ir-emit fn cur-bb :call-sym
                                            :args (list (emit-const-literal fn cur-bb check) rest
                                                        (emit-const-literal fn cur-bb (length arg-vals)))
                                            :aux check)))
                               (dolist (v (reverse (nthcdr required arg-vals)))
                                 (setf rest (ir-emit fn cur-bb :cons :args (list v rest) :type :cons)))
                               (setq arg-vals (append (subseq arg-vals 0 required) (list rest)))))
                           (dolist (cname (fn-binding-cap-names local-fb))
                             (let ((vb (env-find-var env cname)))
                               (push (ecase (var-binding-kind vb)
                                       (:local
                                        (ir-emit fn cur-bb :var-get :aux (var-binding-var-id vb)
                                                 :rep :tagged :type (var-binding-type vb)))
                                       (:cell
                                        (var-binding-val vb))
                                       (:env
                                        (ir-emit fn cur-bb :env-ref :aux (var-binding-var-id vb)
                                                 :rep :tagged :type (var-binding-type vb)))
                                       (:env-cell
                                        (ir-emit fn cur-bb :env-ref :aux (var-binding-var-id vb)
                                                 :rep :tagged :type :top)))
                                     cap-vals)))
                           (values (ir-emit fn cur-bb call-op
                                            :args (append arg-vals (nreverse cap-vals))
                                            :aux (fn-binding-ir-fn local-fb)
                                            :rep :tagged :type :top)
                                   cur-bb))
                         (let* ((vb (fn-binding-var-binding local-fb))
                                (fn-val (emit-var-read (env-with-bb env cur-bb) (var-binding-name vb)))
                                (call-op (if tail-p :tail-call :call)))
                           (values (ir-emit fn cur-bb call-op :args (cons fn-val arg-vals)
                                            :rep :tagged :type :top)
                                   cur-bb)))))
                  ((env-notinline-p env op)
                   (multiple-value-bind (vals call-bb) (compile-args-list args env)
                     (let ((sym (emit-const-literal fn call-bb op)))
                       (values (ir-emit fn call-bb (if tail-p :tail-call-sym :call-sym)
                                        :args (cons sym vals) :aux op :rep :tagged :type :top)
                               call-bb))))
                  ;; 2. Compiler macro expansion, Builtins/Intrinsics, Self-recursion, Global call
                  (t
                   (multiple-value-bind (cm-exp cm-p) (try-compiler-macroexpand exp env)
                     (if cm-p
                         (let ((*compiler-macro-depth* (+ (the fixnum *compiler-macro-depth*) 1)))
                           (compile-form cm-exp env tail-p))
                         (multiple-value-bind (handled res-v next-bb)
                             (if (and (eq op (ir-func-name fn))
                                      (not (and (eq op 'cl:-) (= (length args) 2)))
                                      (member (sym-kw op) '(:+ :- :* :/ := :< :> :<= :>= :sqrt :aref)))
                                 (values nil nil nil)
                                 (try-compile-builtin op args env tail-p))
                           (cond
                             (handled
                              (values res-v next-bb))
                             ;; 2b. Inline known defstruct slot accessors!
                             ((and (= (length args) 1)
                                   (not (eq op (ir-func-name fn)))
                                   (gethash op *compile-struct-accessors*))
                              (let ((entry (gethash op *compile-struct-accessors*)))
                                (multiple-value-bind (arg-vals cur-bb) (compile-args-list args env)
                                  (let ((idx-v (emit-const-literal fn cur-bb (car entry))))
                                    (values (ir-emit fn cur-bb :inst-ref
                                                     :args (list (first arg-vals) idx-v)
                                                     :rep :tagged :type (cdr entry))
                                            cur-bb)))))
                             ;; 3. Direct self-recursion! (Matches SBCL direct BL speed!)
                             ((and (eq op (ir-func-name fn))
                                   (not (ir-func-has-varargs-p fn))
                                   (= (length args) (ir-func-min-args fn)))
                              (multiple-value-bind (arg-vals cur-bb) (compile-args-list args env)
                                (let ((call-op (if tail-p :tail-call-self :call-self)))
                                  (values (ir-emit fn cur-bb call-op :args arg-vals :aux fn
                                                   :rep :tagged :type :top)
                                          cur-bb))))
                             ;; 4. Inline known defstruct constructors, else standard global symbol call
                             (t
                              (let ((ctor-info (and (not (eq op (ir-func-name fn)))
                                                    (gethash op *compile-struct-constructors*))))
                                (multiple-value-bind (ch cv cbb)
                                    (if ctor-info
                                        (try-inline-struct-constructor ctor-info args env)
                                        (values nil nil nil))
                                  (if ch
                                      (values cv cbb)
                                      (let ((kf-info (and (not (eq op (ir-func-name fn)))
                                                          (gethash op *compile-key-fast-fns*))))
                                        (multiple-value-bind (kh kv kbb)
                                            (if kf-info
                                                (try-compile-key-fast-call kf-info args env tail-p)
                                                (values nil nil nil))
                                          (if kh
                                              (values kv kbb)
                                              (multiple-value-bind (arg-vals cur-bb) (compile-args-list args env)
                                                (let* ((sym-v (emit-const-literal fn cur-bb op))
                                                       (call-op (if tail-p :tail-call-sym :call-sym)))
                                                  (values (ir-emit fn cur-bb call-op :args (cons sym-v arg-vals)
                                                                   :aux op :rep :tagged :type :top)
                                                          cur-bb)))))))))))))))))))))))))
