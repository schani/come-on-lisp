;;;; Come On Lisp — Top-Level Compiler Driver (Cold Core Builder + Runtime JIT)
;;;; Portable ANSI Common Lisp (runs under SBCL for bootstrap AND natively under COL!)

(in-package #:col-comp)

(defvar *compile-ftypes* (make-hash-table :test 'eq))

;;; ============================================================================
;;; Built-in Bootstrap Macros (available before src/core/control.lisp loads!)
;;; ============================================================================

(defun bootstrap-place (place)
  (if (symbolp place)
      (values nil place)
      (let ((temps (loop for arg in (cdr place) collect (gensym))))
        (values (mapcar #'list temps (cdr place)) (cons (car place) temps)))))

(defun install-bootstrap-macros ()
  "Install essential minimal macros in *compile-macros* for early tests and bootstrap."
  (flet ((reg (name fn)
           (setf (gethash name *compile-macros*) fn)))
    #+col
    (reg 'cl-user::%quasiquote (macro-function 'cl-user::%quasiquote))
    (reg 'cl:when
         (lambda (form env)
           (declare (ignore env))
           `(if ,(second form) (progn ,@(cddr form)) nil)))
    (reg 'cl:unless
         (lambda (form env)
           (declare (ignore env))
           `(if ,(second form) nil (progn ,@(cddr form)))))
    (reg 'cl:and
         (lambda (form env)
           (declare (ignore env))
           (let ((args (cdr form)))
             (cond ((null args) t)
                   ((null (cdr args)) (car args))
                   (t `(if ,(car args) (and ,@(cdr args)) nil))))))
    (reg 'cl:or
         (lambda (form env)
           (declare (ignore env))
           (let ((args (cdr form)))
             (cond ((null args) nil)
                   ((null (cdr args)) (car args))
                   (t (let ((g (gensym "OR-")))
                        `(let ((,g ,(car args)))
                           (if ,g ,g (or ,@(cdr args))))))))))
    (reg 'cl:cond
         (lambda (form env)
           (declare (ignore env))
           (let ((clauses (cdr form)))
             (if (null clauses)
                 nil
                 (let ((c (car clauses))
                       (rest (cdr clauses)))
                   (cond
                     ((eq (car c) t) (if (cdr c) `(progn ,@(cdr c)) t))
                     ((null (cdr c))
                      (let ((g (gensym "COND-")))
                        `(let ((,g ,(car c)))
                           (if ,g ,g (cond ,@rest)))))
                     (t `(if ,(car c) (progn ,@(cdr c)) (cond ,@rest)))))))))
    (reg 'cl:prog1
         (lambda (form env)
           (declare (ignore env))
           (let ((g (gensym "PROG1-")))
             `(let ((,g ,(second form)))
                ,@(cddr form)
                ,g))))
    (reg 'cl:prog2
         (lambda (form env)
           (declare (ignore env))
           `(progn ,(second form) (prog1 ,(third form) ,@(cdddr form)))))
    (reg 'cl:dotimes
         (lambda (form env)
           (declare (ignore env))
           (destructuring-bind ((var count &optional result) &body body) (cdr form)
             (multiple-value-bind (decls doc body-forms)
                 (split-declarations-and-body body)
               (declare (ignore doc))
               (let ((limit (gensym "LIMIT-"))
                     (loop-tag (gensym "DOTIMES-"))
                     (end-tag (gensym "DONE-")))
                 `(block nil
                    (let ((,limit ,count)
                          (,var 0))
                      (declare (type fixnum ,var))
                      ,@(when decls `((declare ,@decls)))
                      (tagbody
                        ,loop-tag
                        (when (>= ,var ,limit) (go ,end-tag))
                        ,@body-forms
                        (setq ,var (+ ,var 1))
                        (go ,loop-tag)
                        ,end-tag)
                      ,result)))))))
    (reg 'cl:dolist
         (lambda (form env)
           (declare (ignore env))
           (destructuring-bind ((var list-form &optional result) &body body) (cdr form)
             (multiple-value-bind (decls doc body-forms)
                 (split-declarations-and-body body)
               (declare (ignore doc))
               (let ((cur (gensym "CUR-"))
                     (loop-tag (gensym "DOLIST-"))
                     (end-tag (gensym "DONE-")))
                 `(block nil
                    (let ((,cur ,list-form)
                          (,var nil))
                      ,@(when decls `((declare ,@decls)))
                      (tagbody
                        ,loop-tag
                        (when (null ,cur) (go ,end-tag))
                        (setq ,var (car ,cur))
                        ,@body-forms
                        (setq ,cur (cdr ,cur))
                        (go ,loop-tag)
                        ,end-tag)
                      (setq ,var nil)
                      ,result)))))))
    (reg 'cl:do
         (lambda (form env)
           (declare (ignore env))
           (destructuring-bind (var-specs (end-test &rest result-forms) &body body) (cdr form)
             (let ((loop-tag (gensym "DO-"))
                   (inits nil)
                   (step-vars nil)
                   (step-forms nil))
               (dolist (vs var-specs)
                 (cond
                   ((symbolp vs) (push (list vs nil) inits))
                   (t
                    (push (list (first vs) (second vs)) inits)
                    (when (cddr vs)
                      (push (first vs) step-vars)
                      (push (third vs) step-forms)))))
               (setf inits (nreverse inits)
                     step-vars (nreverse step-vars)
                     step-forms (nreverse step-forms))
               (multiple-value-bind (decls doc body-forms)
                   (split-declarations-and-body body)
                 (declare (ignore doc))
                 (let ((step-code
                         (cond
                           ((null step-vars) nil)
                           ((= (length step-vars) 1)
                            `((setq ,(first step-vars) ,(first step-forms))))
                           (t
                            (let ((tmps (mapcar (lambda (v) (gensym (symbol-name v))) step-vars)))
                              `((let ,(mapcar #'list tmps step-forms)
                                  (setq ,@(loop for v in step-vars for tm in tmps
                                                append (list v tm))))))))))
                   `(block nil
                      (let ,inits
                        ,@(when decls `((declare ,@decls)))
                        (tagbody
                          ,loop-tag
                          (when ,end-test (return-from nil (progn ,@result-forms)))
                          ,@body-forms
                          ,@step-code
                          (go ,loop-tag))))))))))
    (reg 'cl:do*
         (lambda (form env)
           (declare (ignore env))
           (destructuring-bind (var-specs (end-test &rest result-forms) &body body) (cdr form)
             (let ((loop-tag (gensym "DO*-"))
                   (inits nil)
                   (steps nil))
               (dolist (vs var-specs)
                 (cond
                   ((symbolp vs) (push (list vs nil) inits))
                   (t
                    (push (list (first vs) (second vs)) inits)
                    (when (cddr vs)
                      (push `(setq ,(first vs) ,(third vs)) steps)))))
               (multiple-value-bind (decls doc body-forms)
                   (split-declarations-and-body body)
                 (declare (ignore doc))
                 `(block nil
                    (let* ,(nreverse inits)
                      ,@(when decls `((declare ,@decls)))
                      (tagbody
                        ,loop-tag
                        (when ,end-test (return-from nil (progn ,@result-forms)))
                        ,@body-forms
                        ,@(nreverse steps)
                        (go ,loop-tag)))))))))
    (reg 'cl:return
         (lambda (form env)
           (declare (ignore env))
           `(return-from nil ,(second form))))
    (dolist (op '(incf decf))
      (reg op (lambda (form env)
                (declare (ignore env))
                (multiple-value-bind (bindings ref) (bootstrap-place (second form))
                  (let ((delta (if (cddr form) (third form) 1)))
                    `(let* ,bindings
                       (setf ,ref (,(if (eq (car form) 'incf) '+ '-) ,ref ,delta))))))))
    (reg 'cl:push
         (lambda (form env)
           (declare (ignore env))
           (multiple-value-bind (bindings ref) (bootstrap-place (third form))
             (let ((item (gensym)))
               `(let* ((,item ,(second form)) ,@bindings)
                  (setf ,ref (cons ,item ,ref)))))))
    (reg 'cl:pop
         (lambda (form env)
           (declare (ignore env))
           (multiple-value-bind (bindings ref) (bootstrap-place (second form))
             (let ((old (gensym)))
               `(let* (,@bindings (,old ,ref))
                  (setf ,ref (cdr ,old))
                  (car ,old))))))
    (reg 'cl:setf
         (lambda (form env)
           (declare (ignore env))
           (let ((pairs (cdr form)))
             (cond
               ((null pairs) nil)
               ((> (length pairs) 2)
                `(progn
                   ,@(loop for (p v) on pairs by #'cddr collect `(setf ,p ,v))))
               (t
                (let ((place (first pairs))
                      (val (second pairs)))
                  (cond
                    ((symbolp place) `(setq ,place ,val))
                    ((consp place)
                     (case (sym-kw (car place))
                       ((:car :cdr)
                        (let ((cell (gensym)) (new (gensym)))
                          `(let* ((,cell ,(second place)) (,new ,val))
                             (,(if (eq (car place) 'car) 'rplaca 'rplacd) ,cell ,new)
                             ,new)))
                       (:svref `(%svset ,(second place) ,(third place) ,val))
                       (:aref `(%aset ,(second place) ,(third place) ,val))
                       (:char `(%aset ,(second place) ,(third place) ,val))
                       (:schar `(%aset ,(second place) ,(third place) ,val))
                       (:symbol-value `(%sym-set-val ,(second place) ,val))
                       (:symbol-function `(%sym-set-fn ,(second place) ,val))
                       (:symbol-plist `(%sym-set-plist ,(second place) ,val))
                       (:fdefinition `(%sym-set-fn ,(second place) ,val))
                       (otherwise
                        ;; Fall back to (funcall #'(setf op) val args...)
                        (multiple-value-bind (bindings ref) (bootstrap-place place)
                          `(let* ,bindings (funcall #'(setf ,(car ref)) ,val ,@(cdr ref)))))))
                    (t (error "Bootstrap SETF: unsupported place ~S" place)))))))))))

;;; ============================================================================
;;; Top-Level Compilation Context & Form Processing
;;; ============================================================================

(defstruct cold-build-state
  (img (make-genesis-image))
  (init-forms nil)     ; list of top-level forms to execute in startup entry fn
  (macros nil)         ; list of (name . lambda-form) for runtime macro registration
  (defuns-count 0))

(defun make-macro-lambda-form (mname mll mbody)
  "Build a portable (lambda (form env) ...) macroexpander form supporting &whole and &environment."
  (let ((whole-var nil)
        (env-var nil)
        (clean-ll nil)
        (form-sym (gensym "FORM-"))
        (env-sym (gensym "ENV-")))
    (let ((tail mll))
      (when (and (consp tail) (eq (car tail) '&whole))
        (setf whole-var (second tail)
              tail (cddr tail)))
      (loop while tail do
        (cond
          ((not (consp tail))
           ;; dotted tail: preserve as &rest
           (push '&rest clean-ll)
           (push tail clean-ll)
           (setf tail nil))
          ((eq (car tail) '&environment)
           (setf env-var (second tail)
                 tail (cddr tail)))
          (t
           (push (car tail) clean-ll)
           (setf tail (cdr tail))))))
    (setf clean-ll (nreverse clean-ll))
    (multiple-value-bind (decls doc body-forms)
        (split-declarations-and-body mbody t)
      `(lambda (,form-sym ,env-sym)
         ,@(when doc (list doc))
         ,@(unless env-var `((declare (ignore ,env-sym))))
         (let (,@(when (and whole-var (symbolp whole-var)) `((,whole-var ,form-sym)))
               ,@(when env-var `((,env-var ,env-sym))))
           (destructuring-bind ,(if (consp whole-var) (cons whole-var clean-ll) clean-ll)
               ,(if (consp whole-var) `(cons ,form-sym (cdr ,form-sym)) `(cdr ,form-sym))
             ,@(when decls `((declare ,@decls)))
             (block ,mname ,@body-forms)))))))

(defun process-declaim-spec (spec)
  (when (consp spec)
    (case (sym-kw (car spec))
      (:special
       (dolist (s (cdr spec))
         (setf (gethash s *compile-specials*) t)))
      (:optimize
       (dolist (q (cdr spec))
         (let ((k (if (consp q) (car q) q))
               (v (if (consp q) (second q) 3)))
           (case (sym-kw k)
             (:speed  (setf *compile-speed* v))
             (:safety (setf *compile-safety* v))
             (:debug  (setf *compile-debug* v))))))
      (:ftype
       (let ((ft (second spec)))
         (dolist (fn-name (cddr spec))
           (setf (gethash fn-name *compile-ftypes*) ft))))
      ((:inline :notinline)
       (dolist (fn-name (cdr spec))
         (if (eq (car spec) 'notinline)
             (pushnew fn-name (car *compile-notinline*) :test #'equal)
             (setf (car *compile-notinline*)
                   (remove fn-name (car *compile-notinline*) :test #'equal))))))))

(defun check-defun-name (name)
  (when (and (symbolp name) (special-operator-p name)) (error 'program-error)))

(defun wrap-defun-body (name body)
  "Wrap DEFUN body in implicit (block <block-name> ...) preserving declarations and docstring."
  (multiple-value-bind (decls doc forms)
      (split-declarations-and-body body t)
    (let ((bname (if (consp name) (second name) name)))
      `(,@(when doc (list doc)) ,@(when decls `((declare ,@decls)))
        (block ,bname ,@forms)))))

(defun key-fast-wrapper-body (body worker args)
  (let ((doc (nth-value 1 (split-declarations-and-body body t))))
    `(,@(when doc (list doc))
      (declare (optimize (speed 3) (safety 1)))
      (,worker ,@args))))

(defun wrap-key-fast-worker-body (fname raw-body prelude)
  "Wrap a %KF- positional worker body, applying lazy non-constant default bindings when PRELUDE is non-nil."
  (if (null prelude)
      (wrap-defun-body fname raw-body)
      (multiple-value-bind (decls doc forms)
          (split-declarations-and-body raw-body t)
        (declare (ignore doc))
        (let ((opt-decls nil)
              (bname (if (consp fname) (second fname) fname)))
          (dolist (d decls)
            (when (and (consp d) (eq (sym-kw (car d)) :optimize))
              (push d opt-decls)))
          `(,@(when opt-decls `((declare ,@(nreverse opt-decls))))
            (let* ,prelude
              ,@(when decls `((declare ,@decls)))
              (block ,bname ,@forms)))))))

(defun cold-compile-toplevel-form (state form)
  "Compile one top-level form into cold-build-state STATE."
  (when (consp form)
    (let ((op (car form))
          (args (cdr form)))
      (case (sym-kw op)
        (:progn
         (dolist (f args) (cold-compile-toplevel-form state f))
         (return-from cold-compile-toplevel-form))

        (:eval-when
         (let ((sits (first args))
               (body (cdr args)))
           (when (or (member :compile-toplevel sits) (member 'compile sits))
             (dolist (f body) (eval f)))
           (when (or (member :load-toplevel sits) (member 'load sits)
                     (member :execute sits) (member 'eval sits))
             (dolist (f body) (cold-compile-toplevel-form state f))))
         (return-from cold-compile-toplevel-form))

        (:declaim
         (dolist (spec args) (process-declaim-spec spec))
         (return-from cold-compile-toplevel-form))

        (:in-package
         (let ((pkg (find-package (first args))))
           (when pkg (setf *package* pkg)))
         (return-from cold-compile-toplevel-form))

        (:defmacro
         (let* ((mname (first args))
                (mll (second args))
                (mbody (cddr args))
                (lform (make-macro-lambda-form mname mll mbody))
                (expander (compile nil lform)))
           (setf (gethash mname *compile-macros*) expander)
           (push (cons mname lform) (cold-build-state-macros state)))
         (return-from cold-compile-toplevel-form))

        (:defun
         (let* ((fname (first args))
                (ll (second args))
                (raw-body (cddr args)))
           (when (symbolp fname) (remhash fname *compile-key-fast-fns*))
           (register-defun-inline-info fname ll raw-body)
           (multiple-value-bind (wsym wll kf-info wargs prelude)
               (unless (and (symbolp fname) (gethash fname *compile-struct-constructors*))
                 (analyze-key-fast-defun fname ll))
             (if wsym
                 (progn
                   (setf (gethash fname *compile-key-fast-fns*) kf-info)
                   (let* ((wbody (wrap-key-fast-worker-body fname raw-body prelude))
                          (wunit (compile-lambda-to-unit wsym wll wbody))
                          (wrap-body (key-fast-wrapper-body raw-body wsym wargs))
                          (unit (compile-lambda-to-unit fname ll wrap-body)))
                     (genesis-install-defun (cold-build-state-img state) wsym wunit)
                     (genesis-install-defun (cold-build-state-img state) fname unit)
                     (incf (cold-build-state-defuns-count state))))
                 (let* ((body (wrap-defun-body fname raw-body))
                        (unit (compile-lambda-to-unit fname ll body)))
                   (genesis-install-defun (cold-build-state-img state) fname unit)
                   (incf (cold-build-state-defuns-count state))))))
         (return-from cold-compile-toplevel-form))

        (:defvar
         (let ((sym (first args))
               (has-init (cdr args))
               (init (second args)))
           (setf (gethash sym *compile-specials*) t)
           (let ((sval (genesis-intern-symbol (cold-build-state-img state) sym)))
             ;; Mark special flag (bit 0)
             (genesis-set-word (cold-build-state-img state)
                               (- sval +tag-symbol+) +sym-flags+ (box-fixnum 1)))
           (when has-init
             (push `(when (%unboundp (%sym-val ',sym))
                      (%sym-set-val ',sym ,init))
                   (cold-build-state-init-forms state))))
         (return-from cold-compile-toplevel-form))

        (:defparameter
         (let ((sym (first args))
               (init (second args)))
           (setf (gethash sym *compile-specials*) t)
           (let ((sval (genesis-intern-symbol (cold-build-state-img state) sym)))
             (genesis-set-word (cold-build-state-img state)
                               (- sval +tag-symbol+) +sym-flags+ (box-fixnum 1)))
           (push `(%sym-set-val ',sym ,init)
                 (cold-build-state-init-forms state)))
         (return-from cold-compile-toplevel-form))

        (:defconstant
         (let ((sym (first args))
               (val-form (second args)))
           (setf (gethash sym *compile-specials*) t)
           ;; If val-form is trivially constant, record in *compile-constants* too!
           (when (or (numberp val-form) (characterp val-form) (stringp val-form)
                     (keywordp val-form) (eq val-form t) (eq val-form nil))
             (setf (gethash sym *compile-constants*) val-form))
           (let ((sval (genesis-intern-symbol (cold-build-state-img state) sym)))
             (genesis-set-word (cold-build-state-img state)
                               (- sval +tag-symbol+) +sym-flags+ (box-fixnum 3)))
           (push `(%sym-set-val ',sym ,val-form)
                 (cold-build-state-init-forms state)))
         (return-from cold-compile-toplevel-form)))))

  ;; Otherwise: try macroexpanding once; if it expands to a top-level form, recurse!
  (multiple-value-bind (exp expanded)
      (col-macroexpand-1 form (make-comp-env))
    (if expanded
        (cold-compile-toplevel-form state exp)
        (push form (cold-build-state-init-forms state)))))

(defun finalize-cold-core (state out-path &key entry-form install-runtime-macros)
  "Compile the collected top-level init forms (+ optional ENTRY-FORM) into the image entry function
   and write the relocatable .core file to OUT-PATH."
  (let* ((img (cold-build-state-img state))
         (install-sym (intern "%INSTALL-MACRO" "CL-USER"))
         (macro-forms
           (when install-runtime-macros
             (loop for (mname . lform) in (nreverse (cold-build-state-macros state))
                   collect `(,install-sym ',mname ,lform))))
         (inits (append (nreverse (cold-build-state-init-forms state)) macro-forms))
         (body (if entry-form (append inits (list entry-form)) (or inits '(nil))))
         (entry-unit (compile-lambda-to-unit '%cold-entry nil body))
         (entry-fn-val (genesis-make-func-from-unit img entry-unit)))
    (setf (genesis-image-entry-fn img) entry-fn-val)
    ;; Store list of all created symbols in global-roots so GC traces EVERY interned symbol!
    (let ((sym-list +genesis-nil-val+))
      (dolist (pair (genesis-image-all-syms img))
        (setf sym-list (genesis-alloc-cons img (cdr pair) sym-list)))
      (setf (genesis-image-global-roots img) sym-list))
    (genesis-write-core img out-path)))

(defun compile-forms-to-core (forms out-path &key (speed 2) (safety 1) (debug 1) entry-form install-runtime-macros)
  "Compile a list of top-level Lisp FORMS directly into a standalone executable .core image!"
  (let ((*jit-runtime-mode* nil)
        (*cold-compiling* t)
        (*compile-speed* speed)
        (*compile-safety* safety)
        (*compile-debug* debug)
        (*compile-macros* (make-hash-table :test 'eq))
        (*compile-specials* (make-hash-table :test 'eq))
        (*compile-constants* (make-hash-table :test 'eq))
        (*compile-ftypes* (make-hash-table :test 'eq))
        (*compile-notinline* (list nil))
        (*compile-struct-accessors* (make-hash-table :test 'eq))
        (*compile-struct-setters* (make-hash-table :test 'eq))
        (*compile-struct-constructors* (make-hash-table :test 'eq))
        (*compile-key-fast-fns* (make-hash-table :test 'eq)))
    (install-bootstrap-macros)
    (let ((state (make-cold-build-state)))
      (dolist (f forms)
        (cold-compile-toplevel-form state f))
      (finalize-cold-core state out-path :entry-form entry-form
                          :install-runtime-macros install-runtime-macros))))

#+sbcl
(defun cold-source-readtable ()
  ;; COL reads base strings for narrow string tokens. Preserve the element type
  ;; of constructed literals (including #. forms) in genesis.
  (let ((table (copy-readtable))
        (reader (get-macro-character #\")))
    (set-macro-character #\"
      (lambda (stream char)
        (let ((s (funcall reader stream char)))
          (if (and (stringp s) (every (lambda (c) (typep c 'base-char)) s))
              (coerce s 'simple-base-string)
              s)))
      nil table)
    table))

(defun compile-files-to-core (files out-path &key (speed 2) (safety 1) (debug 1) entry-form install-runtime-macros)
  "Read and compile a list of Common Lisp source FILES into a standalone .core image!"
  (let (#+sbcl (*readtable* (cold-source-readtable))
        (*jit-runtime-mode* nil)
        (*cold-compiling* t)
        (*compile-speed* speed)
        (*compile-safety* safety)
        (*compile-debug* debug)
        (*compile-macros* (make-hash-table :test 'eq))
        (*compile-specials* (make-hash-table :test 'eq))
        (*compile-constants* (make-hash-table :test 'eq))
        (*compile-ftypes* (make-hash-table :test 'eq))
        (*compile-notinline* (list nil))
        (*compile-struct-accessors* (make-hash-table :test 'eq))
        (*compile-struct-setters* (make-hash-table :test 'eq))
        (*compile-struct-constructors* (make-hash-table :test 'eq))
        (*compile-key-fast-fns* (make-hash-table :test 'eq)))
    (install-bootstrap-macros)
    (let ((state (make-cold-build-state)))
      (dolist (path files)
        (let ((*package* (find-package "CL-USER")))
          (with-open-file (in path :direction :input)
            (let ((eof (gensym "EOF-")))
              (loop for form = (read in nil eof)
                    until (eq form eof) do
                      (cold-compile-toplevel-form state form))))))
      (finalize-cold-core state out-path :entry-form entry-form
                          :install-runtime-macros install-runtime-macros))))

;;; ============================================================================
;;; Debugging Helpers: Inspect SSA IR & ARM64 Disassembly
;;; ============================================================================

(defun disassemble-lambda (name ll body &key (speed 3) (safety 0) (print-ir nil))
  "Compile (lambda ll . body) and print its ARM64 disassembly (and optionally SSA IR)!"
  (let ((*compile-speed* speed)
        (*compile-safety* safety))
    (install-bootstrap-macros)
    (multiple-value-bind (ir-fn _) (compile-lambda name ll body (make-comp-env :speed speed :safety safety))
      (declare (ignore _))
      (optimize-ir-func ir-fn)
      (regalloc-ir-func ir-fn)
      (when print-ir (ir-print-func ir-fn))
      (let ((unit (codegen-ir-func ir-fn)))
        (format t "~%=== ARM64 DISASSEMBLY: ~S (~D bytes) ===~%"
                name (length (compiled-unit-bytes unit)))
        (disassemble-bytes (compiled-unit-bytes unit))
        unit))))
