;;;; Come On Lisp — Native ARM64 Runtime JIT Compiler & Evaluator Hooks
;;;; Runs natively inside Come On Lisp (#+col); cleanly no-ops under host SBCL.

(in-package #:col-comp)

;;; Separate host JIT compile-time tables so self-hosting cold-core builds
;;; never collide with host runtime macros/specials/types!
(defvar *jit-macros* (make-hash-table :test 'eq))
(defvar *jit-specials* (make-hash-table :test 'eq))
(defvar *jit-constants* (make-hash-table :test 'eq))
(defvar *jit-ftypes* (make-hash-table :test 'eq))
(defvar *jit-inline-fns* (make-hash-table :test 'eq))
(defvar *jit-struct-accessors* (make-hash-table :test 'eq))
(defvar *jit-struct-setters* (make-hash-table :test 'eq))
(defvar *jit-struct-constructors* (make-hash-table :test 'eq))
(defvar *jit-key-fast-fns* (make-hash-table :test 'eq))
(defvar *jit-code-bytes* (make-hash-table :test 'eq))

#+col
(defun jit-materialize-code (unit)
  "Copy COMPILED-UNIT machine bytes into MAP_JIT and allocate a live WT_CODE object."
  (let* ((src-bytes (compiled-unit-bytes unit))
         (nbytes (length src-bytes))
         (bv (cl-user::%alloc-vec +wt-vec-u8+ nbytes 1))
         (src-consts (compiled-unit-consts unit))
         (nconsts (length src-consts))
         (cv (cl-user::%alloc-vec +wt-simple-vector+ nconsts 8)))
    (dotimes (i nbytes)
      (cl-user::%raw-u8-set bv i (aref src-bytes i)))
    (dotimes (i nconsts)
      (let ((el (aref src-consts i)))
        (cl-user::%svset cv i (if (compiled-unit-p el)
                                  (jit-materialize-code el)
                                  el))))
    (let ((code (cl-user::%rt-jit-alloc-code bv cv (compiled-unit-name unit))))
      (setf (gethash code *jit-code-bytes*) bv)
      code)))

#+col
(defun jit-materialize-func (unit)
  "Materialize a COMPILED-UNIT into an executable native ARM64 WT_FUNC."
  (let ((code (jit-materialize-code unit)))
    (cl-user::%alloc-func code (compiled-unit-name unit))))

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
    (let ((definition-env *macrolet-definition-env*)
          (*macrolet-definition-env* nil)
          (*analysis-active* nil)
          (*jit-runtime-mode* t)
          (*compile-macros* *jit-macros*)
          (*compile-specials* *jit-specials*)
          (*compile-constants* *jit-constants*)
          (*compile-ftypes* *jit-ftypes*)
          (*compile-inline-fns* *jit-inline-fns*)
          (*compile-struct-accessors* *jit-struct-accessors*)
          (*compile-struct-setters* *jit-struct-setters*)
          (*compile-struct-constructors* *jit-struct-constructors*)
          (*compile-key-fast-fns* *jit-key-fast-fns*))
      (let ((unit (if definition-env
                      (compile-lambda-to-unit name ll body definition-env)
                      (compile-lambda-to-unit name ll body))))
        (jit-materialize-func unit)))))

#+col
(defun jit-eval-form (form)
  "Evaluate FORM using the native ARM64 JIT compiler."
  (cond
    ;; Fast paths for trivial atoms
    ((null form) nil)
    ((eq form t) t)
    ((keywordp form) form)
    ((symbolp form)
     (multiple-value-bind (exp expanded) (cl-user::%symbol-macro-expansion form)
       (if expanded
           (jit-eval-form exp)
           (symbol-value form))))
    ((atom form) form)
    (t
     (let ((op (car form))
           (args (cdr form)))
       (case op
         (quote (first args))

         (progn
          (if (null args)
              nil
              (let ((cur args))
                (tagbody
                 lp
                   (when (null (cdr cur))
                     (return-from jit-eval-form (jit-eval-form (car cur))))
                   (jit-eval-form (car cur))
                   (setq cur (cdr cur))
                   (go lp)))))

         (locally
          (multiple-value-bind (decls doc forms) (split-declarations-and-body args)
            (declare (ignore doc))
            (dolist (d decls)
              (when (and (consp d) (eq (car d) 'special))
                (dolist (s (cdr d))
                  (cl-user::%interp-mark-special s)
                  (setf (gethash s *jit-specials*) t))))
            (jit-eval-form (cons 'progn forms))))

         (eval-when
          (let ((sits (first args)))
            (when (or (member :execute sits) (member 'eval sits))
              (jit-eval-form (cons 'progn (cdr args))))))

         (declaim
          (let ((*compile-specials* *jit-specials*)
                (*compile-ftypes* *jit-ftypes*)
                (*compile-inline-fns* *jit-inline-fns*))
            (dolist (spec args)
              (process-declaim-spec spec)
              (when (and (consp spec) (eq (car spec) 'special))
                (dolist (s (cdr spec))
                  (cl-user::%interp-mark-special s)))))
          nil)

         (in-package
          (unless (= (length args) 1)
            (error 'simple-program-error
                   :format-control "IN-PACKAGE expects 1 argument, got ~D"
                   :format-arguments (list (length args))))
          (let ((pkg (find-package (first args))))
            (unless pkg (error 'package-error :package (first args)))
            (setq *package* pkg)))

         (defvar
          (let ((sym (first args)))
            (cl-user::%interp-mark-special sym)
            (setf (gethash sym *jit-specials*) t)
            (when (and (cdr args) (cl-user::%unboundp (cl-user::%sym-val sym)))
              (cl-user::%sym-set-val sym (jit-eval-form (second args))))
            (when (cddr args)
              (setf (documentation sym 'variable) (third args)))
            sym))

         (defparameter
          (let ((sym (first args)))
            (cl-user::%interp-mark-special sym)
            (setf (gethash sym *jit-specials*) t)
            (cl-user::%sym-set-val sym (jit-eval-form (second args)))
            (when (cddr args)
              (setf (documentation sym 'variable) (third args)))
            sym))

         (defconstant
          (let ((sym (first args))
                (val (jit-eval-form (second args))))
            (cl-user::%interp-mark-special sym)
            (cl-user::%sym-set-flags sym (logior (cl-user::%sym-flags sym) 3))
            (setf (gethash sym *jit-specials*) t)
            (when (or (numberp val) (characterp val) (stringp val)
                      (keywordp val) (eq val t) (eq val nil))
              (setf (gethash sym *jit-constants*) val))
            (cl-user::%sym-set-val sym val)
            (when (cddr args)
              (setf (documentation sym 'variable) (third args)))
            sym))

         (defmacro
          (let* ((mname (first args))
                 (mll (second args))
                 (mbody (cddr args))
                 (lform (make-macro-lambda-form mname mll mbody))
                 (expander (jit-compile-lambda mname lform)))
            (cl-user::%install-macro mname expander)
            mname))

         (defun
          (let* ((fname (first args))
                 (ll (second args))
                 (body (cddr args)))
            (when (symbolp fname) (remhash fname *jit-key-fast-fns*))
            (let ((*compile-struct-accessors* *jit-struct-accessors*)
                  (*compile-struct-setters* *jit-struct-setters*)
                  (*compile-struct-constructors* *jit-struct-constructors*))
              (register-defun-inline-info fname ll body))
            (multiple-value-bind (wsym wll kf-info wargs prelude)
                (unless (and (symbolp fname) (gethash fname *jit-struct-constructors*))
                  (analyze-key-fast-defun fname ll))
              (if wsym
                  (progn
                    (setf (gethash fname *jit-key-fast-fns*) kf-info)
                    (let* ((wbody (wrap-key-fast-worker-body fname body prelude))
                           (wfn (jit-compile-lambda wsym `(lambda ,wll ,@wbody) :raw))
                           (fn (jit-compile-lambda fname
                                                   `(lambda ,ll
                                                      (declare (optimize (speed 3) (safety 1)))
                                                      (,wsym ,@wargs)))))
                      (cl-user::%sym-set-fn wsym wfn)
                      (cl-user::%sym-set-fn fname fn)
                      fname))
                  (let ((fn (jit-compile-lambda fname `(lambda ,ll ,@body))))
                    (if (and (consp fname) (eq (car fname) 'setf))
                        (cl-user::%sym-set-setf-fn (second fname) fn)
                        (cl-user::%sym-set-fn fname fn))
                    fname)))))

         (otherwise
          (multiple-value-bind (exp expanded) (cl:macroexpand-1 form)
            (if expanded
                (jit-eval-form exp)
                ;; Compile arbitrary expression as a 0-arg native ARM64 thunk and call it!
                (let ((thunk (jit-compile-lambda nil `(lambda () ,form))))
                  (funcall thunk))))))))))

#+col
(defun jit-disassemble (fn-designator)
  "Disassemble a native ARM64 compiled function."
  (let ((fn (cond
              ((functionp fn-designator) fn-designator)
              ((symbolp fn-designator) (symbol-function fn-designator))
              ((and (consp fn-designator) (eq (car fn-designator) 'setf))
               (fdefinition fn-designator))
              (t (error "DISASSEMBLE: not a function designator: ~S" fn-designator)))))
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
  (let ((*compile-specials* *jit-specials*)
        (*compile-ftypes* *jit-ftypes*)
        (*compile-inline-fns* *jit-inline-fns*))
    (dolist (spec specs)
      (process-declaim-spec spec)
      (when (and (consp spec) (eq (car spec) 'special))
        (dolist (s (cdr spec))
          (cl-user::%interp-mark-special s)))))
  nil)

#+col
(defun install-jit-hooks ()
  "Activate Come On Lisp's native ARM64 JIT compiler for EVAL, COMPILE, COMPILE-FILE, LOAD, and DISASSEMBLE."
  (setq cl-user::*jit-compile-hook* #'jit-compile-lambda)
  (setq cl-user::*jit-eval-hook* #'jit-eval-form)
  (setq cl-user::*jit-disassemble-hook* #'jit-disassemble)
  (setq cl-user::*jit-compile-file-hook* #'jit-compile-file)
  (setq cl-user::*jit-load-fasl-hook* #'jit-load-fasl)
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
  (cl-user::%install-macro
   'defvar
   (lambda (form env)
     (declare (ignore env))
     (when (or (null (cdr form)) (> (length form) 4))
       (error 'simple-program-error
              :format-control "DEFVAR expects 1 to 3 arguments, got ~D"
              :format-arguments (list (length (cdr form)))))
     (let ((sym (second form))
           (has-val (consp (cddr form)))
           (val (third form))
           (has-doc (consp (cdddr form)))
           (doc (fourth form)))
       `(progn
          (col-comp::jit-mark-special ',sym)
          ,@(when has-val
              `((when (cl-user::%unboundp (cl-user::%sym-val ',sym))
                  (cl-user::%sym-set-val ',sym ,val))))
          ,@(when has-doc
              `((setf (documentation ',sym 'variable) ,doc)))
          ',sym))))
  (cl-user::%install-macro
   'defparameter
   (lambda (form env)
     (declare (ignore env))
     (when (or (< (length form) 3) (> (length form) 4))
       (error 'simple-program-error
              :format-control "DEFPARAMETER expects 2 or 3 arguments, got ~D"
              :format-arguments (list (length (cdr form)))))
     (let ((sym (second form))
           (val (third form))
           (has-doc (consp (cdddr form)))
           (doc (fourth form)))
       `(progn
          (col-comp::jit-mark-special ',sym)
          (cl-user::%sym-set-val ',sym ,val)
          ,@(when has-doc
              `((setf (documentation ',sym 'variable) ,doc)))
          ',sym))))
  (cl-user::%install-macro
   'defconstant
   (lambda (form env)
     (declare (ignore env))
     (when (or (< (length form) 3) (> (length form) 4))
       (error 'simple-program-error
              :format-control "DEFCONSTANT expects 2 or 3 arguments, got ~D"
              :format-arguments (list (length (cdr form)))))
     (let ((sym (second form))
           (val (third form))
           (has-doc (consp (cdddr form)))
           (doc (fourth form)))
       `(progn
          (col-comp::jit-defconstant-rt ',sym ,val)
          ,@(when has-doc
              `((setf (documentation ',sym 'variable) ,doc)))
          ',sym))))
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
