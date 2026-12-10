;;;; Come On Lisp — ANSI Control Flow, Binding, Destructuring & Generalized Reference (SETF) Macros

(in-package #:cl-user)

;;; ============================================================================
;;; Compile-Time & Runtime Macro Helper Functions
;;; ============================================================================

(defun %check-keyword-arguments (plist allowed name &optional allow-others)
  (let ((unknown nil) (unknown-p nil) (saw-allow nil))
    (do ((p plist (cddr p))) ((null p))
      (unless (and (consp p) (consp (cdr p))) (%key-odd-error name))
      (let ((key (car p)))
        (cond ((eq key :allow-other-keys)
               (unless saw-allow
                 (setq saw-allow t allow-others (or allow-others (cadr p)))))
              ((not (or allow-others unknown-p (member key allowed)))
               (setq unknown key unknown-p t)))))
    (when (and unknown-p (not allow-others)) (%key-unknown-error name unknown))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %split-decls (body &optional allow-doc)
    "Split BODY into (values decl-forms doc body-forms)."
    (let ((decls nil)
          (doc nil)
          (rest body))
      (tagbody
       lp
         (when (null rest) (go dn))
         (let ((x (car rest)))
           (cond
             ((and (consp x) (eq (car x) 'declare))
              (setq decls (cons x decls))
              (setq rest (cdr rest))
              (go lp))
             ((and allow-doc (null doc) (stringp x) (consp (cdr rest)))
              (setq doc x)
              (setq rest (cdr rest))
              (go lp))
             (t (go dn))))
       dn)
      (values (nreverse decls) doc rest)))

  (defun %destructuring-car (tail)
    (if (consp tail) (car tail) (error 'program-error)))

  (defun %destructuring-keywords (specs)
    (let ((names nil))
      (dolist (item specs (nreverse names))
        (when (member item '(&aux &allow-other-keys)) (return (nreverse names)))
        (let ((spec (if (consp item) (car item) item)))
          (push (if (consp spec) (car spec) (intern (symbol-name spec) "KEYWORD")) names)))))

  (defun %destructure-bindings (ll expr)
    "Compile a destructuring lambda list LL against EXPR into nested LET* bindings.
     Supports nested lists, dotted tails, &whole, &optional, &rest, &body, &key, &allow-other-keys, &aux."
    (cond
      ((null ll)
       (list `(,(gensym "DS-") (unless (null ,expr) (error 'program-error)))))
      ((symbolp ll) (list (list ll expr)))
      ((consp ll)
       (let ((g (gensym "DS-"))
             (bindings nil)
             (cur ll)
             (mode :req)
             (whole-var nil))
         (setq bindings (list (list g expr)))
         (when (and (consp cur) (eq (car cur) '&whole))
           (setq whole-var (car (cdr cur)))
           (setq bindings (append bindings (%destructure-bindings whole-var g)))
           (setq cur (cdr (cdr cur))))
         (let ((tail-var (gensym "DST-")))
           (setq bindings (append bindings (list (list tail-var g))))
           (tagbody
            lp
              (when (null cur) (go dn))
              (when (not (consp cur))
                ;; Dotted tail!
                (setq bindings (append bindings (list (list cur tail-var))))
                (go dn))
              (let ((item (car cur)))
                (cond
                  ((member item '(&optional &rest &body &key &allow-other-keys &aux))
                   (cond
                     ((eq item '&optional) (setq mode :opt))
                     ((or (eq item '&rest) (eq item '&body)) (setq mode :rest))
                     ((eq item '&key)
                      (setq mode :key)
                      (setq bindings
                            (append bindings
                                    (list (list (gensym "KEYS-")
                                                `(%check-keyword-arguments
                                                  ,tail-var ',(%destructuring-keywords (cdr cur))
                                                  'destructuring-bind
                                                  ,(not (null (member '&allow-other-keys (cdr cur))))))))))
                     ((eq item '&allow-other-keys) (setq mode :aok))
                     ((eq item '&aux)
                      (when (member mode '(:req :opt))
                        (setq bindings (append bindings (%destructure-bindings nil tail-var))))
                      (setq mode :aux)))
                   (setq cur (cdr cur))
                   (go lp))
                  ((eq mode :req)
                   (let ((elt-expr `(%destructuring-car ,tail-var)))
                     (setq bindings (append bindings (%destructure-bindings item elt-expr))))
                   (let ((nt (gensym "DST-")))
                     (setq bindings (append bindings (list (list nt `(cdr ,tail-var)))))
                     (setq tail-var nt))
                   (setq cur (cdr cur))
                   (go lp))
                  ((eq mode :opt)
                   (let* ((var (if (consp item) (car item) item))
                          (init (if (consp item) (car (cdr item)) nil))
                          (supp (if (and (consp item) (cdr (cdr item))) (car (cdr (cdr item))) nil))
                          (has-v (gensym "OPT-")))
                     (setq bindings (append bindings (list (list has-v `(consp ,tail-var)))))
                     (let ((val-expr `(if ,has-v (car ,tail-var) ,init)))
                       (setq bindings (append bindings (%destructure-bindings var val-expr))))
                     (when supp
                       (setq bindings (append bindings (list (list supp has-v)))))
                     (let ((nt (gensym "DST-")))
                       (setq bindings (append bindings (list (list nt `(if ,has-v (cdr ,tail-var) ,tail-var)))))
                       (setq tail-var nt)))
                   (setq cur (cdr cur))
                   (go lp))
                  ((eq mode :rest)
                   (setq bindings (append bindings (%destructure-bindings item tail-var)))
                   (setq mode :after-rest)
                   (setq cur (cdr cur))
                   (go lp))
                  ((eq mode :key)
                   (let* ((spec (if (consp item) (car item) item))
                          (init (if (consp item) (car (cdr item)) nil))
                          (supp (if (and (consp item) (cdr (cdr item))) (car (cdr (cdr item))) nil))
                          (var (if (consp spec) (car (cdr spec)) spec))
                          (kw (if (consp spec)
                                  (car spec)
                                  (intern (symbol-name var) "KEYWORD")))
                          (found-v (gensym "KF-"))
                          (cell-v (gensym "KC-")))
                     (if (and (null init) (null supp))
                         (setq bindings (append bindings (%destructure-bindings var `(getf ,tail-var ',kw))))
                         (progn
                           (setq bindings
                                 (append bindings
                                         (list (list cell-v `(nth-value 2 (get-properties ,tail-var '(,kw))))
                                               (list found-v `(not (null ,cell-v))))))
                           (setq bindings
                                 (append bindings
                                         (%destructure-bindings var `(if ,found-v (cadr ,cell-v) ,init))))
                           (when supp
                             (setq bindings (append bindings (list (list supp found-v))))))))
                   (setq cur (cdr cur))
                   (go lp))
                  ((eq mode :aux)
                   (let ((var (if (consp item) (car item) item))
                         (init (if (consp item) (car (cdr item)) nil)))
                     (setq bindings (append bindings (list (list var init)))))
                   (setq cur (cdr cur))
                   (go lp))
                  (t
                   (setq cur (cdr cur))
                   (go lp))))
             dn)
           (when (and (null cur) (member mode '(:req :opt)))
             (setq bindings (append bindings (%destructure-bindings nil tail-var)))))
         bindings))
      (t nil)))

  ;; Compile-time & runtime SETF expander table
  (defvar *col-setf-expanders* (make-hash-table :test 'eq))

  (defun %register-setf-expander (sym fn)
    (setf (gethash sym *col-setf-expanders*) fn)
    sym)

  (defun %col-setf-macroexpand-1 (form env)
    (cond ((and (simple-vector-p env) (fboundp '%interp-macroexpand-1))
           (%interp-macroexpand-1 form env))
          ((fboundp '%symbol-macro-expansion) (macroexpand-1 form env))
          (t (values form nil))))

  (defun %col-get-setf-expansion (place &optional env)
    (cond
      ((symbolp place)
       (multiple-value-bind (exp expanded) (%col-setf-macroexpand-1 place env)
         (if expanded
             (%col-get-setf-expansion exp env)
             (let ((sv (gensym "NEW-")))
               (values nil nil (list sv) `(setq ,place ,sv) place)))))
      ((consp place)
       (let* ((op (car place))
              (args (cdr place))
              (exp (gethash op *col-setf-expanders*)))
         (if exp
             (funcall exp place env)
             (cond
               ((eq op 'the)
                (let ((typespec (first args))
                      (subplace (second args)))
                  (multiple-value-bind (vs vals svs wr rd) (%col-get-setf-expansion subplace env)
                    (let ((nsv (gensym "THEV-")))
                      (values vs vals (list nsv)
                              `(let ((,(car svs) (the ,typespec ,nsv))) ,wr)
                              `(the ,typespec ,rd))))))
               ((eq op 'apply)
                (let* ((fn-form (first args))
                       (fn-name (cond
                                  ((and (consp fn-form) (member (car fn-form) '(function quote)))
                                   (second fn-form))
                                  (t (error "Invalid (SETF (APPLY ...)): ~S" place))))
                       (app-args (cdr args))
                       (tmps (mapcar (lambda (a) (declare (ignore a)) (gensym "AT-")) app-args))
                       (sv (gensym "AV-")))
                  (values tmps app-args (list sv)
                          `(apply #'(setf ,fn-name) ,sv ,@tmps)
                          `(apply #',fn-name ,@tmps))))
               ((eq op 'values)
                (let ((all-vars nil) (all-vals nil) (all-stores nil)
                      (writers nil) (readers nil) (returned nil))
                  (dolist (sub args)
                    (multiple-value-bind (vs vals svs wr rd) (%col-get-setf-expansion sub env)
                      (setq all-vars (append all-vars vs (cdr svs))
                            all-vals (append all-vals vals (mapcar (constantly nil) (cdr svs)))
                            all-stores (append all-stores (list (or (car svs) (gensym "VAL-"))))
                            writers (append writers (list wr))
                            readers (append readers (list rd)))
                      (push (car svs) returned)))
                  (values all-vars all-vals all-stores
                          `(progn ,@writers (values ,@(nreverse returned)))
                          `(values ,@readers))))
               ((eq op 'mask-field)
                (let ((bs-tmp (gensym "BS-"))
                      (sv (gensym "MV-")))
                  (multiple-value-bind (vs vals svs wr rd) (%col-get-setf-expansion (second args) env)
                    (values (cons bs-tmp vs)
                            (cons (first args) vals)
                            (list sv)
                            `(let ((,(car svs) (deposit-field ,sv ,bs-tmp ,rd))) ,wr ,sv)
                            `(mask-field ,bs-tmp ,rd)))))
               ((member op '(car cdr aref))
                (let ((tmps (mapcar (lambda (a) (declare (ignore a)) (gensym "T-")) args))
                      (sv (gensym "V-")))
                  (cond
                    ((eq op 'car)
                     (values tmps args (list sv) `(progn (rplaca ,(car tmps) ,sv) ,sv) `(car ,(car tmps))))
                    ((eq op 'cdr)
                     (values tmps args (list sv) `(progn (rplacd ,(car tmps) ,sv) ,sv) `(cdr ,(car tmps))))
                    ((and (eq op 'aref) (= (length args) 2))
                     (values tmps args (list sv) `(%aset ,(car tmps) ,(car (cdr tmps)) ,sv) `(aref ,@tmps)))
                    ((and (eq op 'aref) (= (length args) 3))
                     (values tmps args (list sv) `(col::%aset2 ,@tmps ,sv) `(aref ,@tmps)))
                    (t
                     (values tmps args (list sv)
                             `(funcall #'(setf ,op) ,sv ,@tmps)
                             `(,op ,@tmps))))))
               (t
                ;; Macroexpand place if it is a macro!
                (multiple-value-bind (mexp expanded) (%col-setf-macroexpand-1 place env)
                  (if expanded
                      (%col-get-setf-expansion mexp env)
                      (let ((tmps (mapcar (lambda (a) (declare (ignore a)) (gensym "T-")) args))
                            (sv (gensym "V-")))
                        (values tmps args (list sv)
                                `(funcall #'(setf ,op) ,sv ,@tmps)
                                `(,op ,@tmps))))))))))
      (t (error "Invalid SETF place: ~S" place)))))

(defmacro define-symbol-macro (symbol expansion)
  `(eval-when (:compile-toplevel :load-toplevel :execute)
     (%install-symbol-macro ',symbol ',expansion)
     ',symbol))

(defmacro define-compiler-macro (name lambda-list &body body)
  (let ((form-v (gensym "CM-FORM-"))
        (env-v (gensym "CM-ENV-"))
        (whole-var nil)
        (env-var nil)
        (clean-ll nil)
        (p lambda-list))
    (when (and (consp p) (eq (car p) '&whole))
      (setq whole-var (cadr p) p (cddr p)))
    (tagbody
     lp
       (when (null p) (go dn))
       (cond
         ((not (consp p))
          (setq clean-ll (nconc (nreverse clean-ll) p))
          (go dn2))
         ((eq (car p) '&environment)
          (setq env-var (cadr p) p (cddr p))
          (go lp))
         (t
          (push (car p) clean-ll)
          (setq p (cdr p))
          (go lp)))
     dn
       (setq clean-ll (nreverse clean-ll))
     dn2)
    (let ((args-expr `(if (and (consp ,form-v) (eq (car ,form-v) 'funcall))
                          (cddr ,form-v)
                          (cdr ,form-v))))
      (multiple-value-bind (decls doc forms) (%split-decls body t)
        (declare (ignore doc))
        `(eval-when (:compile-toplevel :load-toplevel :execute)
           (setf (compiler-macro-function ',name)
                 (lambda (,form-v ,env-v)
                   ,@(unless env-var `((declare (ignore ,env-v))))
                   (let (,@(when whole-var `((,whole-var ,form-v)))
                         ,@(when env-var `((,env-var ,env-v))))
                     (destructuring-bind ,clean-ll ,args-expr
                       ,@decls
                       (block ,(if (consp name) (cadr name) name)
                         ,@forms)))))
           ',name)))))

;;; ============================================================================
;;; Core Control & Binding Macros
;;; ============================================================================

(defmacro lambda (ll &body body)
  `#'(lambda ,ll ,@body))

(defmacro when (test &body forms)
  `(if ,test (progn ,@forms) nil))

(defmacro unless (test &body forms)
  `(if ,test nil (progn ,@forms)))

(defmacro and (&rest forms)
  (cond
    ((null forms) t)
    ((null (cdr forms)) (car forms))
    (t `(if ,(car forms) (and ,@(cdr forms)) nil))))

(defmacro or (&rest forms)
  (cond
    ((null forms) nil)
    ((null (cdr forms)) (car forms))
    (t (let ((g (gensym "OR-")))
         `(let ((,g ,(car forms)))
            (if ,g ,g (or ,@(cdr forms))))))))

(defmacro cond (&rest clauses)
  (if (null clauses)
      nil
      (let ((c (car clauses))
            (rest (cdr clauses)))
        (cond
          ((null (cdr c))
           (let ((g (gensym "COND-")))
             `(let ((,g ,(car c)))
                (if ,g ,g (cond ,@rest)))))
          ((eq (car c) t) `(progn ,@(cdr c)))
          (t `(if ,(car c) (progn ,@(cdr c)) (cond ,@rest)))))))

(defmacro prog1 (first-form &body body)
  (let ((g (gensym "PROG1-")))
    `(let ((,g ,first-form))
       ,@body
       (values ,g))))

(defmacro prog2 (first-form second-form &body body)
  `(progn ,first-form (prog1 ,second-form ,@body)))

(defmacro return (&optional result)
  `(return-from nil ,result))

(defmacro multiple-value-bind (vars vals-form &body body)
  ;; Note: frontend compiles multiple-value-bind directly as a fast special form;
  ;; this macro is also present for macroexpanders/introspection if called.
  `(multiple-value-call (lambda (&optional ,@vars &rest %mv-extra)
                          (declare (ignore %mv-extra))
                          ,@body)
     ,vals-form))

(defmacro multiple-value-list (form)
  `(multiple-value-call #'list ,form))

(defmacro multiple-value-setq (vars form)
  (if vars
      `(values (setf (values ,@vars) ,form))
      `(values ,form)))

(defmacro nth-value (n form)
  (if (and (integerp n) (<= 0 n 7))
      (let* ((vars (loop repeat (1+ n) collect (gensym)))
             (result (car (last vars))))
        `(locally
             (multiple-value-bind ,vars ,form
               (declare (ignore ,@(butlast vars)))
               (values ,result))))
      `(nth ,n (multiple-value-list ,form))))

(defmacro destructuring-bind (lambda-list expr &body body)
  (multiple-value-bind (decls doc forms) (%split-decls body nil)
    (declare (ignore doc))
    `(let* ,(%destructure-bindings lambda-list expr)
       ,@decls
       ,@forms)))

;;; ============================================================================
;;; CASE, ECASE, CCASE, TYPECASE, ETYPECASE, CTYPECASE
;;; ============================================================================

(defmacro case (keyform &rest clauses)
  (labels ((eq-key-p (k)
             (or (symbolp k)
                 (characterp k)
                 (and (integerp k)
                      (<= -4611686018427387904 k 4611686018427387903))))
           (insert-bucket (code pair buckets)
             (cond
               ((null buckets) (list (list code pair)))
               ((= code (caar buckets))
                (cons (cons code (cons pair (cdar buckets))) (cdr buckets)))
               ((< code (caar buckets))
                (cons (list code pair) buckets))
               (t
                (cons (car buckets) (insert-bucket code pair (cdr buckets))))))
           (build-eq-chain (kv pairs def-tag)
             (if (null pairs)
                 `(go ,def-tag)
                 `(if (eq ,kv ',(caar pairs))
                      (go ,(cdar pairs))
                      ,(build-eq-chain kv (cdr pairs) def-tag))))
           (build-int-tree (val-var buckets len leaf-fn)
             (if (<= len 1)
                 (funcall leaf-fn (nreverse (cdar buckets)))
                 (let* ((mid (ash len -1))
                        (left nil)
                        (cur buckets))
                   (dotimes (i mid)
                     (push (car cur) left)
                     (setq cur (cdr cur)))
                   (setq left (nreverse left))
                   (let ((pivot (caar cur)))
                     `(if (< ,val-var ,pivot)
                          ,(build-int-tree val-var left mid leaf-fn)
                          ,(build-int-tree val-var cur (- len mid) leaf-fn))))))
           (split-by-char (kv nm-var pairs pos def-tag)
             (let ((cb nil))
               (dolist (p pairs)
                 (setq cb (insert-bucket (char-code (char (symbol-name (car p)) pos)) p cb)))
               (if (<= (length cb) 1)
                   (build-eq-chain kv pairs def-tag)
                   (let ((cv (gensym "CC-")))
                     `(let ((,cv (char-code (schar ,nm-var ,pos))))
                        ,(build-int-tree cv cb (length cb)
                                         (lambda (leaf-pairs)
                                           (build-eq-chain kv leaf-pairs def-tag))))))))
           (split-fixed-len (kv nm-var len-expr slen pairs def-tag)
             (if (or (<= (length pairs) 3) (<= slen 1))
                 (build-eq-chain kv pairs def-tag)
                 ;; Pick char position (1 .. slen-1) with most distinct byte values
                 (let ((best-pos 1)
                       (best-cnt 1))
                   (let ((pos 1))
                     (loop while (< pos slen) do
                       (let ((cb nil))
                         (dolist (p pairs)
                           (setq cb (insert-bucket (char-code (char (symbol-name (car p)) pos)) p cb)))
                         (let ((cnt (length cb)))
                           (when (> cnt best-cnt)
                             (setq best-cnt cnt best-pos pos))))
                       (setq pos (+ pos 1))))
                   (if (<= best-cnt 1)
                       (build-eq-chain kv pairs def-tag)
                       `(if (= ,len-expr ,slen)
                            ,(split-by-char kv nm-var pairs best-pos def-tag)
                            (go ,def-tag))))))
           (build-bucket-leaf (kv nm-var pairs def-tag)
             (if (<= (length pairs) 4)
                 (build-eq-chain kv pairs def-tag)
                 ;; Split large 1st-char bucket by symbol-name length, then best char pos
                 (let ((lb nil))
                   (dolist (p pairs)
                     (setq lb (insert-bucket (length (symbol-name (car p))) p lb)))
                   (if (<= (length lb) 1)
                       (split-fixed-len kv nm-var `(length ,nm-var) (caar lb) pairs def-tag)
                       (let ((lv (gensym "LEN-")))
                         `(let ((,lv (length ,nm-var)))
                            ,(build-int-tree lv lb (length lb)
                                             (lambda (lpairs)
                                               (let ((slen (length (symbol-name (caar lpairs)))))
                                                 (split-fixed-len kv nm-var lv slen lpairs def-tag))))))))))
           (build-tree (kv nm-var cc buckets len def-tag)
             (build-int-tree cc buckets len
                             (lambda (pairs)
                               (build-bucket-leaf kv nm-var pairs def-tag)))))
    (let ((kv (gensym "KEY-"))
          (all-sym t)
          (nkeys 0)
          (seen nil)
          (arms nil)
          (def-body nil)
          (empty-keys nil)
          (buckets nil))
      ;; Analyze clauses for large all-symbol dispatch eligibility
      (dolist (clause clauses)
        (let ((keys (car clause))
              (body (cdr clause)))
          (cond
            ((or (eq keys t) (eq keys 'otherwise))
             (setq def-body body)
             (return))
            ((null keys) nil)
            (t
             (let ((klist (if (consp keys) keys (list keys)))
                   (tag (gensym "CASE-ARM-"))
                   (added nil))
               (dolist (k klist)
                 (if (not (symbolp k))
                     (setq all-sym nil)
                     (unless (member k seen :test #'eq)
                       (push k seen)
                       (setq nkeys (+ nkeys 1)
                             added t)
                       (let ((nm (symbol-name k)))
                         (if (= (length nm) 0)
                             (push (cons k tag) empty-keys)
                             (setq buckets (insert-bucket (char-code (char nm 0))
                                                          (cons k tag) buckets)))))))
               (when added
                 (push (cons tag body) arms)))))))
      (if (and all-sym (>= nkeys 12) buckets)
          (let* ((exit-blk (gensym "CASE-BLK-"))
                 (def-tag (gensym "CASE-DEF-"))
                 (nm-var (gensym "SYM-NM-"))
                 (cc-var (gensym "SYM-CC-"))
                 (nb (length buckets))
                 (tree (build-tree kv nm-var cc-var buckets nb def-tag))
                 (arm-forms nil))
            (dolist (arm (nreverse arms))
              (push (car arm) arm-forms)
              (push `(return-from ,exit-blk (progn ,@(cdr arm))) arm-forms))
            `(block ,exit-blk
               (let ((,kv ,keyform))
                 (tagbody
                   (if (symbolp ,kv)
                       (let ((,nm-var (symbol-name ,kv)))
                         (if (> (length ,nm-var) 0)
                             (let ((,cc-var (char-code (schar ,nm-var 0))))
                               ,tree)
                             ,(build-eq-chain kv empty-keys def-tag)))
                       (go ,def-tag))
                   ,@(nreverse arm-forms)
                   ,def-tag (return-from ,exit-blk (progn ,@def-body))))))
          `(let ((,kv ,keyform))
             (cond
               ,@(mapcar
                  (lambda (clause)
                    (let ((keys (car clause))
                          (body (or (cdr clause) '(nil))))
                      (cond
                        ((or (eq keys t) (eq keys 'otherwise))
                         `(t ,@body))
                        ((consp keys)
                         (if (null (cdr keys))
                             (let ((k (car keys)))
                               `((,(if (eq-key-p k) 'eq 'eql) ,kv ',k) ,@body))
                             `((or ,@(mapcar (lambda (k)
                                               `(,(if (eq-key-p k) 'eq 'eql) ,kv ',k))
                                             keys))
                               ,@body)))
                        ((null keys)
                         `(nil ,@body))
                        (t `((,(if (eq-key-p keys) 'eq 'eql) ,kv ',keys) ,@body)))))
                  clauses)))))))

(defmacro ecase (keyform &rest clauses)
  (let* ((kv (gensym "EKEY-"))
         (all-keys nil)
         (cond-clauses
           (mapcar (lambda (clause)
                     (let ((keys (car clause))
                           (body (or (cdr clause) '(nil))))
                       (cond
                         ((null keys)
                          `(nil ,@body))
                         ((consp keys)
                          (dolist (k keys) (push k all-keys))
                          `((or ,@(mapcar (lambda (k) `(eql ,kv ',k)) keys)) ,@body))
                         (t
                          (push keys all-keys)
                          `((eql ,kv ',keys) ,@body)))))
                   clauses))
         (exp-type `(member ,@(nreverse all-keys))))
    `(let ((,kv ,keyform))
       (cond
         ,@cond-clauses
         (t (error 'type-error :datum ,kv :expected-type ',exp-type))))))

(defmacro ccase (keyplace &rest clauses)
  (let* ((kv (gensym "CKEY-"))
         (lp (gensym "CCLP-"))
         (blk (gensym "CCBLK-"))
         (nv (gensym "CNV-"))
         (all-keys nil)
         (cond-clauses
           (mapcar (lambda (clause)
                     (let ((keys (car clause))
                           (body (or (cdr clause) '(nil))))
                       (cond
                         ((null keys)
                          `(nil (return-from ,blk (progn ,@body))))
                         ((consp keys)
                          (dolist (k keys) (push k all-keys))
                          `((or ,@(mapcar (lambda (k) `(eql ,kv ',k)) keys))
                            (return-from ,blk (progn ,@body))))
                         (t
                          (push keys all-keys)
                          `((eql ,kv ',keys)
                            (return-from ,blk (progn ,@body)))))))
                   clauses))
         (exp-type `(member ,@(nreverse all-keys))))
    `(block ,blk
       (tagbody
        ,lp
          (let ((,kv ,keyplace))
            (cond
              ,@cond-clauses
              (t (restart-case
                     (error 'type-error :datum ,kv :expected-type ',exp-type)
                   (store-value (,nv)
                     :interactive (lambda () (list (eval (read))))
                     (setf ,keyplace ,nv))))))
          (go ,lp)))))

(defmacro typecase (keyform &rest clauses)
  (let* ((kv (gensym "TKEY-"))
         (single (every (lambda (clause)
                          (let ((result (car (last (cdr clause)))))
                            (or (and (atom result) (or (not (symbolp result)) (member result '(nil t)) (keywordp result)))
                                (and (consp result) (eq (car result) 'quote)))))
                        clauses))
         (dispatch
           `(cond
              ,@(loop for (tp . body) in clauses collect
                      (list (if (member tp '(t otherwise)) t `(typep ,kv ',tp))
                            (if single `(progn ,@body) `(multiple-value-list (progn ,@body)))))
              (t ,(unless single ''(nil))))))
    `(let ((,kv ,keyform)) ,(if single dispatch `(values-list ,dispatch)))))

(defmacro etypecase (keyform &rest clauses)
  (let* ((kv (gensym "ETKEY-"))
         (types (mapcar #'car clauses)))
    `(let ((,kv ,keyform))
       (values-list
        (cond
          ,@(mapcar
             (lambda (clause)
               (let ((tp (car clause))
                     (body (or (cdr clause) '(nil))))
                 `((typep ,kv ',tp) (multiple-value-list (progn ,@body)))))
             clauses)
          (t (error 'type-error :datum ,kv :expected-type '(or ,@types))))))))

(defmacro ctypecase (keyplace &rest clauses)
  (let* ((kv (gensym "CTKEY-"))
         (lp (gensym "CTLP-"))
         (blk (gensym "CTBLK-"))
         (nv (gensym "CTNV-"))
         (types (mapcar #'car clauses)))
    `(block ,blk
       (tagbody
        ,lp
          (let ((,kv ,keyplace))
            (cond
              ,@(mapcar
                 (lambda (clause)
                   (let ((tp (car clause))
                         (body (or (cdr clause) '(nil))))
                     `((typep ,kv ',tp) (return-from ,blk (progn ,@body)))))
                 clauses)
              (t (restart-case
                     (error 'type-error :datum ,kv :expected-type '(or ,@types))
                   (store-value (,nv)
                     :interactive (lambda () (list (eval (read))))
                     (setf ,keyplace ,nv))))))
          (go ,lp)))))

;;; ============================================================================
;;; Iteration Macros: DO, DO*, DOTIMES, DOLIST, PROG, PROG*
;;; ============================================================================

(defmacro dotimes ((var count &optional result) &body body)
  (multiple-value-bind (decls doc forms) (%split-decls body nil)
    (declare (ignore doc))
    (let ((limit (gensym "LIM-"))
          (lp (gensym "DT-"))
          (dn (gensym "DN-")))
      `(block nil
         (let ((,limit ,count)
               (,var 0))
           (declare (type fixnum ,var))
           ,@decls
           (tagbody
             ,lp
             (when (>= ,var ,limit) (go ,dn))
             ,@forms
             (setq ,var (+ ,var 1))
             (go ,lp)
             ,dn)
           ,result)))))

(defmacro dolist ((var list-form &optional result) &body body)
  (multiple-value-bind (decls doc forms) (%split-decls body nil)
    (declare (ignore doc))
    (let ((cur (gensym "CUR-"))
          (lp (gensym "DL-"))
          (dn (gensym "DN-")))
      `(block nil
         (let ((,cur ,list-form)
               (,var nil))
           ,@decls
           (tagbody
             ,lp
             (when (null ,cur) (go ,dn))
             (setq ,var (car ,cur))
             ,@forms
             (setq ,cur (cdr ,cur))
             (go ,lp)
             ,dn)
           (setq ,var nil)
           ,result)))))

(defmacro do (var-specs (end-test &rest result-forms) &body body)
  (let ((lp (gensym "DO-"))
        (inits nil)
        (step-vars nil)
        (step-forms nil))
    (dolist (vs var-specs)
      (if (symbolp vs)
          (setq inits (cons (list vs nil) inits))
          (progn
            (setq inits (cons (list (car vs) (car (cdr vs))) inits))
            (when (cdr (cdr vs))
              (setq step-vars (cons (car vs) step-vars))
              (setq step-forms (cons (car (cdr (cdr vs))) step-forms))))))
    (setq inits (nreverse inits)
          step-vars (nreverse step-vars)
          step-forms (nreverse step-forms))
    (multiple-value-bind (decls doc forms) (%split-decls body nil)
      (declare (ignore doc))
      (let ((step-code
              (cond
                ((null step-vars) nil)
                ((null (cdr step-vars))
                 `((setq ,(car step-vars) ,(car step-forms))))
                (t
                 (let ((tmps (mapcar (lambda (v) (declare (ignore v)) (gensym "S-")) step-vars)))
                   `((let ,(mapcar #'list tmps step-forms)
                       (setq ,@(let ((pairs nil))
                                 (do ((vs step-vars (cdr vs))
                                      (ts tmps (cdr ts)))
                                     ((null vs) (nreverse pairs))
                                   (push (car vs) pairs)
                                   (push (car ts) pairs)))))))))))
        `(block nil
           (let ,inits
             ,@decls
             (tagbody
               ,lp
               (when ,end-test (return-from nil (progn ,@result-forms)))
               ,@forms
               ,@step-code
               (go ,lp))))))))

(defmacro do* (var-specs (end-test &rest result-forms) &body body)
  (let ((lp (gensym "DO*-"))
        (inits nil)
        (steps nil))
    (dolist (vs var-specs)
      (if (symbolp vs)
          (setq inits (cons (list vs nil) inits))
          (progn
            (setq inits (cons (list (car vs) (car (cdr vs))) inits))
            (when (cdr (cdr vs))
              (setq steps (cons `(setq ,(car vs) ,(car (cdr (cdr vs)))) steps))))))
    (multiple-value-bind (decls doc forms) (%split-decls body nil)
      (declare (ignore doc))
      `(block nil
         (let* ,(nreverse inits)
           ,@decls
           (tagbody
             ,lp
             (when ,end-test (return-from nil (progn ,@result-forms)))
             ,@forms
             ,@(nreverse steps)
             (go ,lp)))))))

(defmacro prog (vars &body body)
  (multiple-value-bind (decls doc forms) (%split-decls body nil)
    (declare (ignore doc))
    `(block nil
       (let ,vars
         ,@decls
         (tagbody ,@forms)))))

(defmacro prog* (vars &body body)
  (multiple-value-bind (decls doc forms) (%split-decls body nil)
    (declare (ignore doc))
    `(block nil
       (let* ,vars
         ,@decls
         (tagbody ,@forms)))))

(defmacro psetq (&rest pairs)
  `(psetf ,@pairs))

;;; ============================================================================
;;; Generalized Reference: SETF, DEFINE-SETF-EXPANDER, DEFSETF, Modify Macros
;;; ============================================================================

(defun get-setf-expansion (place &optional env)
  (%col-get-setf-expansion place env))

(defmacro define-setf-expander (access-fn ll &body body)
  (let ((form-v (gensym "FORM-"))
        (env-v (gensym "ENV-"))
        (user-env nil)
        (clean-ll nil))
    (let ((p ll))
      (tagbody
       lp
         (when (null p) (go dn))
         (if (and (consp p) (eq (car p) '&environment))
             (progn (setq user-env (car (cdr p)))
                    (setq p (cdr (cdr p))))
             (progn (push (car p) clean-ll)
                    (setq p (cdr p))))
         (go lp)
       dn))
    (setq clean-ll (nreverse clean-ll))
    (multiple-value-bind (decls doc forms) (%split-decls body)
      (declare (ignore doc))
      `(eval-when (:compile-toplevel :load-toplevel :execute)
         (%register-setf-expander
          ',access-fn
          (lambda (,form-v ,env-v)
            ,@(unless user-env `((declare (ignore ,env-v))))
            (let (,@(when user-env `((,user-env ,env-v))))
              (destructuring-bind ,clean-ll (cdr ,form-v)
                ,@decls
                (block ,access-fn ,@forms)))))
         ',access-fn))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %defsetf-parameters (lambda-list)
    (let ((mode :required) (bindings nil) (params nil))
      (labels ((parameter (name)
                 (unless (and (symbolp name) (not (constantp name))
                              (not (member name lambda-list-keywords)))
                   (error 'program-error))
                 (let ((temp (gensym "DS-")))
                   (push (list name temp) bindings)
                   temp)))
        (dolist (spec lambda-list)
          (push
           (cond
             ((eq spec '&optional) (setq mode :optional) spec)
             ((eq spec '&key) (setq mode :key) spec)
             ((eq spec '&rest) (setq mode :rest) spec)
             ((and (eq mode :key) (eq spec '&allow-other-keys)) spec)
             ((member mode '(:optional :key))
              (let* ((head (if (consp spec) (first spec) spec))
                     (name (if (and (eq mode :key) (consp head)) (second head) head))
                     (key (when (eq mode :key)
                            (if (consp head) (first head) (intern (symbol-name name) "KEYWORD"))))
                     (init (when (consp spec) (second spec)))
                     (supplied (when (consp spec) (third spec)))
                     (aliases bindings)
                     (temp (parameter name)))
                (when (and (consp spec) (cdddr spec)) (error 'program-error))
                `(,(if key (list key temp) temp)
                  ,(if (and init aliases) `(symbol-macrolet ,aliases ,init) init)
                  ,@(when supplied (list (parameter supplied))))))
             ((member mode '(:required :rest))
              (when (eq mode :rest) (setq mode :after-rest))
              (parameter spec))
             (t (error 'program-error)))
           params)))
      (values (nreverse params) (nreverse bindings)))))

(defmacro defsetf (access-fn &rest rest)
  (if (and (car rest) (symbolp (car rest)))
      ;; Short form: (defsetf access-fn update-fn [doc])
      (let ((update-fn (car rest)))
        `(define-setf-expander ,access-fn (&rest args)
           (let ((tmps (mapcar (lambda (a) (declare (ignore a)) (gensym "DS-")) args))
                 (sv (gensym "VAL-")))
             (values tmps args (list sv)
                     (cons ',update-fn (append tmps (list sv)))
                     (cons ',access-fn tmps)))))
      ;; Long form: (defsetf access-fn ll (store-vars...) . body)
      (let ((ll (car rest))
            (store-vars (car (cdr rest)))
            (body (cdr (cdr rest)))
            (user-env nil)
            (clean-ll nil))
        (let ((p ll))
          (tagbody
           lp
             (when (null p) (go dn))
             (if (and (consp p) (eq (car p) '&environment))
                 (progn (setq user-env (car (cdr p)))
                        (setq p (cdr (cdr p))))
                 (progn (push (car p) clean-ll)
                        (setq p (cdr p))))
             (go lp)
           dn))
        (setq clean-ll (nreverse clean-ll))
        (multiple-value-bind (params bindings) (%defsetf-parameters clean-ll)
          (multiple-value-bind (decls doc forms) (%split-decls body)
            (declare (ignore doc))
            (let ((body `(destructuring-bind ,store-vars svs
                           ,@decls (block ,access-fn ,@forms))))
              `(define-setf-expander ,access-fn (&rest args ,@(when user-env `(&environment ,user-env)))
                 (let ((tmps (mapcar (lambda (a) (declare (ignore a)) (gensym "DS-")) args))
                       (svs (mapcar (lambda (s) (declare (ignore s)) (gensym "VAL-")) ',store-vars)))
                   (values tmps args svs
                           ,(if (member '&key clean-ll)
                                ;; Key names are values of the place subforms.
                                (let ((vars (mapcar (lambda (pair) `(,(first pair) ',(second pair)))
                                                    bindings)))
                                  `(cons (list 'lambda ',params (let ,vars ,body)) tmps))
                                `(destructuring-bind ,clean-ll tmps ,body))
                           (cons ',access-fn tmps))))))))))

(defmacro setf (&rest pairs &environment env)
  (cond
    ((null pairs) nil)
    ((cdr (cdr pairs))
     `(progn
        ,@(let ((forms nil))
            (do ((p pairs (cdr (cdr p))))
                ((null p) (nreverse forms))
              (push `(setf ,(car p) ,(car (cdr p))) forms)))))
    (t
     (let ((place (car pairs))
           (val (car (cdr pairs))))
       (cond
         ((symbolp place) `(setq ,place ,val))
         ;; Fast direct path for common places (keeps SSA IR clean!)
         ((and (consp place) (eq (car place) 'aref) (= (length (cdr place)) 2))
          `(%aset ,(car (cdr place)) ,(car (cdr (cdr place))) ,val))
         ((and (consp place) (eq (car place) 'car))
          (let ((gc (gensym "C-")) (gv (gensym "V-")))
            `(let ((,gc ,(car (cdr place))) (,gv ,val)) (rplaca ,gc ,gv) ,gv)))
         ((and (consp place) (eq (car place) 'cdr))
          (let ((gc (gensym "C-")) (gv (gensym "V-")))
            `(let ((,gc ,(car (cdr place))) (,gv ,val)) (rplacd ,gc ,gv) ,gv)))
         (t
          (multiple-value-bind (vars vals store-vars writer reader)
              (%col-get-setf-expansion place env)
            (declare (ignore reader))
            (if (= (length store-vars) 1)
                `(let* ,(append (mapcar #'list vars vals)
                                (list (list (car store-vars) val)))
                   ,writer)
                `(let* ,(mapcar #'list vars vals)
                   (multiple-value-bind ,store-vars ,val
                     ,writer))))))))))

(defmacro psetf (&rest pairs &environment env)
  (labels ((expand (remaining writers)
             (if remaining
                 (multiple-value-bind (vars vals stores writer reader)
                     (%col-get-setf-expansion (car remaining) env)
                   (declare (ignore reader))
                   `(let* ,(mapcar #'list vars vals)
                      (multiple-value-bind ,stores ,(second remaining)
                        ,(expand (cddr remaining) (cons writer writers)))))
                 `(progn ,@(reverse writers) nil))))
    (expand pairs nil)))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %expand-inc-dec (op place delta env)
    (multiple-value-bind (vars vals stores writer reader) (%col-get-setf-expansion place env)
      (let ((d (gensym "DELTA-")))
        (if (and (<= 2 (length vars) 3)
                 (equal reader `(gethash ,@vars))
                 (equal writer `(funcall #'(setf gethash) ,(car stores) ,@vars)))
            `(let* (,@(mapcar #'list vars vals) (,d ,delta))
               (if (typep ,(first vars) 'fixnum)
                   (let ((,(car stores) (,op ,reader ,d))) ,writer)
                   (col::%ht-inc-dec ,(first vars) ,(second vars) ,(third vars) ,d ,(eq op '-))))
            `(let* (,@(mapcar #'list vars vals) (,d ,delta) (,(car stores) (,op ,reader ,d)) ,@(cdr stores))
               ,writer))))))

(defmacro incf (place &optional (delta 1) &environment env)
  (%expand-inc-dec '+ place delta env))

(defmacro decf (place &optional (delta 1) &environment env)
  (%expand-inc-dec '- place delta env))

(defmacro push (item place &environment env)
  (let ((ig (gensym "ITEM-")))
    (multiple-value-bind (vars vals store-vars writer reader) (%col-get-setf-expansion place env)
      (let ((bindings (cons (list ig item) (mapcar #'list vars vals))))
        (if (and (= (length vars) 2)
                 (equal reader `(gethash ,@vars))
                 (equal writer `(funcall #'(setf gethash) ,(car store-vars) ,@vars)))
            `(let* ,bindings
               (funcall #'(setf gethash) (cons ,ig ,reader) ,@vars))
            `(let* (,@bindings (,(car store-vars) (cons ,ig ,reader)) ,@(cdr store-vars))
               ,writer))))))

(defmacro pop (place &environment env)
  (multiple-value-bind (vars vals stores writer reader) (%col-get-setf-expansion place env)
    (let ((old (gensym "LIST-")) (item (gensym "ITEM-")))
      `(let* (,@(mapcar #'list vars vals) (,old ,reader) (,item (car ,old))
              (,(car stores) (cdr ,old)) ,@(cdr stores))
         ,writer
         ,item))))

(defmacro pushnew (item place &rest keys &environment env)
  (multiple-value-bind (vars vals stores writer reader) (%col-get-setf-expansion place env)
    (let ((ig (gensym "ITEM-")))
      `(let* ((,ig ,item) ,@(mapcar #'list vars vals)
              (,(car stores) (adjoin ,ig ,reader ,@keys)) ,@(cdr stores))
         ,writer))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %expand-shift-places (places env rotate-p new-value)
    (let ((bindings nil)
          (read-bindings nil)
          (stores nil)
          (readers nil)
          (writers nil))
      (dolist (place places)
        (multiple-value-bind (vars vals store-vars writer reader)
            (%col-get-setf-expansion place env)
          (let ((old (gensym "OLD-")))
            (setq bindings (append bindings (mapcar #'list vars vals)))
            (push (list old reader) read-bindings)
            (push old readers)
            (push store-vars stores)
            (push writer writers))))
      (let* ((first-reader (car (last readers)))
             (sources (cons (if rotate-p first-reader `(multiple-value-list ,new-value))
                            (butlast readers)))
             (body `(progn ,@(nreverse writers)
                           ,(unless rotate-p `(values-list ,first-reader)))))
        (when (and rotate-p (every (lambda (s) (and s (null (cdr s)))) stores))
          (return-from %expand-shift-places
            `(let* ,(append bindings (reverse read-bindings)
                            (mapcar (lambda (vars src) (list (car vars) src)) stores sources))
               ,body)))
        (do ((vars stores (cdr vars))
             (src sources (cdr src)))
            ((null vars))
          (setq body `(multiple-value-bind ,(car vars) (values-list ,(car src))
                         ,body)))
        `(let* ,(append bindings
                        (mapcar (lambda (binding)
                                  `(,(first binding) (multiple-value-list ,(second binding))))
                                (nreverse read-bindings)))
           ,body)))))

(defmacro shiftf (&rest args &environment env)
  (%expand-shift-places (butlast args) env nil (car (last args))))

(defmacro rotatef (&rest places &environment env)
  (when places
    (%expand-shift-places places env t nil)))

(defmacro remf (place indicator &environment env)
  (multiple-value-bind (vars vals store-vars writer reader)
      (%col-get-setf-expansion place env)
    (let ((ig (gensym "IND-"))
          (rm (gensym "REM-")))
      `(let* ,(append (mapcar #'list vars vals)
                      (list (list ig indicator)))
         (multiple-value-bind (,(car store-vars) ,rm)
             (%remf ,reader ,ig)
           (when ,rm ,writer)
           ,rm)))))

(defmacro define-modify-macro (name ll fn &optional doc)
  (declare (ignore doc))
  (let ((place-v (gensym "PLACE-"))
        (env-v (gensym "ENV-"))
        (arg-names nil))
    (dolist (x ll)
      (unless (member x '(&optional &rest))
        (push (if (consp x) (car x) x) arg-names)))
    (setq arg-names (nreverse arg-names))
    (let ((has-rest (member '&rest ll)))
      `(defmacro ,name (,place-v ,@ll &environment ,env-v)
         (multiple-value-bind (vars vals store-vars writer reader)
             (%col-get-setf-expansion ,place-v ,env-v)
           (list 'let*
                 (append (mapcar #'list vars vals)
                         (list (list (car store-vars)
                                     ,(if has-rest
                                          `(list* ',fn reader ,@(butlast arg-names) ,(car (last arg-names)))
                                          `(list ',fn reader ,@arg-names)))))
                 writer))))))

(define-setf-expander getf (place indicator &optional default &environment env)
  (multiple-value-bind (vars vals store-vars writer reader)
      (%col-get-setf-expansion place env)
    (let ((ig (gensym "IND-"))
          (dg (gensym "DEF-"))
          (nv (gensym "VAL-")))
      (values (append vars (list ig dg))
              (append vals (list indicator default))
              (list nv)
              `(let ((,(car store-vars) (%putf ,reader ,ig ,nv)))
                 (declare (ignore ,dg))
                 ,writer
                 ,nv)
              `(getf ,reader ,ig ,dg)))))

(defmacro check-type (place typespec &optional string)
  (let ((g (gensym "CT-")))
    `(let ((,g ,place))
       (unless (typep ,g ',typespec)
         (error "The value ~S is not of type ~S~@[ (~A)~]" ,g ',typespec ,string))
       nil)))

(defmacro assert (test-form &optional places datum &rest args)
  (declare (ignore places))
  `(unless ,test-form
     ,(if datum
          `(error ,datum ,@args)
          `(error "Assertion failed: ~S" ',test-form))))

(defmacro time (form)
  (let ((t0 (gensym "T0-"))
        (t1 (gensym "T1-"))
        (res (gensym "RES-")))
    `(let* ((,t0 (%rt-call 53))
            (,res (multiple-value-list ,form))
            (,t1 (%rt-call 53)))
       (format *trace-output* "~&Evaluation took ~,3F seconds of real time~%"
               (/ (- ,t1 ,t0) 1000000000.0d0))
       (values-list ,res))))
