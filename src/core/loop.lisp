;;;; Come On Lisp — Complete ANSI Common Lisp LOOP Macro
;;;; Full support for for/as (numeric, in, on, across, =/then, hash-keys/values,
;;;; symbols), destructuring, with, repeat, while, until, always/never/thereis,
;;;; when/unless/if/else, collect/append/nconc/count/sum/maximize/minimize [into],
;;;; do, return, initially, finally, named, of-type.

(in-package #:cl-user)

;;; ============================================================================
;;; LOOP Keyword & Destructuring Helpers
;;; ============================================================================

(eval-when (:compile-toplevel :load-toplevel :execute)

(defvar *%loop-clause-starts*
  (let ((ht (make-hash-table :test 'equalp :size 64)))
    (dolist (n '("NAMED" "WITH" "FOR" "AS" "REPEAT" "WHILE" "UNTIL"
                 "ALWAYS" "NEVER" "THEREIS" "WHEN" "UNLESS" "IF" "ELSE" "END" "AND"
                 "COLLECT" "COLLECTING" "APPEND" "APPENDING" "NCONC" "NCONCING"
                 "COUNT" "COUNTING" "SUM" "SUMMING" "MAXIMIZE" "MAXIMIZING"
                 "MINIMIZE" "MINIMIZING" "DO" "DOING" "RETURN" "INITIALLY" "FINALLY")
             ht)
      (setf (gethash n ht) t))))

(defvar *%loop-type-kws*
  (let ((ht (make-hash-table :test 'equalp :size 16)))
    (dolist (n '("FIXNUM" "FLOAT" "T" "NIL" "INTEGER" "DOUBLE-FLOAT" "SINGLE-FLOAT") ht)
      (setf (gethash n ht) t))))

(defvar *%loop-action-kws*
  (let ((ht (make-hash-table :test 'equalp :size 64)))
    (dolist (pair '(("DO" . :do) ("DOING" . :do)
                    ("RETURN" . :return)
                    ("COLLECT" . :collect) ("COLLECTING" . :collect)
                    ("APPEND" . :append) ("APPENDING" . :append)
                    ("NCONC" . :nconc) ("NCONCING" . :nconc)
                    ("COUNT" . :count) ("COUNTING" . :count)
                    ("SUM" . :sum) ("SUMMING" . :sum)
                    ("MAXIMIZE" . :maximize) ("MAXIMIZING" . :maximize)
                    ("MINIMIZE" . :minimize) ("MINIMIZING" . :minimize)
                    ("ALWAYS" . :always) ("NEVER" . :never) ("THEREIS" . :thereis)
                    ("WHEN" . :when) ("UNLESS" . :unless) ("IF" . :if)
                    ("WHILE" . :while) ("UNTIL" . :until)
                    ("NAMED" . :named) ("WITH" . :with)
                    ("FOR" . :for) ("AS" . :for)
                    ("REPEAT" . :repeat)
                    ("INITIALLY" . :initially) ("FINALLY" . :finally))
             ht)
      (setf (gethash (car pair) ht) (cdr pair)))))

(defvar *%loop-num-preps*
  (let ((ht (make-hash-table :test 'equalp :size 16)))
    (dolist (pair '(("FROM" . :from) ("UPFROM" . :from)
                    ("DOWNFROM" . :downfrom)
                    ("TO" . :to) ("UPTO" . :to)
                    ("BELOW" . :below) ("DOWNTO" . :downto)
                    ("ABOVE" . :above) ("BY" . :by))
             ht)
      (setf (gethash (car pair) ht) (cdr pair)))))

(defun %loop-kw-p (x name)
  (declare (optimize (speed 3) (safety 0)))
  (and (symbolp x) (string-equal (symbol-name x) name)))

(defun %loop-kw-in (x names)
  (declare (optimize (speed 3) (safety 0)))
  (and (symbolp x)
       (let ((sn (symbol-name x)))
         (dolist (n names nil)
           (when (string-equal sn n) (return t))))))

(defun %loop-clause-start-p (x)
  (declare (optimize (speed 3) (safety 0)))
  (and (symbolp x) (not (null (gethash (symbol-name x) *%loop-clause-starts*)))))

(defun %loop-form-mentions-sym-p (form sym)
  (cond
    ((eq form sym) t)
    ((atom form) nil)
    ((eq (car form) 'quote) nil)
    (t (or (%loop-form-mentions-sym-p (car form) sym)
           (%loop-form-mentions-sym-p (cdr form) sym)))))

(defun %loop-form-mentions-sym-skip-minmax-p (form sym)
  (cond
    ((eq form sym) t)
    ((atom form) nil)
    ((eq (car form) 'quote) nil)
    ((and (eq (car form) :%named-minmax) (eq (third form) sym))
     (%loop-form-mentions-sym-skip-minmax-p (sixth form) sym))
    (t (or (%loop-form-mentions-sym-skip-minmax-p (car form) sym)
           (%loop-form-mentions-sym-skip-minmax-p (cdr form) sym)))))

(defun %loop-emit-minmax (is-max v seen df-v expr &optional acc-type)
  (let ((op (if is-max '> '<))
        (g (gensym (if is-max "LMX-" "LMN-"))))
    (if df-v
        `(let ((,g ,expr))
           (cond
             ((= ,seen 1)
              (if (%otherp-wt ,g 4)
                  (when (,op (the double-float ,g) ,df-v)
                    (setq ,df-v (the double-float ,g)))
                  (progn
                    (setq ,v ,df-v ,seen 2)
                    (when (,op ,g ,v) (setq ,v ,g)))))
             ((= ,seen 0)
              (if (%otherp-wt ,g 4)
                  (setq ,df-v (the double-float ,g) ,seen 1)
                  (setq ,v ,g ,seen 2)))
             (t
              (when (,op ,g ,v) (setq ,v ,g)))))
        (if (and acc-type (%loop-declarable-type-p acc-type))
            `(let ((,g (the ,acc-type ,expr)))
               (declare (type ,acc-type ,g))
               (when (or (null ,seen) (,op ,g ,v))
                 (setq ,v ,g ,seen t)))
            `(let ((,g ,expr))
               (when (or (null ,seen) (,op ,g ,v))
                 (setq ,v ,g ,seen t)))))))

(defun %loop-rewrite-named-minmax (form split-set)
  (cond
    ((atom form) form)
    ((eq (car form) 'quote) form)
    ((eq (car form) :%named-minmax)
     (let ((v (third form)))
       (%loop-emit-minmax (second form) v (fourth form)
                          (when (member v split-set :test #'eq) (fifth form))
                          (sixth form))))
    (t (let ((a (%loop-rewrite-named-minmax (car form) split-set))
             (d (%loop-rewrite-named-minmax (cdr form) split-set)))
         (if (and (eq a (car form)) (eq d (cdr form)))
             form
             (cons a d))))))

(defun %loop-small-simple-form-p (form limit)
  (labels ((walk (f rem)
             (cond
               ((<= rem 0) -1)
               ((atom f) (1- rem))
               ((member (car f) '(quote function) :test #'eq) (1- rem))
               ((member (car f) '(lambda defun labels flet tagbody block unwind-protect catch) :test #'eq) -1)
               (t (let ((r (1- rem)))
                    (do ((p f (cdr p)))
                        ((not (consp p)) (if p (walk p r) r))
                      (setq r (walk (car p) r))
                      (when (< r 0) (return -1))))))))
    (>= (walk form limit) 0)))

(defun %loop-dvar-vars (pat)
  "Collect all variable symbols in destructuring pattern PAT (ignoring NIL)."
  (cond
    ((null pat) nil)
    ((symbolp pat) (list pat))
    ((consp pat) (append (%loop-dvar-vars (car pat)) (%loop-dvar-vars (cdr pat))))
    (t nil)))

(defun %loop-quote-const (val)
  (if (or (null val) (eq val t) (keywordp val) (numberp val) (characterp val) (stringp val))
      val
      `(quote ,val)))

(defun %loop-dvar-const-bindings (pat val tspec)
  (cond
    ((null pat) nil)
    ((symbolp pat)
     (list (list pat (if (and (null val) tspec (%loop-declarable-type-p tspec))
                         (%loop-default-init-for-type tspec)
                         (%loop-quote-const val)))))
    ((consp pat)
     (let ((car-ts (if (consp tspec) (car tspec) tspec))
           (cdr-ts (if (consp tspec) (cdr tspec) tspec)))
       (append (%loop-dvar-const-bindings (car pat) (when (consp val) (car val)) car-ts)
               (%loop-dvar-const-bindings (cdr pat) (when (consp val) (cdr val)) cdr-ts))))
    (t nil)))

(defun %loop-dvar-bindings (pat val-expr &optional tspec)
  "Return a list of (var init) bindings for LET* destructuring PAT from VAL-EXPR."
  (cond
    ((null pat) nil)
    ((symbolp pat)
     (list (list pat (if (and tspec (%loop-declarable-type-p tspec))
                         `(the ,tspec ,val-expr)
                         val-expr))))
    ((and (consp pat)
          (consp val-expr) (eq (car val-expr) 'quote)
          (consp (cdr val-expr)) (null (cddr val-expr))
          (listp (cadr val-expr)))
     (%loop-dvar-const-bindings pat (cadr val-expr) tspec))
    ((consp pat)
     (let ((g (gensym "LD-"))
           (car-ts (if (consp tspec) (car tspec) tspec))
           (cdr-ts (if (consp tspec) (cdr tspec) tspec)))
       (flet ((part-expr (acc part-pat part-ts)
                (if (and (symbolp part-pat) (not (null part-pat))
                         part-ts (%loop-declarable-type-p part-ts))
                    `(if (consp ,g)
                         (the ,part-ts (,acc ,g))
                         ,(%loop-default-init-for-type part-ts))
                    `(when (consp ,g) (,acc ,g)))))
         (append (list (list g val-expr))
                 (if (and (symbolp (car pat)) (not (null (car pat))))
                     (list (list (car pat) (part-expr 'car (car pat) car-ts)))
                     (%loop-dvar-bindings (car pat) `(when (consp ,g) (car ,g)) car-ts))
                 (if (and (symbolp (cdr pat)) (not (null (cdr pat))))
                     (list (list (cdr pat) (part-expr 'cdr (cdr pat) cdr-ts)))
                     (%loop-dvar-bindings (cdr pat) `(when (consp ,g) (cdr ,g)) cdr-ts))))))
    (t nil)))

(defun %loop-flat-proper-dvar-p (pat)
  (and (consp pat)
       (do ((p pat (cdr p)))
           ((null p) t)
         (unless (and (consp p) (symbolp (car p)))
           (return nil)))))

(defun %loop-list-deforest-p (pat expr env)
  (and (%loop-flat-proper-dvar-p pat)
       (consp expr)
       (eq (car expr) 'list)
       (>= (length (cdr expr)) (length pat))
       (not (and (consp env) (eq (car env) :%col-env)
                 (or (member 'list (second env) :test #'eq)
                     (assoc 'list (caddr env) :test #'eq))))))

(defun %loop-dvar-list-assign (pat expr &optional tspec)
  (let ((bindings nil)
        (decls nil)
        (setqs nil)
        (p pat)
        (ts tspec))
    (dolist (arg (cdr expr))
      (let* ((v (when (consp p) (prog1 (car p) (setq p (cdr p)))))
             (vt (when v
                   (if (consp ts)
                       (prog1 (car ts) (setq ts (cdr ts)))
                       ts)))
             (decl-vt (when (and v vt (%loop-declarable-type-p vt)) vt))
             (tmp (gensym "LDV-")))
        (when (and (null v) (consp ts))
          (setq ts (cdr ts)))
        (push (list tmp (if decl-vt `(the ,decl-vt ,arg) arg)) bindings)
        (cond
          (decl-vt
           (push `(type ,decl-vt ,tmp) decls)
           (push v setqs)
           (push tmp setqs))
          (v
           (push v setqs)
           (push tmp setqs))
          (t
           (push `(ignore ,tmp) decls)))))
    `(let ,(nreverse bindings)
       ,@(when decls `((declare ,@(nreverse decls))))
       ,@(if setqs `((setq ,@(nreverse setqs))) '(nil)))))

(defun %loop-dvar-assign (pat val-expr &optional tspec)
  "Return a form assigning VAL-EXPR to destructuring pattern PAT."
  (cond
    ((null pat) nil)
    ((symbolp pat)
     (if (and tspec (%loop-declarable-type-p tspec))
         `(setq ,pat (the ,tspec ,val-expr))
         `(setq ,pat ,val-expr)))
    ((consp pat)
     (let ((car-ts (if (consp tspec) (car tspec) tspec))
           (cdr-ts (if (consp tspec) (cdr tspec) tspec)))
       (flet ((assign-parts (ref)
                (append (when (car pat) (list (%loop-dvar-assign (car pat) `(car ,ref) car-ts)))
                        (when (cdr pat)
                          (if (and (consp (cdr pat)) (null (cddr pat)) (symbolp (cadr pat)))
                              (when (cadr pat)
                                (let ((cadr-ts (if (consp cdr-ts) (car cdr-ts) cdr-ts)))
                                  (list (if (and cadr-ts (%loop-declarable-type-p cadr-ts))
                                            `(setq ,(cadr pat) (the ,cadr-ts (cadr ,ref)))
                                            `(setq ,(cadr pat) (cadr ,ref))))))
                              (list (%loop-dvar-assign (cdr pat) `(cdr ,ref) cdr-ts)))))))
         (if (and (symbolp val-expr) (not (null val-expr)))
             `(progn ,@(assign-parts val-expr))
             (let ((g (gensym "LD-")))
               `(let ((,g ,val-expr)) ,@(assign-parts g)))))))
    (t nil)))

(defun %loop-direct-step-fn (step-expr env)
  "If STEP-EXPR is #'fn or 'fn for a standard CL list-stepping function not shadowed in ENV, return the symbol."
  (when (and (consp step-expr)
             (or (eq (car step-expr) 'function) (eq (car step-expr) 'quote))
             (consp (cdr step-expr)) (null (cddr step-expr)))
    (let ((sym (cadr step-expr)))
      (when (and (member sym '(cdr cddr cdddr cddddr rest) :test #'eq)
                 (not (and (consp env) (eq (car env) :%col-env)
                           (or (member sym (second env) :test #'eq)
                               (assoc sym (caddr env) :test #'eq)))))
        sym))))

(defun %loop-default-init-for-type (tspec)
  (cond
    ((null tspec) nil)
    ((symbolp tspec)
     (cond
       ((member tspec '(fixnum integer signed-byte unsigned-byte bignum bit) :test #'eq) 0)
       ((member tspec '(float single-float short-float) :test #'eq) 0.0f0)
       ((member tspec '(double-float long-float) :test #'eq) 0.0d0)
       (t nil)))
    ((consp tspec)
     (cond
       ((member (car tspec) '(integer mod signed-byte unsigned-byte) :test #'eq) 0)
       ((member (car tspec) '(float single-float short-float) :test #'eq) 0.0f0)
       ((member (car tspec) '(double-float long-float) :test #'eq) 0.0d0)
       (t nil)))
    (t nil)))

(defun %loop-dvar-typed-bindings (pat tspec)
  "Return list of (var default-init) for destructuring pattern PAT with OF-TYPE TSPEC."
  (cond
    ((null pat) nil)
    ((symbolp pat) (list (list pat (%loop-default-init-for-type tspec))))
    ((consp pat)
     (append (%loop-dvar-typed-bindings (car pat) (if (consp tspec) (car tspec) tspec))
             (%loop-dvar-typed-bindings (cdr pat) (if (consp tspec) (cdr tspec) tspec))))
    (t nil)))

(defun %loop-declarable-type-p (type)
  "True if the default initial value of a loop variable of TYPE belongs to TYPE."
  (or (member type '(fixnum double-float long-float single-float short-float bit
                     integer signed-byte unsigned-byte))
      (and (consp type) (consp (cdr type))
           (or (and (null (cddr type))
                    (or (and (member (car type) '(unsigned-byte signed-byte))
                             (integerp (second type))
                             (<= 1 (second type) 64))
                        (and (eq (car type) 'mod)
                             (integerp (second type))
                             (<= 1 (second type) #.(ash 1 64)))))
               (and (eq (car type) 'integer) (null (cdddr type))
                    (or (eq (second type) '*) (and (integerp (second type)) (<= (second type) 0)))
                    (or (null (cddr type)) (eq (third type) '*)
                        (and (integerp (third type)) (>= (third type) 0))))))))

(defun %loop-dvar-type-decls (pat tspec &optional check-default-p)
  "Return list of (type T var) declarations for destructuring pattern PAT with TSPEC."
  (cond
    ((or (null pat) (null tspec)) nil)
    ((symbolp pat)
     (when (or (not check-default-p) (%loop-declarable-type-p tspec))
       (list `(type ,tspec ,pat))))
    ((consp pat)
     (append (%loop-dvar-type-decls (car pat) (if (consp tspec) (car tspec) tspec) check-default-p)
             (%loop-dvar-type-decls (cdr pat) (if (consp tspec) (cdr tspec) tspec) check-default-p)))
    (t nil)))

(defun %loop-parse-type (rest)
  "Return (values type-spec remaining-tokens)."
  (cond
    ((and (consp rest) (%loop-kw-p (car rest) "OF-TYPE"))
     (values (cadr rest) (cddr rest)))
    ((and (consp rest) (consp (car rest)))
     (values (car rest) (cdr rest)))
    ((and (consp rest) (symbolp (car rest)) (gethash (symbol-name (car rest)) *%loop-type-kws*))
     (values (car rest) (cdr rest)))
    (t (values nil rest))))

(defun %loop-maybe-skip-type (rest)
  (multiple-value-bind (ts rem) (%loop-parse-type rest)
    (declare (ignore ts))
    rem))

;;; ============================================================================
;;; LOOP Parser & Code Generator
;;; ============================================================================

(defun %expand-loop (forms &optional env)
  ;; Simple LOOP: (loop form1 form2 ...) when first element is a list (non-symbol)
  (when (or (null forms) (consp (car forms)))
    (let ((tag (gensym "SLOOP-")))
      (return-from %expand-loop
        `(block nil
           (tagbody
            ,tag
              ,@forms
              (go ,tag))))))

  (let ((block-name nil)
        (bindings nil)      ; list of (var init)
        (user-vars nil)     ; list of user-bound variable symbols (for duplicate check!)
        (loop-decls nil)    ; list of type declarations for internal loop vars
        (initially nil)     ; list of forms
        (first-body-test nil)
        (pre-tests nil)     ; list of forms (run at top of each iteration before body)
        (body-forms nil)    ; list of body forms
        (step-forms nil)    ; list of forms (run at end of each iteration)
        (driver-bindings nil)
        (driver-assignments nil)
        (driver-limits nil)
        (for-count 0)
        (across-body-lets nil)
        (ht-scan-spec nil)
        (finally nil)       ; list of forms
        (default-acc nil)   ; (kind var tail-var-or-nil)
        (named-accs nil)    ; alist of (var . (kind var tail-var-or-nil [df-var]))
        (named-minmax-candidates nil) ; list of (var seen-var df-var)
        (cur forms))

    (labels ((peek () (car cur))
           (next () (prog1 (car cur) (setq cur (cdr cur))))
           (add-binding (v init) (push (list v init) bindings))
           (add-body-test (form)
             (if body-forms
                 (push form body-forms)
                 (progn
                   (unless first-body-test (setq first-body-test form))
                   (push form pre-tests))))
           (register-user-var (v)
             (when (and v (symbolp v))
               (when (member v user-vars :test #'eq)
                 (error 'simple-program-error
                        :format-control "Duplicate LOOP variable binding: ~S"
                        :format-arguments (list v)))
               (push v user-vars)))
           (acc-group (kind)
             (cond
               ((member kind '(:collect :append :nconc)) :list)
               ((member kind '(:sum :count)) :sum)
               ((member kind '(:maximize :minimize)) :minmax)
               ((member kind '(:bool :bool-nil)) :bool)
               (t kind)))
           (ensure-acc (kind into-var &optional type)
             (let ((existing (if into-var (cdr (assoc into-var named-accs)) default-acc)))
               (when existing
                 (unless (eq (acc-group (first existing)) (acc-group kind))
                   (error 'simple-program-error
                          :format-control "Incompatible LOOP accumulation clauses~@[ into ~S~]: ~S and ~S"
                          :format-arguments (list into-var (first existing) kind)))
                 (return-from ensure-acc existing))
               (let* ((v (or into-var (make-symbol "LACC")))
                      (list-acc (eq (acc-group kind) :list))
                      (minmax-split (and (member kind '(:maximize :minimize))
                                         (null type) (consp env) (eq (car env) :%col-env)))
                      (tail (when (member kind '(:collect :append :nconc :maximize :minimize))
                              (make-symbol "LTAIL")))
                      (df-v (when minmax-split (make-symbol "LDFACC")))
                      (named-minmax (and into-var (member kind '(:maximize :minimize))))
                      (typed-named-minmax (and named-minmax type (%loop-declarable-type-p type)))
                      (decl-type (when (and type (%loop-declarable-type-p type)) type))
                      (init (when (or (member kind '(:sum :count))
                                      (and (not into-var) (member kind '(:maximize :minimize)))
                                      typed-named-minmax)
                              (cond ((and type (member type '(double-float long-float))) 0.0d0)
                                    ((and type (member type '(single-float short-float float))) 0.0f0)
                                    ((and type (subtypep type 'float)) (coerce 0 type))
                                    (t 0))))
                      (entry (list kind v tail df-v decl-type)))
                 (when into-var (register-user-var into-var))
                 (push (list v (if (and (not into-var) list-acc) '(cons nil nil) init)) bindings)
                 (when (and (or into-var (not list-acc))
                            (or (not named-minmax) typed-named-minmax)
                            decl-type)
                   (push `(type ,decl-type ,v) loop-decls))
                 (if into-var
                     (progn
                       (if df-v
                           (push (list into-var tail df-v) named-minmax-candidates)
                           (when tail (push (list tail nil) bindings)))
                       (push (cons into-var entry) named-accs))
                     (progn
                       (when df-v
                         (push (list df-v 0.0d0) bindings)
                         (push `(type double-float ,df-v) loop-decls))
                       (when tail
                         (push (list tail (cond (list-acc v) (minmax-split 0) (t nil))) bindings)
                         (when minmax-split (push `(type fixnum ,tail) loop-decls)))
                       (setq default-acc entry)))
                 entry))))

      (let ((cond-it-var nil)
            (cond-it-used nil))
      (labels ((resolve-it (expr)
                 (if (and cond-it-var (%loop-kw-p expr "IT"))
                     (progn
                       (when (eq cond-it-var t)
                         (setq cond-it-var (make-symbol "LIT")))
                       (setq cond-it-used cond-it-var)
                       cond-it-var)
                     expr))
               (link-chunk (into head tail chunk)
                 (if into
                     `(if ,tail (rplacd ,tail ,chunk) (setq ,head ,chunk))
                     `(rplacd ,tail ,chunk)))
               (parse-action-clause ()
                 "Parse a single body/accumulation/conditional clause and return a Lisp form."
                 (let* ((kw (next))
                        (tag (and (symbolp kw) (gethash (symbol-name kw) *%loop-action-kws*))))
                   (case tag
                     ;; DO / DOING
                     (:do
                      (let ((fs nil))
                        (tagbody
                         dlp
                           (when (consp (peek))
                             (push (next) fs)
                             (go dlp)))
                        (unless fs
                          (error 'simple-program-error :format-control "Missing compound form after ~S"
                                 :format-arguments (list kw)))
                        `(progn ,@(nreverse fs))))

                     ;; RETURN
                     (:return
                      `(return-from ,block-name ,(resolve-it (next))))

                     ;; COLLECT / COLLECTING
                     (:collect
                      (let* ((expr (resolve-it (next)))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc :collect into))
                             (head (second acc))
                             (tail (third acc))
                             (cell (make-symbol "LC")))
                        `(let ((,cell (cons ,expr nil)))
                           ,(link-chunk into head tail cell)
                           (setq ,tail ,cell))))

                     ((:append :nconc)
                      (let* ((expr (resolve-it (next)))
                             (copy (eq tag :append))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc (if copy :append :nconc) into))
                             (head (second acc)) (tail (third acc))
                             (chunk (gensym "CHUNK")) (end (gensym "END")))
                        (cond
                          ((and (consp expr) (eq (car expr) 'list)
                                (consp env) (eq (car env) :%col-env)
                                (not (member 'list (second env)))
                                (not (assoc 'list (caddr env))))
                           (when (cdr expr)
                             `(let* ((,end nil)
                                     (,chunk (list* ,@(butlast (cdr expr))
                                                    (setq ,end (list ,(car (last expr)))))))
                                ,(link-chunk into head tail chunk)
                                (setq ,tail ,end))))
                          (copy
                           (let ((src (gensym "ASRC"))
                                 (cell (gensym "ACELL"))
                                 (lp (gensym "ALP")))
                             (if into
                                 `(let ((,src ,expr))
                                    (locally (declare (optimize (speed 3) (safety 0)))
                                      (cond
                                        ((consp ,src)
                                         (let ((,cell (cons (car ,src) nil)))
                                           (if ,tail (rplacd ,tail ,cell) (setq ,head ,cell))
                                           (setq ,tail ,cell ,src (cdr ,src))
                                           (tagbody
                                            ,lp
                                              (when (consp ,src)
                                                (setq ,cell (cons (car ,src) nil))
                                                (rplacd ,tail ,cell)
                                                (setq ,tail ,cell ,src (cdr ,src))
                                                (go ,lp))
                                              (when ,src (rplacd ,tail ,src)))))
                                        (,src
                                         (if ,tail (rplacd ,tail ,src) (setq ,head ,src))))))
                                 `(let ((,src ,expr))
                                    (locally (declare (optimize (speed 3) (safety 0)))
                                      (tagbody
                                       ,lp
                                         (when (consp ,src)
                                           (let ((,cell (cons (car ,src) nil)))
                                             (rplacd ,tail ,cell)
                                             (setq ,tail ,cell ,src (cdr ,src))
                                             (go ,lp)))
                                         (when ,src (rplacd ,tail ,src))))))))
                          (t
                           (let ((nlp (gensym "NLP")) (nc (gensym "NC")))
                             `(let ((,chunk ,expr))
                                (when ,chunk
                                  ,(link-chunk into head tail chunk)
                                  (if (consp ,chunk)
                                      (let ((,end ,chunk))
                                        (tagbody
                                         ,nlp
                                           (let ((,nc (cdr ,end)))
                                             (when (consp ,nc)
                                               (setq ,end ,nc)
                                               (go ,nlp))))
                                        (setq ,tail ,end))
                                      (setq ,tail ,chunk)))))))))

                     ;; COUNT / COUNTING
                     (:count
                      (let* ((expr (resolve-it (next)))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc :count into (%loop-parse-type cur)))
                             (v (second acc)))
                        (setq cur (%loop-maybe-skip-type cur))
                        `(when ,expr (setq ,v (+ ,v 1)))))

                     ;; SUM / SUMMING
                     (:sum
                      (let* ((expr (resolve-it (next)))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc :sum into (%loop-parse-type cur)))
                             (v (second acc)))
                        (setq cur (%loop-maybe-skip-type cur))
                        `(setq ,v (+ ,v ,expr))))

                     ;; MAXIMIZE / MINIMIZE
                     ((:maximize :minimize)
                      (let* ((is-max (eq tag :maximize))
                             (expr (resolve-it (next)))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc tag into (%loop-parse-type cur)))
                             (v (second acc))
                             (seen (third acc))
                             (df-v (fourth acc))
                             (acc-type (fifth acc)))
                        (setq cur (%loop-maybe-skip-type cur))
                        (if (and into df-v)
                            (list :%named-minmax is-max v seen df-v expr)
                            (%loop-emit-minmax is-max v seen df-v expr acc-type))))

                     ;; ALWAYS / NEVER / THEREIS
                     ((:always :never :thereis)
                      (let ((expr (next)))
                        (when (and default-acc (not (member (first default-acc) '(:bool :bool-nil))))
                          (error 'simple-program-error
                                 :format-control "Incompatible LOOP accumulation clauses: ~S and ~A"
                                 :format-arguments (list (first default-acc) tag)))
                        (case tag
                          (:always
                           (setq default-acc (list :bool nil nil))
                           `(unless ,expr (return-from ,block-name nil)))
                          (:never
                           (setq default-acc (list :bool nil nil))
                           `(when ,expr (return-from ,block-name nil)))
                          (:thereis
                           (unless default-acc (setq default-acc (list :bool-nil nil nil)))
                           (let ((g (gensym "LTH-")))
                             `(let ((,g ,expr)) (when ,g (return-from ,block-name ,g))))))))

                     ;; WHEN / UNLESS / IF [ ... AND ... ] [ ELSE ... AND ... ] [ END ]
                     ((:when :unless :if)
                      (let* ((test (next))
                             (prev-it-var cond-it-var)
                             (prev-it-used cond-it-used)
                             (it-var nil)
                             (then-forms nil)
                             (else-forms nil))
                        (setq cond-it-var t cond-it-used nil)
                        (push (parse-action-clause) then-forms)
                        (when cond-it-used (setq it-var cond-it-used))
                        (setq cond-it-var nil)
                        (tagbody
                         tlp
                           (when (%loop-kw-p (peek) "AND")
                             (next)
                             (push (parse-action-clause) then-forms)
                             (go tlp)))
                        (when (%loop-kw-p (peek) "ELSE")
                          (next)
                          (setq cond-it-var (or it-var t) cond-it-used nil)
                          (push (parse-action-clause) else-forms)
                          (when cond-it-used (setq it-var cond-it-used))
                          (setq cond-it-var nil)
                          (tagbody
                           elp
                             (when (%loop-kw-p (peek) "AND")
                               (next)
                               (push (parse-action-clause) else-forms)
                               (go elp))))
                        (setq cond-it-var prev-it-var cond-it-used prev-it-used)
                        (when (%loop-kw-p (peek) "END") (next))
                        (let ((then-code (if (null (cdr then-forms))
                                             (car then-forms)
                                             `(progn ,@(nreverse then-forms))))
                              (else-code (cond
                                           ((null else-forms) nil)
                                           ((null (cdr else-forms)) (car else-forms))
                                           (t `(progn ,@(nreverse else-forms)))))
                              (test-ref (or it-var test)))
                          (let ((branch
                                  (if (eq tag :unless)
                                      (if else-code
                                          `(if ,test-ref ,else-code ,then-code)
                                          `(unless ,test-ref ,then-code))
                                      (if else-code
                                          `(if ,test-ref ,then-code ,else-code)
                                          `(when ,test-ref ,then-code)))))
                            (if it-var
                                `(let ((,it-var ,test)) ,branch)
                                branch)))))

                     ;; WHILE / UNTIL
                     (:while
                      `(unless ,(next) (go %loop-end)))
                     (:until
                      `(when ,(next) (go %loop-end)))

                     (otherwise (error 'simple-program-error :format-control "Unexpected LOOP clause ~S"
                                       :format-arguments (list kw))))))

               (assign-driver (var expr &optional var-type)
                 (let ((temp (gensym "LDRIVER-"))
                       (typed-sym (and var-type (symbolp var) (not (null var))
                                       (%loop-declarable-type-p var-type))))
                   (if typed-sym
                       (progn
                         (add-binding temp (%loop-default-init-for-type var-type))
                         (push `(type ,var-type ,temp) loop-decls)
                         (push `(setq ,temp (the ,var-type ,expr)) pre-tests)
                         (push `(setq ,var ,temp) driver-assignments))
                       (progn
                         (add-binding temp nil)
                         (push `(setq ,temp ,expr) pre-tests)
                         (push (%loop-dvar-assign var temp (when (consp var) var-type))
                               driver-assignments)))))

               (parse-for-clause (&optional parallelp)
                 "Parse a single FOR/AS variable driver (supports AND parallel stepping)."
                 (incf for-count)
                 (let ((var (next))
                       (var-type nil))
                   (multiple-value-bind (ts rem) (%loop-parse-type cur)
                     (setq var-type ts cur rem))
                   (let ((prep (next)))
                     (cond
                       ;; FOR v IN/ON list [BY step-fn]
                       ((or (%loop-kw-p prep "IN") (%loop-kw-p prep "ON"))
                        (let* ((is-in (%loop-kw-p prep "IN"))
                               (list-expr (next))
                               (has-by (%loop-kw-p (peek) "BY"))
                               (raw-step (when has-by (next) (next)))
                               (direct-step (when has-by (%loop-direct-step-fn raw-step env)))
                               (step-fn raw-step)
                               (cell (gensym (if is-in "LIN-" "LON-")))
                               (is-par (or parallelp (%loop-kw-p (peek) "AND"))))
                          (add-binding cell list-expr)
                          (when (and has-by (not direct-step))
                            (let ((fn (gensym "STEP-")))
                              (add-binding fn step-fn)
                              (setq step-fn fn)))
                          (dolist (v (%loop-dvar-vars var)) (register-user-var v))
                          (let* ((typed-in (and is-in (symbolp var) (not (null var))
                                                (%loop-declarable-type-p var-type)))
                                 (dvar-decls (when (and (consp var) var-type)
                                               (%loop-dvar-type-decls var var-type t))))
                            (cond
                              (typed-in
                               (push (list var `(if (consp ,cell)
                                                    (the ,var-type (car ,cell))
                                                    ,(%loop-default-init-for-type var-type)))
                                     driver-bindings)
                               (push `(type ,var-type ,var) loop-decls))
                              (dvar-decls
                               (dolist (binding (%loop-dvar-typed-bindings var var-type))
                                 (push binding driver-bindings))
                               (dolist (d dvar-decls)
                                 (push d loop-decls)))
                              (t
                               (dolist (binding (%loop-dvar-bindings var (if is-in `(car ,cell) cell)))
                                 (push binding driver-bindings))))
                            (let ((early-on-step nil))
                              (if is-in
                                  (progn
                                    (push `(when (null ,cell) (go %loop-end)) pre-tests)
                                    (let ((val-expr (if typed-in `(the ,var-type (car ,cell)) `(car ,cell))))
                                      (if is-par
                                          (assign-driver var val-expr (when (or typed-in dvar-decls) var-type))
                                          (push (%loop-dvar-assign var val-expr (when dvar-decls var-type))
                                                driver-assignments))))
                                  (if dvar-decls
                                      (let* ((eff-step (cond (direct-step direct-step)
                                                             ((not has-by) 'cdr)
                                                             (t nil)))
                                             (can-early (and (not is-par)
                                                             eff-step
                                                             (%loop-flat-proper-dvar-p var)
                                                             (or (member eff-step '(cdr rest) :test #'eq)
                                                                 (and (eq eff-step 'cddr) (>= (length var) 2))
                                                                 (and (eq eff-step 'cdddr) (>= (length var) 3))))))
                                        (push `(unless (consp ,cell) (go %loop-end)) pre-tests)
                                        (cond
                                          (can-early
                                           (setq early-on-step t)
                                           (let ((cur-cell (gensym "LONC-")))
                                             (push `(let ((,cur-cell ,cell))
                                                      (setq ,cell (,eff-step ,cur-cell))
                                                      ,(%loop-dvar-assign var cur-cell var-type))
                                                   driver-assignments)))
                                          (is-par
                                           (assign-driver var cell var-type))
                                          (t
                                           (push (%loop-dvar-assign var cell var-type)
                                                 driver-assignments))))
                                      (if is-par
                                          (progn
                                            (assign-driver var `(and (consp ,cell) ,cell))
                                            (push `(unless (consp ,cell) (go %loop-end)) driver-limits))
                                          (push `(if (consp ,cell)
                                                     ,(%loop-dvar-assign var cell)
                                                     (progn ,(%loop-dvar-assign var nil) (go %loop-end)))
                                                pre-tests))))
                              (unless early-on-step
                                (push (cond
                                        (direct-step `(setq ,cell (,direct-step ,cell)))
                                        (has-by `(setq ,cell (funcall ,step-fn ,cell)))
                                        (t `(setq ,cell (cdr ,cell))))
                                      step-forms))))))

                       ;; FOR v ACROSS vector
                       ((%loop-kw-p prep "ACROSS")
                        (let ((vec-expr (next))
                              (vv (gensym "LVEC-"))
                              (vi (gensym "LIDX-"))
                              (vl (gensym "LLEN-"))
                              (is-par (or parallelp (%loop-kw-p (peek) "AND"))))
                          (add-binding vv vec-expr)
                          (add-binding vl `(length ,vv))
                          (add-binding vi 0)
                          (push `(type fixnum ,vi ,vl) loop-decls)
                          (push `(when (>= ,vi ,vl) (go %loop-end)) pre-tests)
                          (if (and (symbolp var) (not (null var)))
                              (let* ((tmp (when is-par (gensym "LACTMP-")))
                                     (marker (list :%across-assign var `(aref ,vv ,vi) var-type is-par vv vi tmp)))
                                (register-user-var var)
                                (push marker across-body-lets)
                                (push marker pre-tests)
                                (when is-par
                                  (push (list :%across-commit marker) driver-assignments)))
                              (progn
                                (dolist (v (%loop-dvar-vars var))
                                  (register-user-var v))
                                (dolist (binding (%loop-dvar-typed-bindings var var-type))
                                  (push binding driver-bindings))
                                (let ((dvar-decls (when var-type (%loop-dvar-type-decls var var-type t))))
                                  (dolist (d dvar-decls)
                                    (push d loop-decls))
                                  (if is-par
                                      (assign-driver var `(aref ,vv ,vi) (when dvar-decls var-type))
                                      (push (%loop-dvar-assign var `(aref ,vv ,vi) (when dvar-decls var-type))
                                            driver-assignments)))))
                          (push `(setq ,vi (+ ,vi 1)) step-forms)))

                       ;; FOR v = init [THEN step]
                       ((%loop-kw-p prep "=")
                        (let* ((init-expr (next))
                               (has-then (%loop-kw-p (peek) "THEN"))
                               (step-expr (when has-then (next) (next)))
                               (is-par (or parallelp (%loop-kw-p (peek) "AND"))))
                          (cond
                            ((and has-then (symbolp var) (not (null var))
                                  (not is-par)
                                  (null pre-tests) (null driver-limits) (null driver-assignments))
                             (register-user-var var)
                             (push (list var init-expr) driver-bindings)
                             (when (%loop-declarable-type-p var-type)
                               (push `(type ,var-type ,var) loop-decls))
                             (push `(setq ,var ,step-expr) step-forms))
                            (t
                             (let ((first-flag (when has-then (gensym "LFIRST-")))
                                   (typed-sym (and (symbolp var) (not (null var))
                                                   (%loop-declarable-type-p var-type)))
                                   (dvar-decls (when (and (consp var) var-type)
                                                 (%loop-dvar-type-decls var var-type t))))
                               (dolist (v (%loop-dvar-vars var))
                                 (register-user-var v))
                               (cond
                                 (typed-sym
                                  (push (list var (%loop-default-init-for-type var-type)) driver-bindings)
                                  (push `(type ,var-type ,var) loop-decls))
                                 (dvar-decls
                                  (dolist (binding (%loop-dvar-typed-bindings var var-type))
                                    (push binding driver-bindings))
                                  (dolist (d dvar-decls)
                                    (push d loop-decls)))
                                 (t
                                  (dolist (binding (%loop-dvar-typed-bindings var var-type))
                                    (push binding driver-bindings))))
                               (when has-then
                                 (add-binding first-flag t))
                               (let ((eff-type (when (or typed-sym dvar-decls) var-type)))
                                 (if is-par
                                     (let ((val-expr (if has-then
                                                         `(if ,first-flag
                                                              (progn (setq ,first-flag nil) ,init-expr)
                                                              ,step-expr)
                                                         init-expr)))
                                       (assign-driver var val-expr eff-type))
                                     (if (and has-then (consp var)
                                              (%loop-list-deforest-p var init-expr env)
                                              (%loop-list-deforest-p var step-expr env))
                                         (push `(if ,first-flag
                                                    (progn
                                                      (setq ,first-flag nil)
                                                      ,(%loop-dvar-list-assign var init-expr eff-type))
                                                    ,(%loop-dvar-list-assign var step-expr eff-type))
                                               driver-assignments)
                                         (let ((val-expr (if has-then
                                                             `(if ,first-flag
                                                                  (progn (setq ,first-flag nil) ,init-expr)
                                                                  ,step-expr)
                                                             init-expr)))
                                           (push (if (and (consp var) (not has-then)
                                                          (%loop-list-deforest-p var val-expr env))
                                                     (%loop-dvar-list-assign var val-expr eff-type)
                                                     (%loop-dvar-assign var val-expr eff-type))
                                                 driver-assignments))))))))))

                       ;; FOR v BEING {THE|EACH} {HASH-KEYS|HASH-VALUES|SYMBOLS...} [OF/IN obj] [USING ...]
                       ((%loop-kw-p prep "BEING")
                        (when (%loop-kw-in (peek) '("THE" "EACH")) (next))
                        (let ((what (next)))
                          (let* ((has-of (%loop-kw-in (peek) '("OF" "IN")))
                                 (target (if has-of (progn (next) (next)) '*package*))
                                 (using-kind nil)
                                 (using-var nil))
                            (when (%loop-kw-p (peek) "USING")
                              (next)
                              (let ((up (next)))
                                (setq using-kind (first up)
                                      using-var (second up))))
                            (cond
                              ((%loop-kw-in what '("HASH-KEY" "HASH-KEYS" "HASH-VALUE" "HASH-VALUES"))
                               (let ((is-key (%loop-kw-in what '("HASH-KEY" "HASH-KEYS")))
                                     (ht-v (gensym "LHT-"))
                                     (keys (gensym "LKEYS-"))
                                     (vals (gensym "LVALS-"))
                                     (weak (gensym "LWEAK-"))
                                     (sparse (gensym "LSPARSE-"))
                                     (end-v (gensym "LEND-"))
                                     (index (gensym "LINDEX-"))
                                     (unused-v (gensym "LUN-"))
                                     (deleted-v (gensym "LDEL-"))
                                     (key-v (gensym "LHKEY-"))
                                     (val-v (gensym "LHVAL-"))
                                     (scan-lbl (gensym "LHSCAN-"))
                                     (wscan-lbl (gensym "LHWSCAN-"))
                                     (hit-lbl (gensym "LHHIT-"))
                                     (found-v (gensym "LHFND-"))
                                     (need-key (or (%loop-kw-in what '("HASH-KEY" "HASH-KEYS"))
                                                   (and using-var (%loop-kw-in using-kind '("HASH-KEY" "HASH-KEYS")))))
                                     (need-val (or (not (%loop-kw-in what '("HASH-KEY" "HASH-KEYS")))
                                                   (and using-var (not (%loop-kw-in using-kind '("HASH-KEY" "HASH-KEYS")))))))
                                 (add-binding ht-v `(let ((ht ,target))
                                                       (unless (hash-table-p ht)
                                                         (%type-error ht 'hash-table))
                                                       ht))
                                 (add-binding keys `(%obj-ref ,ht-v 3))
                                 (add-binding vals `(%obj-ref ,ht-v 4))
                                 (add-binding weak `(%obj-ref ,ht-v 10))
                                 (add-binding end-v `(if (and (null ,weak) (eq (%obj-ref ,ht-v 1) 0))
                                                         0
                                                         (the fixnum (%hdr-data ,keys))))
                                 (add-binding sparse `(%ht-sparse-iteration-p ,ht-v ,keys ,weak))
                                 (add-binding index 0)
                                 (add-binding unused-v '(%make-unused))
                                 (add-binding deleted-v '(%make-deleted))
                                 (when need-key (add-binding key-v nil))
                                 (when need-val (add-binding val-v nil))
                                 (push `(type fixnum ,end-v ,index) loop-decls)
                                 (let ((typed-var (and (symbolp var) (not (null var))
                                                       (%loop-declarable-type-p var-type)))
                                       (dvar-decls (when (and (consp var) var-type)
                                                     (%loop-dvar-type-decls var var-type t))))
                                   (cond
                                     (typed-var
                                      (register-user-var var)
                                      (push (list var (%loop-default-init-for-type var-type)) driver-bindings)
                                      (push `(type ,var-type ,var) loop-decls))
                                     (dvar-decls
                                      (dolist (v (%loop-dvar-vars var))
                                        (register-user-var v))
                                      (dolist (binding (%loop-dvar-typed-bindings var var-type))
                                        (push binding driver-bindings))
                                      (dolist (d dvar-decls)
                                        (push d loop-decls)))
                                     (t
                                      (dolist (v (%loop-dvar-vars var))
                                        (register-user-var v)
                                        (push (list v nil) driver-bindings))))
                                   (when using-var
                                     (dolist (v (%loop-dvar-vars using-var))
                                       (register-user-var v)
                                       (push (list v nil) driver-bindings)))
                                   (let* ((dense-flat
                                            `(locally (declare (optimize (speed 3) (safety 0)))
                                               (when (>= ,index ,end-v) (go %loop-end))
                                               (let ((,found-v (%svref ,keys ,index)))
                                                 (when (or (eq ,found-v ,unused-v) (eq ,found-v ,deleted-v))
                                                   (setq ,index (+ ,index 1))
                                                   (when (>= ,index ,end-v) (go %loop-end))
                                                   (setq ,found-v (%svref ,keys ,index))
                                                   (when (or (eq ,found-v ,unused-v) (eq ,found-v ,deleted-v))
                                                     (setq ,index (+ ,index 1))
                                                     (go %loop-next)))
                                                 ,@(when need-key `((setq ,key-v ,found-v)))
                                                 ,@(when need-val `((setq ,val-v (%svref ,vals ,index))))
                                                 (setq ,index (+ ,index 1)))))
                                          (slow-scan
                                            `(locally (declare (optimize (speed 3) (safety 0)))
                                               (if ,sparse
                                                   (let ((,found-v (the fixnum (%ht-next-sparse-index ,keys ,index))))
                                                     (declare (fixnum ,found-v))
                                                     (when (< ,found-v 0) (go %loop-end))
                                                     ,@(when need-key `((setq ,key-v (%svref ,keys ,found-v))))
                                                     ,@(when need-val `((setq ,val-v (%svref ,vals ,found-v))))
                                                     (setq ,index (+ ,found-v 1)))
                                                   (tagbody
                                                    ,wscan-lbl
                                                      (when (>= ,index ,end-v) (go %loop-end))
                                                      (let ((,found-v (%svref ,keys ,index)))
                                                        (setq ,index (+ ,index 1))
                                                        (when (%weak-entry-p ,found-v)
                                                          ,@(when need-key `((setq ,key-v (%inst-ref ,found-v 0))))
                                                          ,@(when need-val `((setq ,val-v (%inst-ref ,found-v 1))))
                                                          (go ,hit-lbl)))
                                                      (go ,wscan-lbl)
                                                    ,hit-lbl))))
                                          (full-scan
                                            `(locally (declare (optimize (speed 3) (safety 0)))
                                               (cond
                                                 ((not (or ,sparse ,weak))
                                                  (tagbody
                                                   ,scan-lbl
                                                     (when (>= ,index ,end-v) (go %loop-end))
                                                     (let ((,found-v (%svref ,keys ,index)))
                                                       (when (and (not (eq ,found-v ,unused-v))
                                                                  (not (eq ,found-v ,deleted-v)))
                                                         ,@(when need-key `((setq ,key-v ,found-v)))
                                                         ,@(when need-val `((setq ,val-v (%svref ,vals ,index))))
                                                         (setq ,index (+ ,index 1))
                                                         (go ,hit-lbl)))
                                                     (setq ,index (+ ,index 1))
                                                     (go ,scan-lbl)
                                                   ,hit-lbl))
                                                 (t ,slow-scan)))))
                                     (if (and (= for-count 1) (not parallelp) (not (%loop-kw-p (peek) "AND")))
                                         (let ((marker (list :%ht-scan sparse weak dense-flat slow-scan full-scan)))
                                           (setq ht-scan-spec marker)
                                           (push marker pre-tests))
                                         (push full-scan pre-tests)))
                                   ;; key-v / val-v are already private temps populated in pre-tests!
                                   (let ((src (if is-key key-v val-v)))
                                     (push (%loop-dvar-assign var src (when (or typed-var dvar-decls) var-type))
                                           driver-assignments))
                                   (when using-var
                                     (push (%loop-dvar-assign using-var
                                                              (if (%loop-kw-in using-kind '("HASH-KEY" "HASH-KEYS"))
                                                                  key-v val-v))
                                           driver-assignments)))))
                              ((%loop-kw-in what '("SYMBOL" "SYMBOLS" "PRESENT-SYMBOL" "PRESENT-SYMBOLS"
                                                   "EXTERNAL-SYMBOL" "EXTERNAL-SYMBOLS"))
                               (let ((ext-only (%loop-kw-in what '("EXTERNAL-SYMBOL" "EXTERNAL-SYMBOLS")))
                                     (pres-only (%loop-kw-in what '("PRESENT-SYMBOL" "PRESENT-SYMBOLS")))
                                     (pkg-raw (gensym "LPR-"))
                                     (pkg-v (gensym "LPKG-"))
                                     (ext-ht (gensym "LEXT-"))
                                     (int-ht (gensym "LINT-"))
                                     (has-ext (gensym "LHE-"))
                                     (has-int (gensym "LHI-"))
                                     (no-sf (gensym "LNSF-"))
                                     (ext-keys (gensym "LEK-"))
                                     (ext-mask (gensym "LEM-"))
                                     (int-keys (gensym "LIK-"))
                                     (int-mask (gensym "LIM-"))
                                     (keys-v (gensym "LPKEYS-"))
                                     (vals-v (gensym "LPVALS-"))
                                     (end-v (gensym "LPEND-"))
                                     (idx-v (gensym "LPIDX-"))
                                     (phase-v (gensym "LPPH-"))
                                     (uses-v (gensym "LPUSES-"))
                                     (scan-lbl (gensym "LPSCAN-"))
                                     (hit-lbl (gensym "LPHIT-"))
                                     (k-v (gensym "LPK-"))
                                     (sym-v (gensym "LPSYM-")))
                                 (add-binding pkg-v `(let ((,pkg-raw ,target))
                                                       (if (%otherp-wt ,pkg-raw 22) ,pkg-raw (%pkg-designator ,pkg-raw))))
                                 (add-binding ext-ht `(%obj-ref ,pkg-v 3))
                                 (add-binding has-ext `(not (eq (%obj-ref ,ext-ht 1) 0)))
                                 (add-binding ext-keys `(%obj-ref ,ext-ht 3))
                                 (unless ext-only
                                   (add-binding int-ht `(%obj-ref ,pkg-v 2))
                                   (add-binding has-int `(not (eq (%obj-ref ,int-ht 1) 0)))
                                   (add-binding int-keys `(%obj-ref ,int-ht 3))
                                   (add-binding phase-v 0)
                                   (push `(type fixnum ,phase-v) loop-decls))
                                 (unless (or ext-only pres-only)
                                   (add-binding ext-mask `(the fixnum (%obj-ref ,ext-ht 8)))
                                   (add-binding int-mask `(the fixnum (%obj-ref ,int-ht 8)))
                                   (push `(type fixnum ,ext-mask ,int-mask) loop-decls)
                                   (add-binding uses-v `(%obj-ref ,pkg-v 4))
                                   (add-binding no-sf `(and ,uses-v (%pkg-no-shadow-or-foreign-p ,pkg-v))))
                                 (add-binding keys-v ext-keys)
                                 (add-binding vals-v `(%obj-ref ,ext-ht 4))
                                 (add-binding end-v `(if ,has-ext (the fixnum (%hdr-data ,keys-v)) 0))
                                 (add-binding idx-v 0)
                                 (push `(type fixnum ,end-v ,idx-v) loop-decls)
                                 (dolist (v (%loop-dvar-vars var))
                                   (register-user-var v)
                                   (push (list v nil) driver-bindings))
                                 (push
                                  `(locally (declare (optimize (speed 3) (safety 0)))
                                     (tagbody
                                      ,scan-lbl
                                        (when (>= ,idx-v ,end-v)
                                          ,(cond
                                             (ext-only '(go %loop-end))
                                             (pres-only
                                              `(if (= ,phase-v 0)
                                                   (progn
                                                     (setq ,phase-v 1
                                                           ,keys-v ,int-keys
                                                           ,vals-v (%obj-ref ,int-ht 4)
                                                           ,end-v (if ,has-int (the fixnum (%hdr-data ,keys-v)) 0)
                                                           ,idx-v 0)
                                                     (go ,scan-lbl))
                                                   (go %loop-end)))
                                             (t
                                              `(cond
                                                 ((= ,phase-v 0)
                                                  (setq ,phase-v 1
                                                        ,keys-v ,int-keys
                                                        ,vals-v (%obj-ref ,int-ht 4)
                                                        ,end-v (if ,has-int (the fixnum (%hdr-data ,keys-v)) 0)
                                                        ,idx-v 0)
                                                  (go ,scan-lbl))
                                                 (,uses-v
                                                  (let* ((up (car ,uses-v))
                                                         (ht (%obj-ref up 3)))
                                                    (setq ,uses-v (cdr ,uses-v)
                                                          ,phase-v 2)
                                                    (unless (eq (%obj-ref ht 1) 0)
                                                      (setq ,keys-v (%obj-ref ht 3)
                                                            ,vals-v (%obj-ref ht 4)
                                                            ,end-v (the fixnum (%hdr-data ,keys-v))
                                                            ,idx-v 0)))
                                                  (go ,scan-lbl))
                                                 (t (go %loop-end))))))
                                        (let ((,k-v (%svref ,keys-v ,idx-v)))
                                          (setq ,idx-v (+ ,idx-v 1))
                                          (when (and (%otherp ,k-v)
                                                     ,@(unless (or ext-only pres-only)
                                                         `((or (< ,phase-v 2)
                                                               (and ,no-sf
                                                                    (let ((,sym-v (%svref ,vals-v (- ,idx-v 1))))
                                                                      (and (not (null ,sym-v))
                                                                           (not (eq (%sym-pkg ,sym-v) ,pkg-v)))))
                                                               (and (or (not ,has-ext) (%pkg-key-absent-p ,k-v ,ext-ht ,ext-keys ,ext-mask))
                                                                    (or (not ,has-int) (%pkg-key-absent-p ,k-v ,int-ht ,int-keys ,int-mask)))))))
                                            (go ,hit-lbl)))
                                        (go ,scan-lbl)
                                      ,hit-lbl))
                                  pre-tests)
                                 (if (or parallelp (%loop-kw-p (peek) "AND"))
                                     (assign-driver var `(%svref ,vals-v (- ,idx-v 1)))
                                     (push (%loop-dvar-assign var `(%svref ,vals-v (- ,idx-v 1))) driver-assignments))))
                              (t (error "LOOP: unsupported BEING ~S" what))))))

                       ;; Numeric FOR: FROM/UPFROM/DOWNFROM/TO/UPTO/BELOW/DOWNTO/ABOVE/BY
                       ((and (symbolp prep) (gethash (symbol-name prep) *%loop-num-preps*))
                        (let ((start-var nil)
                              (lim-var nil)
                              (stp-var nil)
                              (end-kind nil)
                              (dir :up)
                              (prep-bindings nil))
                          (flet ((bind-num (expr prefix)
                                   (if (numberp expr)
                                       expr
                                       (let ((g (make-symbol prefix)))
                                         (push (list g expr) prep-bindings)
                                         g))))
                            (flet ((handle-num-kw (ntag)
                                     (let ((expr (next)))
                                       (case ntag
                                         (:from (setq start-var (bind-num expr "LSTART")))
                                         (:downfrom (setq start-var (bind-num expr "LSTART") dir :down))
                                         ((:to :below) (setq lim-var (bind-num expr "LLIM") end-kind ntag))
                                         ((:downto :above) (setq lim-var (bind-num expr "LLIM") end-kind ntag dir :down))
                                         (:by (setq stp-var (bind-num expr "LSTEP")))))))
                              (handle-num-kw (gethash (symbol-name prep) *%loop-num-preps*))
                              (tagbody
                               nlp
                                 (let* ((pk (peek))
                                        (nt (and (symbolp pk) (gethash (symbol-name pk) *%loop-num-preps*))))
                                   (when nt
                                     (next)
                                     (handle-num-kw nt)
                                     (go nlp))))))
                          ;; Bind preposition temps in exact left-to-right source order!
                          (dolist (pb (nreverse prep-bindings))
                            (add-binding (first pb) (second pb)))
                          (let* ((cnt-var (make-symbol "LNUM"))
                                 (sv (or stp-var 1))
                                 (num-type
                                   (when (and var-type
                                              (or (member var-type '(fixnum double-float long-float
                                                                     single-float short-float bit)
                                                          :test #'eq)
                                                  (and (consp var-type) (consp (cdr var-type)) (null (cddr var-type))
                                                       (or (and (member (car var-type) '(unsigned-byte signed-byte))
                                                                (integerp (second var-type))
                                                                (<= 1 (second var-type) 64))
                                                           (and (eq (car var-type) 'mod)
                                                                (integerp (second var-type))
                                                                (<= 1 (second var-type) #.(ash 1 64)))))
                                                  (and (consp var-type) (eq (car var-type) 'integer)
                                                       (consp (cdr var-type)) (consp (cddr var-type))
                                                       (null (cdddr var-type))
                                                       (integerp (second var-type)) (integerp (third var-type))
                                                       (>= (second var-type) most-negative-fixnum)
                                                       (<= (third var-type) most-positive-fixnum)))
                                              (let ((eff-init (if start-var start-var
                                                                  (cond
                                                                    ((member var-type '(double-float long-float)) 0.0d0)
                                                                    ((member var-type '(single-float short-float)) 0.0f0)
                                                                    (t 0)))))
                                                (or (symbolp eff-init) (typep eff-init var-type)))
                                              (or (symbolp sv)
                                                  (typep sv var-type)
                                                  (and (null stp-var)
                                                       (member var-type '(double-float long-float
                                                                          single-float short-float)))))
                                     var-type))
                                 (cnt-type
                                   (cond
                                     ((null num-type) nil)
                                     ((member num-type '(fixnum double-float long-float
                                                         single-float short-float))
                                      num-type)
                                     ((eq num-type 'bit) 'fixnum)
                                     ((consp num-type)
                                      (case (car num-type)
                                        (unsigned-byte
                                         (if (<= (second num-type) 61)
                                             'fixnum
                                             (when (eq dir :up) '(unsigned-byte 64))))
                                        (signed-byte
                                         (if (<= (second num-type) 62) 'fixnum '(signed-byte 64)))
                                        (mod
                                         (if (<= (second num-type) #.(ash 1 61))
                                             'fixnum
                                             (when (eq dir :up) '(unsigned-byte 64))))
                                        (integer
                                         (when (and (> (second num-type) most-negative-fixnum)
                                                    (< (third num-type) most-positive-fixnum))
                                           'fixnum))))))
                                 (init-v (if start-var start-var
                                             (cond
                                               ((member num-type '(double-float long-float)) 0.0d0)
                                               ((member num-type '(single-float short-float)) 0.0f0)
                                               (t 0)))))
                            (add-binding cnt-var init-v)
                            (when cnt-type
                              (push `(type ,cnt-type ,cnt-var) loop-decls))
                            (when (and var (symbolp var))
                              (register-user-var var)
                              (push (list var init-v) driver-bindings)
                              (when num-type
                                (push `(type ,num-type ,var) loop-decls)))
                            (when lim-var
                              (let ((cmp (cond
                                           ((and (eq dir :down) (eq end-kind :to)) `(< ,cnt-var ,lim-var))
                                           ((eq end-kind :to)     `(> ,cnt-var ,lim-var))
                                           ((eq end-kind :below)  `(>= ,cnt-var ,lim-var))
                                           ((eq end-kind :downto) `(< ,cnt-var ,lim-var))
                                           ((eq end-kind :above)  `(<= ,cnt-var ,lim-var)))))
                                (push `(when ,cmp (go %loop-end)) driver-limits)))
                            (when (and var (symbolp var))
                              ;; cnt-var is already a private temp stepped at end of iteration!
                              (push `(setq ,var ,cnt-var) driver-assignments))
                            (push (if (eq dir :down)
                                      `(setq ,cnt-var (- ,(or var cnt-var) ,sv))
                                      `(setq ,cnt-var (+ ,(or var cnt-var) ,sv)))
                                  step-forms))))

                       (t (error 'simple-program-error
                                 :format-control "LOOP: unsupported FOR preposition ~S"
                                 :format-arguments (list prep)))))))

               (parse-top-clauses ()
                 (tagbody
                  clp
                    (when (null cur) (return-from parse-top-clauses))
                    (let* ((kw (peek))
                           (tag (and (symbolp kw) (gethash (symbol-name kw) *%loop-action-kws*))))
                      (case tag
                        (:named
                         (next)
                         (setq block-name (next)))

                        (:with
                         (next)
                         ;; Parse WITH ... AND ... in parallel!
                         (let ((group nil))
                           (tagbody
                            wlp
                              (let ((wvar (next)))
                                (multiple-value-bind (ts rem) (%loop-parse-type cur)
                                  (setq cur rem)
                                  (let* ((has-init (%loop-kw-p (peek) "="))
                                         (winit (if has-init (progn (next) (next)) nil)))
                                    (push (list wvar ts has-init winit) group))))
                              (when (%loop-kw-p (peek) "AND")
                                (next)
                                (go wlp)))
                           (setq group (nreverse group))
                           (flet ((bind-with-item (wvar ts has-init val-expr need-anon-p)
                                    (cond
                                      ((not has-init)
                                       (dolist (pair (%loop-dvar-typed-bindings wvar ts))
                                         (add-binding (car pair) (cadr pair)))
                                       (dolist (decl (%loop-dvar-type-decls wvar ts t))
                                         (push decl loop-decls)))
                                      ((symbolp wvar)
                                       (when (or wvar need-anon-p)
                                         (add-binding (or wvar (gensym "LWITH-")) val-expr)
                                         (when (and ts wvar) (push `(type ,ts ,wvar) loop-decls))))
                                      (t
                                       (dolist (pair (%loop-dvar-bindings wvar val-expr ts))
                                         (add-binding (car pair) (cadr pair)))
                                       (when ts
                                         (dolist (decl (%loop-dvar-type-decls wvar ts nil))
                                           (push decl loop-decls)))))))
                             (if (null (cdr group))
                                 (destructuring-bind (wvar ts has-init winit) (car group)
                                   (dolist (v (%loop-dvar-vars wvar)) (register-user-var v))
                                   (bind-with-item wvar ts has-init winit t))
                                 (let ((temps nil))
                                   (dolist (item group)
                                     (destructuring-bind (wvar ts has-init winit) item
                                       (dolist (v (%loop-dvar-vars wvar)) (register-user-var v))
                                       (if has-init
                                           (let ((g (gensym "LWITH-")))
                                             (add-binding g winit)
                                             (push (list wvar ts t g) temps))
                                           (push (list wvar ts nil nil) temps))))
                                   (dolist (item (nreverse temps))
                                     (destructuring-bind (wvar ts has-init g) item
                                       (bind-with-item wvar ts has-init g nil))))))))

                        (:for
                         (next)
                         (parse-for-clause)
                         (tagbody
                          flp
                            (when (%loop-kw-p (peek) "AND")
                              (next)
                              (parse-for-clause t)
                              (go flp)))
                         (setq bindings (nconc driver-bindings bindings)
                               pre-tests (nconc driver-limits driver-assignments pre-tests)
                               driver-limits nil
                               driver-bindings nil
                               driver-assignments nil))

                        (:repeat
                         (next)
                         (let ((cnt (gensym "LREP-"))
                               (rep-expr (next)))
                           (add-binding cnt rep-expr)
                           (when (and (integerp rep-expr)
                                      (<= most-negative-fixnum rep-expr most-positive-fixnum))
                             (push `(type fixnum ,cnt) loop-decls))
                           (push `(when (<= ,cnt 0) (go %loop-end)) pre-tests)
                           (push `(setq ,cnt (- ,cnt 1)) step-forms)))

                        (:initially
                         (next)
                         (tagbody
                          ilp
                            (when (and cur (not (%loop-clause-start-p (peek))))
                              (push (next) initially)
                              (go ilp))))

                        (:finally
                         (next)
                         (if (%loop-kw-p (peek) "RETURN")
                             (progn (next) (push `(return-from ,block-name ,(next)) finally))
                             (tagbody
                              fnlp
                                (when (and cur (not (%loop-clause-start-p (peek))))
                                  (push (next) finally)
                                  (go fnlp)))))

                        (:while
                         (next)
                         (add-body-test `(unless ,(next) (go %loop-end))))

                        (:until
                         (next)
                         (add-body-test `(when ,(next) (go %loop-end))))

                        (otherwise
                         (push (parse-action-clause) body-forms))))
                    (go clp))))

        (parse-top-clauses))))

    ;; Resolve named minmax-split candidates before emission
    (let ((minmax-commits nil))
      (when named-minmax-candidates
        (let ((split-set nil))
          (dolist (cand named-minmax-candidates)
            (let ((v (first cand)) (seen (second cand)) (df-v (third cand)))
              (if (and (not (some (lambda (f) (%loop-form-mentions-sym-p f v)) initially))
                       (not (some (lambda (b) (%loop-form-mentions-sym-p (second b) v)) bindings))
                       (not (some (lambda (f) (%loop-form-mentions-sym-p f v)) pre-tests))
                       (not (some (lambda (f) (%loop-form-mentions-sym-p f v)) step-forms))
                       (not (some (lambda (f) (%loop-form-mentions-sym-skip-minmax-p f v)) body-forms)))
                  (progn
                    (push v split-set)
                    (push (list df-v 0.0d0) bindings)
                    (push `(type double-float ,df-v) loop-decls)
                    (push (list seen 0) bindings)
                    (push `(type fixnum ,seen) loop-decls)
                    (push `(when (= ,seen 1) (setq ,v ,df-v)) minmax-commits))
                  (push (list seen nil) bindings))))
          (setq body-forms (mapcar (lambda (f) (%loop-rewrite-named-minmax f split-set)) body-forms))))
      ;; Emit final expanded code
      (let* ((raw-tests (nreverse pre-tests))
             (raw-main-tests (member first-body-test raw-tests :test #'eq))
             (pre-body-tests (ldiff raw-tests raw-main-tests))
             (hoisted-lets nil)
             (non-hoisted nil)
             (default-result
               (cond
                 ((null default-acc) nil)
                 ((member (first default-acc) '(:collect :append :nconc)) `(cdr ,(second default-acc)))
                 ((member (first default-acc) '(:maximize :minimize))
                  (if (fourth default-acc)
                      `(cond ((= ,(third default-acc) 1) ,(fourth default-acc))
                             ((= ,(third default-acc) 2) ,(second default-acc))
                             (t nil))
                      `(if ,(third default-acc) ,(second default-acc) nil)))
                 ((eq (first default-acc) :bool) t)
                 (t (second default-acc)))))
        (dolist (m (nreverse across-body-lets))
          (let ((v (second m)))
            (if (and (not (some (lambda (f) (%loop-form-mentions-sym-p f v)) initially))
                     (not (some (lambda (f) (%loop-form-mentions-sym-p f v)) finally))
                     (not (some (lambda (b) (%loop-form-mentions-sym-p (second b) v)) bindings))
                     (not (some (lambda (f) (%loop-form-mentions-sym-p f v)) step-forms))
                     (not (some (lambda (f)
                                  (and (not (and (consp f) (or (eq (car f) :%across-assign)
                                                               (eq (car f) :%across-commit))))
                                       (%loop-form-mentions-sym-p f v)))
                                pre-body-tests)))
                (push m hoisted-lets)
                (progn
                  (push m non-hoisted)
                  (push (list v (%loop-default-init-for-type (fourth m))) bindings)
                  (when (fifth m)
                    (push (list (eighth m) nil) bindings))
                  (when (%loop-declarable-type-p (fourth m))
                    (push `(type ,(fourth m) ,v) loop-decls))))))
        (setq hoisted-lets (nreverse hoisted-lets))
        (let* ((tests (if (or hoisted-lets non-hoisted)
                          (let ((out nil))
                            (dolist (f raw-tests (nreverse out))
                              (cond
                                ((member f hoisted-lets :test #'eq) nil)
                                ((and (consp f) (eq (car f) :%across-commit))
                                 (unless (member (second f) hoisted-lets :test #'eq)
                                   (push `(setq ,(second (second f)) ,(eighth (second f))) out)))
                                ((member f non-hoisted :test #'eq)
                                 (if (fifth f)
                                     (push `(setq ,(eighth f) ,(third f)) out)
                                     (push `(setq ,(second f) ,(third f)) out)))
                                (t (push f out)))))
                          raw-tests))
               (main-tests (member first-body-test tests :test #'eq))
               (top-tests (ldiff tests main-tests))
               (rev-initially (when initially (nreverse initially)))
               (hoist-initially-p
                 (and rev-initially
                      (not (some (lambda (f) (%loop-form-mentions-sym-p f 'setq)) top-tests))
                      (not (some (lambda (u)
                                   (and (some (lambda (f) (%loop-form-mentions-sym-p f u)) top-tests)
                                        (some (lambda (f) (%loop-form-mentions-sym-p f u)) rev-initially)))
                                 user-vars))))
               (state-initially-p (and rev-initially (not hoist-initially-p)))
               (init-state (when state-initially-p (gensym "LINITIAL-")))
               (exhausted (when state-initially-p (gensym "LEXHAUSTED-")))
               (iter-body `(,@main-tests ,@(nreverse body-forms)))
               (rev-steps (nreverse step-forms))
               (hoist-decls (let ((ds nil))
                              (dolist (m hoisted-lets (nreverse ds))
                                (when (%loop-declarable-type-p (fourth m))
                                  (push `(type ,(fourth m) ,(second m)) ds)))))
               (spec-f64-p (and hoisted-lets (<= (length hoisted-lets) 3)
                                (or (null rev-initially)
                                    (and hoist-initially-p (%loop-small-simple-form-p rev-initially 32)))
                                (consp env) (eq (car env) :%col-env)
                                (every (lambda (m)
                                         (member (fourth m) '(nil double-float long-float float real number t)
                                                 :test #'eq))
                                       hoisted-lets)
                                (%loop-small-simple-form-p top-tests 32)
                                (%loop-small-simple-form-p iter-body 256)
                                (%loop-small-simple-form-p rev-steps 24)))
               (spec-ht-p (and ht-scan-spec (= for-count 1)
                               (not spec-f64-p)
                               (not state-initially-p)
                               (or (null rev-initially)
                                   (and hoist-initially-p (%loop-small-simple-form-p rev-initially 32)))
                               (%loop-small-simple-form-p iter-body 256)
                               (%loop-small-simple-form-p rev-steps 24)))
               (resolved-top-tests
                 (if (and ht-scan-spec (not spec-ht-p))
                     (mapcar (lambda (f) (if (eq f ht-scan-spec) (sixth ht-scan-spec) f)) top-tests)
                     top-tests)))
          `(block ,block-name
           (let* (,@(nreverse bindings) ,@(when state-initially-p `((,init-state :start))))
             ,@(when loop-decls `((declare ,@(nreverse loop-decls))))
             ,(cond
                (spec-ht-p
                 (let ((dense-top (mapcar (lambda (f) (if (eq f ht-scan-spec) (fourth ht-scan-spec) f)) top-tests))
                       (slow-top  (mapcar (lambda (f) (if (eq f ht-scan-spec) (fifth ht-scan-spec) f)) top-tests)))
                   `(if (not (or ,(second ht-scan-spec) ,(third ht-scan-spec)))
                        (tagbody
                          ,@(when hoist-initially-p rev-initially)
                         %loop-next
                           ,@dense-top
                           ,@iter-body
                           ,@rev-steps
                           (go %loop-next)
                         %loop-end)
                        (tagbody
                          ,@(when hoist-initially-p rev-initially)
                         %loop-next
                           ,@slow-top
                           ,@iter-body
                           ,@rev-steps
                           (go %loop-next)
                         %loop-end))))
                (spec-f64-p
                 `(if (and ,@(mapcar (lambda (m) `(%otherp-wt ,(sixth m) 12)) hoisted-lets))
                      (tagbody
                        ,@(when hoist-initially-p rev-initially)
                       %loop-next
                         ,@resolved-top-tests
                         (let ,(mapcar (lambda (m) `(,(second m) (%raw-f64-ref ,(sixth m) ,(seventh m)))) hoisted-lets)
                           (declare (type double-float ,@(mapcar #'second hoisted-lets)))
                           ,@iter-body)
                         ,@rev-steps
                         (go %loop-next)
                       %loop-end)
                      (tagbody
                        ,@(when hoist-initially-p rev-initially)
                       %loop-next
                         ,@resolved-top-tests
                         (let ,(mapcar (lambda (m) (list (second m) (third m))) hoisted-lets)
                           ,@(when hoist-decls `((declare ,@hoist-decls)))
                           ,@iter-body)
                         ,@rev-steps
                         (go %loop-next)
                       %loop-end)))
                (t
                 `(tagbody
                    ,@(when hoist-initially-p rev-initially)
                   %loop-next
                     ,@resolved-top-tests
                     ,@(when state-initially-p `((when ,init-state (go %loop-initially)) %loop-body))
                     ,@(if hoisted-lets
                           `((let ,(mapcar (lambda (m) (list (second m) (third m))) hoisted-lets)
                               ,@(when hoist-decls `((declare ,@hoist-decls)))
                               ,@iter-body))
                           iter-body)
                     ,@rev-steps
                     (go %loop-next)
                   %loop-end
                     ,@(when state-initially-p
                         `((unless ,init-state (go %loop-done))
                           (setq ,init-state :exhausted)
                           %loop-initially
                           (let ((,exhausted (eq ,init-state :exhausted)))
                             (setq ,init-state nil)
                             ,@rev-initially
                             (unless ,exhausted (go %loop-body)))
                           %loop-done)))))
             ,@(nreverse minmax-commits)
             ,@(nreverse finally)
             ,default-result)))))))

) ; end eval-when

(defmacro loop (&rest forms &environment env)
  (%expand-loop forms env))

(defmacro loop-finish ()
  '(go %loop-end))
