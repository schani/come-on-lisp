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

(defun %loop-kw-p (x name)
  (and (symbolp x) (string-equal (symbol-name x) name)))

(defun %loop-kw-in (x names)
  (and (symbolp x)
       (let ((sn (symbol-name x)))
         (some (lambda (n) (string-equal sn n)) names))))

(defun %loop-clause-start-p (x)
  (%loop-kw-in x '("NAMED" "WITH" "FOR" "AS" "REPEAT" "WHILE" "UNTIL"
                   "ALWAYS" "NEVER" "THEREIS" "WHEN" "UNLESS" "IF" "ELSE" "END" "AND"
                   "COLLECT" "COLLECTING" "APPEND" "APPENDING" "NCONC" "NCONCING"
                   "COUNT" "COUNTING" "SUM" "SUMMING" "MAXIMIZE" "MAXIMIZING"
                   "MINIMIZE" "MINIMIZING" "DO" "DOING" "RETURN" "INITIALLY" "FINALLY")))

(defun %loop-dvar-vars (pat)
  "Collect all variable symbols in destructuring pattern PAT (ignoring NIL)."
  (cond
    ((null pat) nil)
    ((symbolp pat) (list pat))
    ((consp pat) (append (%loop-dvar-vars (car pat)) (%loop-dvar-vars (cdr pat))))
    (t nil)))

(defun %loop-dvar-bindings (pat val-expr)
  "Return a list of (var init) bindings for LET* destructuring PAT from VAL-EXPR."
  (cond
    ((null pat) nil)
    ((symbolp pat) (list (list pat val-expr)))
    ((consp pat)
     (let ((g (gensym "LD-")))
       (append (list (list g val-expr))
               (%loop-dvar-bindings (car pat) `(when (consp ,g) (car ,g)))
               (%loop-dvar-bindings (cdr pat) `(when (consp ,g) (cdr ,g))))))
    (t nil)))

(defun %loop-dvar-assign (pat val-expr)
  "Return a form assigning VAL-EXPR to destructuring pattern PAT."
  (cond
    ((null pat) nil)
    ((symbolp pat) `(setq ,pat ,val-expr))
    ((consp pat)
     (let ((g (gensym "LD-")))
       `(let ((,g ,val-expr))
          ,@(when (car pat) (list (%loop-dvar-assign (car pat) `(car ,g))))
          ,@(when (cdr pat) (list (%loop-dvar-assign (cdr pat) `(cdr ,g)))))))
    (t nil)))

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

(defun %loop-parse-type (rest)
  "Return (values type-spec remaining-tokens)."
  (cond
    ((and (consp rest) (%loop-kw-p (car rest) "OF-TYPE"))
     (values (cadr rest) (cddr rest)))
    ((and (consp rest) (consp (car rest)))
     (values (car rest) (cdr rest)))
    ((and (consp rest) (%loop-kw-in (car rest) '("FIXNUM" "FLOAT" "T" "NIL" "INTEGER" "DOUBLE-FLOAT" "SINGLE-FLOAT")))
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
        (finally nil)       ; list of forms
        (default-acc nil)   ; (kind var tail-var-or-nil)
        (named-accs nil)    ; alist of (var . (kind var tail-var-or-nil))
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
             (if into-var
                 (let ((found (assoc into-var named-accs)))
                   (if found
                       (progn
                         (unless (eq (acc-group (first (cdr found))) (acc-group kind))
                           (error 'simple-program-error
                                  :format-control "Incompatible LOOP accumulation clauses into ~S: ~S and ~S"
                                  :format-arguments (list into-var (first (cdr found)) kind)))
                         (cdr found))
                       (let* ((tail (when (member kind '(:collect :append :nconc :maximize :minimize))
                                      (gensym "LTAIL-")))
                              (init (cond ((member kind '(:sum :count :maximize :minimize))
                                           (if (and type (subtypep type 'float)) (coerce 0 type) 0))
                                          (t nil)))
                              (entry (list kind into-var tail)))
                         (register-user-var into-var)
                         (push (list into-var init) bindings)
                         (when tail (push (list tail nil) bindings))
                         (push (cons into-var entry) named-accs)
                         entry)))
                 (if default-acc
                     (progn
                       (unless (eq (acc-group (first default-acc)) (acc-group kind))
                         (error 'simple-program-error
                                :format-control "Incompatible LOOP accumulation clauses: ~S and ~S"
                                :format-arguments (list (first default-acc) kind)))
                       default-acc)
                     (let* ((v (gensym "LACC-"))
                            (tail (when (member kind '(:collect :append :nconc :maximize :minimize))
                                    (gensym "LTAIL-")))
                            (init (cond ((member kind '(:sum :count :maximize :minimize))
                                           (if (and type (subtypep type 'float)) (coerce 0 type) 0))
                                        (t nil)))
                            (entry (list kind v tail)))
                       (let ((list-acc (eq (acc-group kind) :list)))
                         (push (list v (if list-acc '(cons nil nil) init)) bindings)
                         (when tail (push (list tail (when list-acc v)) bindings)))
                       (setq default-acc entry)
                       entry)))))

      (let ((cond-it-var nil)
            (cond-it-used nil))
      (labels ((resolve-it (expr)
                 (if (and cond-it-var (%loop-kw-p expr "IT"))
                     (progn (setq cond-it-used t) cond-it-var)
                     expr))
               (link-chunk (into head tail chunk)
                 (if into
                     `(if ,tail (rplacd ,tail ,chunk) (setq ,head ,chunk))
                     `(rplacd ,tail ,chunk)))
               (parse-action-clause ()
                 "Parse a single body/accumulation/conditional clause and return a Lisp form."
                 (let ((kw (next)))
                   (cond
                     ;; DO / DOING
                     ((%loop-kw-in kw '("DO" "DOING"))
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
                     ((%loop-kw-p kw "RETURN")
                      `(return-from ,block-name ,(resolve-it (next))))

                     ;; COLLECT / COLLECTING
                     ((%loop-kw-in kw '("COLLECT" "COLLECTING"))
                      (let* ((expr (resolve-it (next)))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc :collect into))
                             (head (second acc))
                             (tail (third acc))
                             (cell (gensym "LC-")))
                        `(let ((,cell (cons ,expr nil)))
                           ,(link-chunk into head tail cell)
                           (setq ,tail ,cell))))

                     ((%loop-kw-in kw '("APPEND" "APPENDING" "NCONC" "NCONCING"))
                      (let* ((expr (resolve-it (next)))
                             (copy (%loop-kw-in kw '("APPEND" "APPENDING")))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc (if copy :append :nconc) into))
                             (head (second acc)) (tail (third acc))
                             (chunk (gensym "CHUNK")) (end (gensym "END")))
                        (if (and (consp expr) (eq (car expr) 'list)
                                 (consp env) (eq (car env) :%col-env)
                                 (not (member 'list (second env)))
                                 (not (assoc 'list (caddr env))))
                            (when (cdr expr)
                              `(let* ((,end nil)
                                      (,chunk (list* ,@(butlast (cdr expr))
                                                     (setq ,end (list ,(car (last expr)))))))
                                 ,(link-chunk into head tail chunk)
                                 (setq ,tail ,end)))
                            `(let ((,chunk ,(if copy `(copy-list ,expr) expr)))
                               (when ,chunk
                                 ,(link-chunk into head tail chunk)
                                 (setq ,tail (last ,chunk)))))))

                     ;; COUNT / COUNTING
                     ((%loop-kw-in kw '("COUNT" "COUNTING"))
                      (let* ((expr (resolve-it (next)))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc :count into (%loop-parse-type cur)))
                             (v (second acc)))
                        (setq cur (%loop-maybe-skip-type cur))
                        `(when ,expr (setq ,v (+ ,v 1)))))

                     ;; SUM / SUMMING
                     ((%loop-kw-in kw '("SUM" "SUMMING"))
                      (let* ((expr (resolve-it (next)))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc :sum into (%loop-parse-type cur)))
                             (v (second acc)))
                        (setq cur (%loop-maybe-skip-type cur))
                        `(setq ,v (+ ,v ,expr))))

                     ;; MAXIMIZE / MAXIMIZING
                     ((%loop-kw-in kw '("MAXIMIZE" "MAXIMIZING"))
                      (let* ((expr (resolve-it (next)))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc :maximize into))
                             (v (second acc))
                             (seen (third acc))
                             (g (gensym "LMX-")))
                        (setq cur (%loop-maybe-skip-type cur))
                        `(let ((,g ,expr))
                           (when (or (null ,seen) (> ,g ,v))
                             (setq ,v ,g ,seen t)))))

                     ;; MINIMIZE / MINIMIZING
                     ((%loop-kw-in kw '("MINIMIZE" "MINIMIZING"))
                      (let* ((expr (resolve-it (next)))
                             (into (when (%loop-kw-p (peek) "INTO") (next) (next)))
                             (acc (ensure-acc :minimize into))
                             (v (second acc))
                             (seen (third acc))
                             (g (gensym "LMN-")))
                        (setq cur (%loop-maybe-skip-type cur))
                        `(let ((,g ,expr))
                           (when (or (null ,seen) (< ,g ,v))
                             (setq ,v ,g ,seen t)))))

                     ;; ALWAYS / NEVER / THEREIS
                     ((%loop-kw-p kw "ALWAYS")
                      (let ((expr (next)))
                        (when (and default-acc (not (member (first default-acc) '(:bool :bool-nil))))
                          (error 'simple-program-error
                                 :format-control "Incompatible LOOP accumulation clauses: ~S and ALWAYS"
                                 :format-arguments (list (first default-acc))))
                        (setq default-acc (list :bool nil nil))
                        `(unless ,expr (return-from ,block-name nil))))

                     ((%loop-kw-p kw "NEVER")
                      (let ((expr (next)))
                        (when (and default-acc (not (member (first default-acc) '(:bool :bool-nil))))
                          (error 'simple-program-error
                                 :format-control "Incompatible LOOP accumulation clauses: ~S and NEVER"
                                 :format-arguments (list (first default-acc))))
                        (setq default-acc (list :bool nil nil))
                        `(when ,expr (return-from ,block-name nil))))

                     ((%loop-kw-p kw "THEREIS")
                      (let ((expr (next))
                            (g (gensym "LTH-")))
                        (when (and default-acc (not (member (first default-acc) '(:bool :bool-nil))))
                          (error 'simple-program-error
                                 :format-control "Incompatible LOOP accumulation clauses: ~S and THEREIS"
                                 :format-arguments (list (first default-acc))))
                        (unless default-acc
                          (setq default-acc (list :bool-nil nil nil)))
                        `(let ((,g ,expr))
                           (when ,g (return-from ,block-name ,g)))))

                     ;; WHEN / UNLESS / IF [ ... AND ... ] [ ELSE ... AND ... ] [ END ]
                     ((%loop-kw-in kw '("WHEN" "UNLESS" "IF"))
                      (let* ((test (next))
                             (prev-it-var cond-it-var)
                             (prev-it-used cond-it-used)
                             (it-var (gensym "LIT-"))
                             (my-it-used nil)
                             (then-forms nil)
                             (else-forms nil))
                        (setq cond-it-var it-var cond-it-used nil)
                        (push (parse-action-clause) then-forms)
                        (when cond-it-used (setq my-it-used t))
                        (setq cond-it-var nil)
                        (tagbody
                         tlp
                           (when (%loop-kw-p (peek) "AND")
                             (next)
                             (push (parse-action-clause) then-forms)
                             (go tlp)))
                        (when (%loop-kw-p (peek) "ELSE")
                          (next)
                          (setq cond-it-var it-var cond-it-used nil)
                          (push (parse-action-clause) else-forms)
                          (when cond-it-used (setq my-it-used t))
                          (setq cond-it-var nil)
                          (tagbody
                           elp
                             (when (%loop-kw-p (peek) "AND")
                               (next)
                               (push (parse-action-clause) else-forms)
                               (go elp))))
                        (setq cond-it-var prev-it-var cond-it-used prev-it-used)
                        (when (%loop-kw-p (peek) "END") (next))
                        (let ((then-code (if (= (length then-forms) 1)
                                             (car then-forms)
                                             `(progn ,@(nreverse then-forms))))
                              (else-code (cond
                                           ((null else-forms) nil)
                                           ((= (length else-forms) 1) (car else-forms))
                                           (t `(progn ,@(nreverse else-forms)))))
                              (test-ref (if my-it-used it-var test)))
                          (let ((branch
                                  (if (%loop-kw-p kw "UNLESS")
                                      (if else-code
                                          `(if ,test-ref ,else-code ,then-code)
                                          `(unless ,test-ref ,then-code))
                                      (if else-code
                                          `(if ,test-ref ,then-code ,else-code)
                                          `(when ,test-ref ,then-code)))))
                            (if my-it-used
                                `(let ((,it-var ,test)) ,branch)
                                branch)))))

                     ;; WHILE / UNTIL
                     ((%loop-kw-p kw "WHILE")
                      `(unless ,(next) (go %loop-end)))
                     ((%loop-kw-p kw "UNTIL")
                      `(when ,(next) (go %loop-end)))

                     (t (error 'simple-program-error :format-control "Unexpected LOOP clause ~S"
                               :format-arguments (list kw))))))

               (assign-driver (var expr)
                 (let ((temp (gensym "LDRIVER-")))
                   (add-binding temp nil)
                   (push `(setq ,temp ,expr) pre-tests)
                   (push (%loop-dvar-assign var temp) driver-assignments)))

               (parse-for-clause (&optional parallelp)
                 "Parse a single FOR/AS variable driver (supports AND parallel stepping)."
                 (let ((var (next)))
                   (setq cur (%loop-maybe-skip-type cur))
                   (let ((prep (next)))
                     (cond
                       ;; FOR v IN list [BY step-fn]
                       ((%loop-kw-p prep "IN")
                        (let* ((list-expr (next))
                               (has-by (%loop-kw-p (peek) "BY"))
                               (step-fn (when has-by (next) (next)))
                               (cell (gensym "LIN-")))
                          (add-binding cell list-expr)
                          (when has-by
                            (let ((fn (gensym "STEP-")))
                              (add-binding fn step-fn)
                              (setq step-fn fn)))
                          (dolist (v (%loop-dvar-vars var)) (register-user-var v))
                          (dolist (binding (%loop-dvar-bindings var `(car ,cell)))
                            (push binding driver-bindings))
                          (push `(when (null ,cell) (go %loop-end)) pre-tests)
                          (assign-driver var `(car ,cell))
                          (push (if has-by
                                    `(setq ,cell (funcall ,step-fn ,cell))
                                    `(setq ,cell (cdr ,cell)))
                                step-forms)))

                       ;; FOR v ON list [BY step-fn]
                       ((%loop-kw-p prep "ON")
                        (let* ((list-expr (next))
                               (has-by (%loop-kw-p (peek) "BY"))
                               (step-fn (when has-by (next) (next)))
                               (cell (gensym "LON-")))
                          (add-binding cell list-expr)
                          (when has-by
                            (let ((fn (gensym "STEP-")))
                              (add-binding fn step-fn)
                              (setq step-fn fn)))
                          (dolist (v (%loop-dvar-vars var))
                            (register-user-var v)
                            (push (list v nil) driver-bindings))
                          (if (or parallelp (%loop-kw-p (peek) "AND"))
                              (progn
                                (assign-driver var `(and (consp ,cell) ,cell))
                                (push `(unless (consp ,cell) (go %loop-end)) driver-limits))
                              (push `(if (consp ,cell)
                                         ,(%loop-dvar-assign var cell)
                                         (progn ,(%loop-dvar-assign var nil) (go %loop-end)))
                                    pre-tests))
                          (push (if has-by
                                    `(setq ,cell (funcall ,step-fn ,cell))
                                    `(setq ,cell (cdr ,cell)))
                                step-forms)))

                       ;; FOR v ACROSS vector
                       ((%loop-kw-p prep "ACROSS")
                        (let ((vec-expr (next))
                              (vv (gensym "LVEC-"))
                              (vsv (gensym "LSV-"))
                              (tag (gensym "LWT-"))
                              (vd (gensym "LD-"))
                              (vi (gensym "LIDX-"))
                              (vl (gensym "LLEN-")))
                          (add-binding vv vec-expr)
                          (add-binding vl `(length ,vv))
                          (add-binding tag `(if (%otherp ,vv) (%widetag-of ,vv) 0))
                          (add-binding vsv
                                       `(if (= ,tag 8)
                                            ,vv
                                            (if (and (= ,tag 20) (= (%hdr-data ,vv) 1)
                                                     (null (%obj-ref ,vv 3)))
                                                (let ((,vd (%obj-ref ,vv 0)))
                                                  (if (and (%otherp ,vd) (= (%widetag-of ,vd) 8))
                                                      ,vd
                                                      nil))
                                                nil)))
                          (add-binding vi 0)
                          (push `(type fixnum ,vi ,vl ,tag) loop-decls)
                          (dolist (v (%loop-dvar-vars var))
                            (register-user-var v)
                            (push (list v nil) driver-bindings))
                          (push `(when (>= ,vi ,vl) (go %loop-end)) pre-tests)
                          (assign-driver var
                                         `(cond (,vsv (svref ,vsv ,vi))
                                                ((= ,tag 9) (%box-char (%raw-u8-ref ,vv ,vi)))
                                                ((= ,tag 10) (%box-char (%raw-u32-ref ,vv ,vi)))
                                                (t (aref ,vv ,vi))))
                          (push `(setq ,vi (+ ,vi 1)) step-forms)))

                       ;; FOR v = init [THEN step]
                       ((%loop-kw-p prep "=")
                        (let* ((init-expr (next))
                               (has-then (%loop-kw-p (peek) "THEN"))
                               (step-expr (when has-then (next) (next)))
                               (first-flag (when has-then (gensym "LFIRST-")))
                               (init-fn (when has-then (gensym "LINIT-"))))
                          (dolist (v (%loop-dvar-vars var))
                            (register-user-var v)
                            (push (list v nil) driver-bindings))
                          (when has-then
                            (add-binding first-flag t)
                            (add-binding init-fn `(lambda () ,init-expr)))
                          (assign-driver var
                                         (if has-then
                                             `(if ,first-flag
                                                  (progn (setq ,first-flag nil) (funcall ,init-fn))
                                                  ,step-expr)
                                             init-expr))))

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
                                     (index (gensym "LINDEX-"))
                                     (entry (gensym "LENTRY-")))
                                 (add-binding ht-v `(let ((ht ,target))
                                                       (unless (hash-table-p ht)
                                                         (%type-error ht 'hash-table))
                                                       ht))
                                 (add-binding keys `(%obj-ref ,ht-v 3))
                                 (add-binding vals `(%obj-ref ,ht-v 4))
                                 (add-binding weak `(%obj-ref ,ht-v 10))
                                 (add-binding sparse `(%ht-sparse-iteration-p ,ht-v ,keys ,weak))
                                 (add-binding index -1)
                                 (add-binding entry nil)
                                 (push `(fixnum ,index) loop-decls)
                                 (dolist (v (%loop-dvar-vars var))
                                   (register-user-var v)
                                   (push (list v nil) driver-bindings))
                                 (when using-var
                                   (dolist (v (%loop-dvar-vars using-var))
                                     (register-user-var v)
                                     (push (list v nil) driver-bindings)))
                                 (push `(setq ,index (if ,sparse
                                                        (%ht-next-sparse-index ,keys (1+ ,index))
                                                        (%ht-next-index ,keys (1+ ,index) ,weak))) pre-tests)
                                 (push `(when (< ,index 0) (go %loop-end)) pre-tests)
                                 (push `(setq ,entry (%svref ,keys ,index)) pre-tests)
                                 (let ((key `(if ,weak (%inst-ref ,entry 0) ,entry))
                                       (value `(if ,weak (%inst-ref ,entry 1) (%svref ,vals ,index))))
                                   (assign-driver var (if is-key key value))
                                   (when using-var
                                     (assign-driver using-var
                                                    (if (%loop-kw-in using-kind '("HASH-KEY" "HASH-KEYS"))
                                                        key value))))))
                              ((%loop-kw-in what '("SYMBOL" "SYMBOLS" "PRESENT-SYMBOL" "PRESENT-SYMBOLS"
                                                   "EXTERNAL-SYMBOL" "EXTERNAL-SYMBOLS"))
                               (let ((syms-v (gensym "LSYMS-"))
                                     (ext-only (%loop-kw-in what '("EXTERNAL-SYMBOL" "EXTERNAL-SYMBOLS")))
                                     (pres-only (%loop-kw-in what '("PRESENT-SYMBOL" "PRESENT-SYMBOLS"))))
                                 (add-binding syms-v
                                              (cond
                                                (ext-only
                                                 `(let* ((%p (%pkg-designator ,target))
                                                         (%ss nil))
                                                    (maphash (lambda (%k %v) (declare (ignore %k)) (push %v %ss))
                                                             (%pkg-external %p))
                                                    %ss))
                                                (pres-only
                                                 `(let* ((%p (%pkg-designator ,target))
                                                         (%ss nil))
                                                    (maphash (lambda (%k %v) (declare (ignore %k)) (push %v %ss))
                                                             (%pkg-internal %p))
                                                    (maphash (lambda (%k %v) (declare (ignore %k)) (push %v %ss))
                                                             (%pkg-external %p))
                                                    %ss))
                                                (t
                                                 `(let* ((%p (%pkg-designator ,target))
                                                         (%ss nil)
                                                         (%seen (make-hash-table :test 'equal)))
                                                    (maphash (lambda (%k %v) (setf (gethash %k %seen) t) (push %v %ss))
                                                             (%pkg-external %p))
                                                    (maphash (lambda (%k %v)
                                                               (unless (gethash %k %seen)
                                                                 (setf (gethash %k %seen) t)
                                                                 (push %v %ss)))
                                                             (%pkg-internal %p))
                                                    (dolist (%up (package-use-list %p))
                                                      (maphash (lambda (%k %v)
                                                                 (unless (gethash %k %seen)
                                                                   (setf (gethash %k %seen) t)
                                                                   (push %v %ss)))
                                                               (%pkg-external %up)))
                                                    %ss))))
                                 (dolist (v (%loop-dvar-vars var))
                                   (register-user-var v)
                                   (push (list v nil) driver-bindings))
                                 (push `(when (null ,syms-v) (go %loop-end)) pre-tests)
                                 (assign-driver var `(car ,syms-v))
                                 (push `(setq ,syms-v (cdr ,syms-v)) step-forms)))
                              (t (error "LOOP: unsupported BEING ~S" what))))))

                       ;; Numeric FOR: FROM/UPFROM/DOWNFROM/TO/UPTO/BELOW/DOWNTO/ABOVE/BY
                       ((%loop-kw-in prep '("FROM" "UPFROM" "DOWNFROM" "TO" "UPTO" "BELOW" "DOWNTO" "ABOVE" "BY"))
                        (let ((start-var nil)
                              (lim-var nil)
                              (stp-var nil)
                              (end-kind nil)
                              (dir :up)
                              (prep-bindings nil))
                          (flet ((handle-num-kw (k)
                                   (let ((expr (next)))
                                     (cond
                                       ((%loop-kw-in k '("FROM" "UPFROM"))
                                        (let ((g (gensym "LSTART-")))
                                          (setq start-var g)
                                          (push (list g expr) prep-bindings)))
                                       ((%loop-kw-p k "DOWNFROM")
                                        (let ((g (gensym "LSTART-")))
                                          (setq start-var g dir :down)
                                          (push (list g expr) prep-bindings)))
                                       ((%loop-kw-in k '("TO" "UPTO"))
                                        (let ((g (gensym "LLIM-")))
                                          (setq lim-var g end-kind :to)
                                          (push (list g expr) prep-bindings)))
                                       ((%loop-kw-p k "BELOW")
                                        (let ((g (gensym "LLIM-")))
                                          (setq lim-var g end-kind :below)
                                          (push (list g expr) prep-bindings)))
                                       ((%loop-kw-p k "DOWNTO")
                                        (let ((g (gensym "LLIM-")))
                                          (setq lim-var g end-kind :downto dir :down)
                                          (push (list g expr) prep-bindings)))
                                       ((%loop-kw-p k "ABOVE")
                                        (let ((g (gensym "LLIM-")))
                                          (setq lim-var g end-kind :above dir :down)
                                          (push (list g expr) prep-bindings)))
                                       ((%loop-kw-p k "BY")
                                        (let ((g (gensym "LSTEP-")))
                                          (setq stp-var g)
                                          (push (list g expr) prep-bindings)))))))
                            (handle-num-kw prep)
                            (tagbody
                             nlp
                               (when (%loop-kw-in (peek) '("FROM" "UPFROM" "DOWNFROM"
                                                           "TO" "UPTO" "BELOW" "DOWNTO" "ABOVE" "BY"))
                                 (handle-num-kw (next))
                                 (go nlp))))
                          ;; Bind preposition temps in exact left-to-right source order!
                          (dolist (pb (nreverse prep-bindings))
                            (add-binding (first pb) (second pb)))
                          (let ((cnt-var (gensym "LNUM-"))
                                (sv (or stp-var 1)))
                            (add-binding cnt-var (if start-var start-var 0))
                            (when (and var (symbolp var))
                              (register-user-var var)
                              (push (list var (or start-var 0)) driver-bindings))
                            (when lim-var
                              (let ((cmp (cond
                                           ((and (eq dir :down) (eq end-kind :to)) `(< ,cnt-var ,lim-var))
                                           ((eq end-kind :to)     `(> ,cnt-var ,lim-var))
                                           ((eq end-kind :below)  `(>= ,cnt-var ,lim-var))
                                           ((eq end-kind :downto) `(< ,cnt-var ,lim-var))
                                           ((eq end-kind :above)  `(<= ,cnt-var ,lim-var)))))
                                (push `(when ,cmp (go %loop-end)) driver-limits)))
                            (when (and var (symbolp var))
                              (assign-driver var cnt-var))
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
                    (let ((kw (peek)))
                      (cond
                        ((%loop-kw-p kw "NAMED")
                         (next)
                         (setq block-name (next)))

                        ((%loop-kw-p kw "WITH")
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
                           (if (null (cdr group))
                               ;; Single WITH clause: bind directly
                               (let* ((item (car group))
                                      (wvar (first item))
                                      (ts (second item))
                                      (has-init (third item))
                                      (winit (fourth item)))
                                 (dolist (v (%loop-dvar-vars wvar)) (register-user-var v))
                                 (cond
                                   ((not has-init)
                                    (dolist (pair (%loop-dvar-typed-bindings wvar ts))
                                      (add-binding (car pair) (cadr pair))))
                                   ((symbolp wvar)
                                    (add-binding (or wvar (gensym "LWITH-")) winit))
                                   (t
                                    (dolist (pair (%loop-dvar-bindings wvar winit))
                                      (add-binding (car pair) (cadr pair))))))
                               ;; Parallel WITH ... AND ...: evaluate all inits into temps first!
                               (let ((temps nil))
                                 (dolist (item group)
                                   (let ((wvar (first item))
                                         (ts (second item))
                                         (has-init (third item))
                                         (winit (fourth item)))
                                     (dolist (v (%loop-dvar-vars wvar)) (register-user-var v))
                                     (if has-init
                                         (let ((g (gensym "LWITH-")))
                                           (add-binding g winit)
                                           (push (list wvar ts t g) temps))
                                         (push (list wvar ts nil nil) temps))))
                                 (dolist (item (nreverse temps))
                                   (let ((wvar (first item))
                                         (ts (second item))
                                         (has-init (third item))
                                         (g (fourth item)))
                                     (cond
                                       ((not has-init)
                                        (dolist (pair (%loop-dvar-typed-bindings wvar ts))
                                          (add-binding (car pair) (cadr pair))))
                                       ((symbolp wvar)
                                        (when wvar (add-binding wvar g)))
                                       (t
                                        (dolist (pair (%loop-dvar-bindings wvar g))
                                          (add-binding (car pair) (cadr pair)))))))))))

                        ((%loop-kw-in kw '("FOR" "AS"))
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

                        ((%loop-kw-p kw "REPEAT")
                         (next)
                         (let ((cnt (gensym "LREP-")))
                           (add-binding cnt (next))
                           (push `(when (<= ,cnt 0) (go %loop-end)) pre-tests)
                           (push `(setq ,cnt (- ,cnt 1)) step-forms)))

                        ((%loop-kw-p kw "INITIALLY")
                         (next)
                         (tagbody
                          ilp
                            (when (and cur (not (%loop-clause-start-p (peek))))
                              (push (next) initially)
                              (go ilp))))

                        ((%loop-kw-p kw "FINALLY")
                         (next)
                         (if (%loop-kw-p (peek) "RETURN")
                             (progn (next) (push `(return-from ,block-name ,(next)) finally))
                             (tagbody
                              fnlp
                                (when (and cur (not (%loop-clause-start-p (peek))))
                                  (push (next) finally)
                                  (go fnlp)))))

                        ((%loop-kw-p kw "WHILE")
                         (next)
                         (add-body-test `(unless ,(next) (go %loop-end))))

                        ((%loop-kw-p kw "UNTIL")
                         (next)
                         (add-body-test `(when ,(next) (go %loop-end))))

                        (t
                         (push (parse-action-clause) body-forms))))
                    (go clp))))

        (parse-top-clauses))))

    ;; Emit final expanded code
    (let ((default-result
            (cond
              ((null default-acc) nil)
              ((member (first default-acc) '(:collect :append :nconc)) `(cdr ,(second default-acc)))
              ((eq (first default-acc) :bool) t)
              (t (second default-acc)))))
      (let* ((tests (nreverse pre-tests))
             (main-tests (member first-body-test tests :test #'eq))
             (init-state (when initially (gensym "LINITIAL-")))
             (exhausted (when initially (gensym "LEXHAUSTED-"))))
        `(block ,block-name
         (let* (,@(nreverse bindings) ,@(when initially `((,init-state :start))))
           ,@(when loop-decls `((declare ,@(nreverse loop-decls))))
           (tagbody
            %loop-next
              ,@(ldiff tests main-tests)
              ,@(when initially `((when ,init-state (go %loop-initially)) %loop-body))
              ,@main-tests
              ,@(nreverse body-forms)
              ,@(nreverse step-forms)
              (go %loop-next)
            %loop-end
              ,@(when initially
                  `((unless ,init-state (go %loop-done))
                    (setq ,init-state :exhausted)
                    %loop-initially
                    (let ((,exhausted (eq ,init-state :exhausted)))
                      (setq ,init-state nil)
                      ,@(nreverse initially)
                      (unless ,exhausted (go %loop-body)))
                    %loop-done)))
           ,@(nreverse finally)
           ,default-result))))))

) ; end eval-when

(defmacro loop (&rest forms &environment env)
  (%expand-loop forms env))

(defmacro loop-finish ()
  '(go %loop-end))
