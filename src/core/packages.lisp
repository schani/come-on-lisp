;;;; Come On Lisp — Complete ANSI Package System + Genesis Symbol Bootstrap

(in-package #:cl-user)

;;; ============================================================================
;;; Package Object Layout (WT_PACKAGE = 22, 7 slots)
;;;   slot 0: name (string)
;;;   slot 1: nicknames (list of strings)
;;;   slot 2: internal (hash-table :test #'equal)
;;;   slot 3: external (hash-table :test #'equal)
;;;   slot 4: use-list (list of packages)
;;;   slot 5: used-by-list (list of packages)
;;;   slot 6: shadowing-symbols (list of symbols)
;;; ============================================================================

(defun %pkg-designator (pkg)
  (cond
    ((packagep pkg) pkg)
    ((or (stringp pkg) (symbolp pkg) (characterp pkg))
     (or (find-package pkg)
         (error 'package-error :package pkg)))
    (t (%type-error pkg '(or package string symbol character)))))

(defun package-name (pkg) (%obj-ref (%pkg-designator pkg) 0))
(defun package-nicknames (pkg) (%obj-ref (%pkg-designator pkg) 1))
(defun %pkg-internal (pkg) (%obj-ref (%pkg-designator pkg) 2))
(defun %pkg-external (pkg) (%obj-ref (%pkg-designator pkg) 3))
(defun package-use-list (pkg) (%obj-ref (%pkg-designator pkg) 4))
(defun package-used-by-list (pkg) (%obj-ref (%pkg-designator pkg) 5))
(defun package-shadowing-symbols (pkg) (%obj-ref (%pkg-designator pkg) 6))
(defun list-all-packages () (copy-list *all-packages*))

(defvar *package-local-nicknames* (make-hash-table :test 'eq))

(defvar *global-package-hit* nil)
(defvar *package-name-version* 0)

(defun %find-package-global (name)
  (if (packagep name)
      name
      (let ((s (string name)) (hit *global-package-hit*))
        (when (and hit (eq (car hit) *all-packages*)
                   (string= s (cadr hit)))
          (return-from %find-package-global (cddr hit)))
        (dolist (p *all-packages* nil)
          (let ((key (if (string= s (%obj-ref p 0))
                         (%obj-ref p 0)
                         (car (member s (%obj-ref p 1) :test #'string=)))))
            (when key
              (setq *global-package-hit* (list* *all-packages* key p))
              (return p)))))))

(defun find-package (name)
  (if (packagep name)
      name
      (let ((s (string name)))
        (when (and (plusp (hash-table-count *package-local-nicknames*))
                   (boundp '*package*) (packagep *package*))
          (let ((plns (gethash *package* *package-local-nicknames*)))
            (when plns
              (let ((entry (assoc s plns :test #'string=)))
                (when entry (return-from find-package (cdr entry)))))))
        (%find-package-global s))))

(defun %find-package-site-miss (name site)
  (if (eq (%obj-ref *package-local-nicknames* 1) 0)
      (let* ((version *package-name-version*)
             (package (%find-package-global name)))
        (rplaca site (cons version package))
        package)
      (find-package name)))

(setf (compiler-macro-function 'find-package)
      (lambda (form env)
        (declare (ignore env))
        (if (and (= (length form) 2) (stringp (second form)))
            (let ((site (gensym)) (hit (gensym)))
              `(let* ((,site (load-time-value (list nil)))
                      (,hit (car ,site)))
                 (if (and (eq (%obj-ref *package-local-nicknames* 1) 0)
                          (eq (car ,hit) *package-name-version*))
                     (cdr ,hit)
                     (%find-package-site-miss ,(second form) ,site))))
            form)))

(defun col::package-local-nicknames (package)
  (let ((p (%pkg-designator package)))
    (copy-alist (gethash p *package-local-nicknames*))))

(defun col::add-package-local-nickname (local-nickname actual-package &optional (package-designator *package*))
  (let* ((nick (string local-nickname))
         (actual (or (%find-package-global actual-package)
                     (%pkg-designator actual-package)))
         (pkg (%pkg-designator package-designator))
         (plns (gethash pkg *package-local-nicknames*))
         (entry (assoc nick plns :test #'string=)))
    (if entry
        (rplacd entry actual)
        (setf (gethash pkg *package-local-nicknames*)
              (cons (cons nick actual) plns)))
    pkg))

(defun col::remove-package-local-nickname (old-nickname &optional (package-designator *package*))
  (let* ((nick (string old-nickname))
         (pkg (%pkg-designator package-designator))
         (plns (gethash pkg *package-local-nicknames*))
         (entry (assoc nick plns :test #'string=)))
    (when entry
      (let ((remaining (remove entry plns :test #'eq)))
        (if remaining
            (setf (gethash pkg *package-local-nicknames*) remaining)
            (remhash pkg *package-local-nicknames*)))
      t)))

(defun col::package-locally-nicknamed-by-list (package)
  (let ((target (%pkg-designator package))
        (res nil))
    (maphash (lambda (pkg plns)
               (when (rassoc target plns :test #'eq)
                 (push pkg res)))
             *package-local-nicknames*)
    res))

(defun %make-raw-package (name nicknames &optional (register t))
  (let ((p (%alloc-vec 22 7 8)))
    (%obj-set p 0 (string name))
    (%obj-set p 1 (mapcar #'string nicknames))
    (%obj-set p 2 (make-hash-table :test 'equal :size 32))
    (%obj-set p 3 (make-hash-table :test 'equal :size 32))
    (%obj-set p 4 nil)
    (%obj-set p 5 nil)
    (%obj-set p 6 nil)
    (when register
      (push p *all-packages*)
      (incf *package-name-version*))
    p))

(defun make-package (name &key nicknames (use '("CL")))
  (let ((s (string name)))
    (when (%find-package-global s)
      (cerror "Continue" 'package-error :package s))
    (dolist (nk nicknames)
      (when (%find-package-global (string nk))
        (cerror "Continue" 'package-error :package nk)))
    (let ((p (%make-raw-package s nicknames nil)))
      (when use (use-package use p))
      (push p *all-packages*)
      (incf *package-name-version*)
      p)))

(defun rename-package (pkg new-name &optional new-nicknames)
  (let ((p (%pkg-designator pkg))
        (name (if (packagep new-name) (package-name new-name) (string new-name)))
        (nicknames (mapcar #'string new-nicknames)))
    (setq *global-package-hit* nil)
    (%obj-set p 0 name)
    (%obj-set p 1 nicknames)
    (incf *package-name-version*)
    p))

(defun delete-package (pkg)
  (let ((p (if (packagep pkg) pkg (find-package pkg))))
    (cond
      ((null p)
       (cerror "Ignore" 'package-error :package pkg)
       nil)
      ((null (%obj-ref p 0))
       nil)
      (t
       (when (%obj-ref p 5)
         (cerror "Unuse package from all using packages" 'package-error :package p)
         (dolist (u (copy-list (%obj-ref p 5)))
           (%obj-set u 4 (remove p (%obj-ref u 4) :test #'eq)))
         (%obj-set p 5 nil))
       (dolist (u (%obj-ref p 4))
         (%obj-set u 5 (remove p (%obj-ref u 5) :test #'eq)))
       (%obj-set p 4 nil)
       (setq *global-package-hit* nil)
       (setq *all-packages* (remove p *all-packages* :test #'eq))
       (%obj-set p 0 nil)
       (%obj-set p 1 nil)
       (incf *package-name-version*)
       t))))

(defun %check-package-conflict (name sym package)
  (multiple-value-bind (other status) (find-symbol name package)
    (when (and status (not (eq other sym))
               (not (member other (%obj-ref package 6) :test #'eq)))
      (error 'package-error :package package))))

(defun use-package (packages-to-use &optional (package *package*))
  (let* ((p (%pkg-designator package))
         (uses (if (listp packages-to-use) packages-to-use (list packages-to-use)))
         (pending nil)
         (names (make-hash-table :test 'equal)))
    (dolist (u uses)
      (let ((up (%pkg-designator u)))
        (unless (or (eq up p) (member up (%obj-ref p 4)) (member up pending))
          (maphash (lambda (name sym)
                     (%check-package-conflict name sym p)
                     (multiple-value-bind (other found) (gethash name names)
                       (when (and found (not (eq other sym))
                                  (not (member (find-symbol name p) (%obj-ref p 6)
                                               :test #'eq)))
                         (error 'package-error :package p)))
                     (setf (gethash name names) sym))
                   (%obj-ref up 3))
          (push up pending))))
    (dolist (up (nreverse pending) t)
      (%obj-set p 4 (cons up (%obj-ref p 4)))
      (%obj-set up 5 (cons p (%obj-ref up 5))))))

(defun unuse-package (packages-to-unuse &optional (package *package*))
  (let ((p (%pkg-designator package))
        (uses (if (listp packages-to-unuse) packages-to-unuse (list packages-to-unuse))))
    (dolist (u uses t)
      (let ((up (%pkg-designator u)))
        (%obj-set p 4 (remove up (%obj-ref p 4) :test #'eq))
        (%obj-set up 5 (remove p (%obj-ref up 5) :test #'eq))))))

(defun %find-accessible-symbol (s p)
  (multiple-value-bind (sym found) (col::%gethash3 s (%obj-ref p 2) nil)
    (when found (return-from %find-accessible-symbol (values sym :internal))))
  (multiple-value-bind (sym found) (col::%gethash3 s (%obj-ref p 3) nil)
    (when found (return-from %find-accessible-symbol (values sym :external))))
  (dolist (up (%obj-ref p 4))
    (multiple-value-bind (sym found) (col::%gethash3 s (%obj-ref up 3) nil)
      (when found (return-from %find-accessible-symbol (values sym :inherited)))))
  (values nil nil))

(defun find-symbol (string &optional (package *package*))
  (let ((p (%pkg-designator package)))
    (let ((s (string string)))
      (if (%otherp-wt s 9)
          (%find-symbol-range s 0 (%hdr-data s) p t)
          (%find-accessible-symbol s p)))))

(defun intern (string &optional (package *package*))
  (let* ((p (%pkg-designator package))
         (s (string string)))
    (multiple-value-bind (sym status) (%find-accessible-symbol s p)
      (when status (return-from intern (values sym status))))
    (let ((sym (make-symbol s)))
      (%sym-set-pkg sym p)
      (if (eq p *keyword-package*)
          (progn
            (%sym-set-val sym sym)
            (%sym-set-flags sym 3)
            (setf (gethash s (%obj-ref p 3)) sym))
          (setf (gethash s (%obj-ref p 2)) sym))
      (values sym nil))))

(defun %bstring-range= (str buf start end)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum start end))
  (let ((len (- end start)))
    (declare (type fixnum len))
    (when (and (stringp str) (not (%otherp-wt str 9)))
      (return-from %bstring-range= (string= str buf :start2 start :end2 end)))
    (when (and (%otherp str) (= (%widetag-of str) 9) (= (%hdr-data str) len))
      (let ((i 0))
        (declare (type fixnum i))
        (tagbody
         lp
           (when (>= i len) (return-from %bstring-range= t))
           (unless (= (%raw-u8-ref str i) (%raw-u8-ref buf (+ start i)))
             (return-from %bstring-range= nil))
           (setq i (+ i 1))
           (go lp))))))

(defun %find-package-range (buf start end)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum start end))
  (when (and (boundp '*package*) (packagep *package*)
             (boundp '*package-local-nicknames*) *package-local-nicknames*)
    (let ((plns (gethash *package* *package-local-nicknames*)))
      (dolist (entry plns)
        (when (%bstring-range= (car entry) buf start end)
          (return-from %find-package-range (cdr entry))))))
  (dolist (p *all-packages* nil)
    (when (%bstring-range= (%obj-ref p 0) buf start end)
      (return p))
    (dolist (nn (%obj-ref p 1))
      (when (%bstring-range= nn buf start end)
        (return-from %find-package-range p)))))

(defun %find-symbol-range (buf start end pkg &optional whole)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum start end))
  (let ((hash (if whole (%hash-base-bytes buf) (%hash-bstring-range buf start end))))
    (macrolet ((probe (table status)
                 `(let ((ht ,table))
                    (unless (%strong-hash-table-empty-p ht)
                      (multiple-value-bind (sym found) (%gethash-bstring-range buf start end ht hash whole)
                        (when found (return-from %find-symbol-range (values sym ,status))))))))
      (probe (%obj-ref pkg 3) :external)
      (probe (%obj-ref pkg 2) :internal)
      (dolist (up (%obj-ref pkg 4))
        (probe (%obj-ref up 3) :inherited))))
  (values nil nil))

(defun %package-symbol-site-miss (name package site intern-p missing-package)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((version *package-name-version*)
         (p (if missing-package (or (find-package package) (error missing-package package))
                (%pkg-designator package))))
    (when (eq (%obj-ref *package-local-nicknames* 1) 0)
      (dolist (which '(3 2))
        (let* ((table (%obj-ref p which))
               (keys (%obj-ref table 3))
               (slot (%ht-probe-equal-bstring name keys (%obj-ref table 8))))
          (when (>= (the fixnum slot) 0)
            (let ((status (if (eq which 3) :external :internal)))
              (setf (car site) (vector version table keys slot (%svref keys slot) status))
              (return-from %package-symbol-site-miss (values (%svref (%obj-ref table 4) slot) status)))))))
    (if intern-p (intern name p) (find-symbol name p))))

(defmacro %package-symbol-site (name package intern-p &optional missing-package)
  ;; Revalidate the name resolution and the occupied slot, then load its current value.
  (let ((site (gensym)) (hit (gensym)) (table (gensym)) (keys (gensym)) (slot (gensym)))
    `(let* ((,site (load-time-value (list nil))) (,hit (car ,site)))
       (block nil
         (when (and ,hit (eq (%obj-ref *package-local-nicknames* 1) 0)
                    (eq (%svref ,hit 0) *package-name-version*))
           (let ((,table (%svref ,hit 1)) (,keys (%svref ,hit 2)) (,slot (%svref ,hit 3)))
             (when (and (eq ,keys (%obj-ref ,table 3))
                        (eq (%svref ,keys ,slot) (%svref ,hit 4)))
               (return (values (%svref (%obj-ref ,table 4) ,slot) (%svref ,hit 5))))))
         (%package-symbol-site-miss ,name ,package ,site ,intern-p ,missing-package)))))

(defun %package-symbol-compiler-macro (form env)
  (declare (ignore env))
  (let ((name (second form)) (package (third form)))
    (if (and (= (length form) 3) (simple-base-string-p name)
             (or (stringp package) (characterp package) (keywordp package)
                 (and (consp package) (eq (car package) 'quote) (symbolp (second package)))))
        `(%package-symbol-site ,name ,package ,(eq (car form) 'intern))
        form)))

(setf (compiler-macro-function 'find-symbol) #'%package-symbol-compiler-macro
      (compiler-macro-function 'intern) #'%package-symbol-compiler-macro)

(defun %intern-bstring-range (buf start end pkg)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum start end))
  (multiple-value-bind (sym status) (%find-symbol-range buf start end pkg)
    (when status (return-from %intern-bstring-range (values sym status))))
  (let* ((len (- end start))
         (s (%alloc-vec 9 len 1))
         (i 0))
    (declare (type fixnum len i))
    (tagbody
     lp
       (when (>= i len) (go dn))
       (%raw-u8-set s i (%raw-u8-ref buf (+ start i)))
       (setq i (+ i 1))
       (go lp)
     dn)
    (let ((sym (make-symbol s)))
      (%sym-set-pkg sym pkg)
      (if (eq pkg *keyword-package*)
          (progn
            (%sym-set-val sym sym)
            (%sym-set-flags sym 3)
            (setf (gethash s (%obj-ref pkg 3)) sym))
          (setf (gethash s (%obj-ref pkg 2)) sym))
      (values sym nil))))

(defun find-all-symbols (name)
  (let ((s (string name))
        (res nil))
    (dolist (p *all-packages* res)
      (multiple-value-bind (sym found) (gethash s (%obj-ref p 3))
        (when found (pushnew sym res :test #'eq)))
      (multiple-value-bind (sym found) (gethash s (%obj-ref p 2))
        (when found (pushnew sym res :test #'eq))))))

(defun export (symbols &optional (package *package*))
  (let ((p (%pkg-designator package))
        (syms (if (listp symbols) symbols (list symbols))))
    (dolist (sym syms)
      (let ((name (symbol-name sym)))
        (multiple-value-bind (other status) (find-symbol name p)
          (unless (and status (eq other sym))
            (error 'package-error :package p)))
        (dolist (user (%obj-ref p 5))
          (%check-package-conflict name sym user))))
    (dolist (sym syms t)
      (let ((name (symbol-name sym)))
        (remhash name (%obj-ref p 2))
        (setf (gethash name (%obj-ref p 3)) sym)))))

(defun unexport (symbols &optional (package *package*))
  (let ((p (%pkg-designator package))
        (syms (if (listp symbols) symbols (list symbols))))
    (dolist (sym syms)
      (multiple-value-bind (other status) (find-symbol (symbol-name sym) p)
        (unless (and status (eq other sym))
          (error 'package-error :package p))))
    (dolist (sym syms t)
      (let ((name (symbol-name sym)))
        (when (remhash name (%obj-ref p 3))
          (setf (gethash name (%obj-ref p 2)) sym))))))

(defun import (symbols &optional (package *package*))
  (let ((p (%pkg-designator package))
        (syms (if (listp symbols) symbols (list symbols)))
        (names (make-hash-table :test 'equal)))
    (dolist (sym syms)
      (let ((name (symbol-name sym)))
        (multiple-value-bind (other status) (find-symbol name p)
          (when (and status (not (eq other sym)))
            (cerror "Replace the conflicting symbol." 'package-error :package p)
            (shadowing-import sym p)))
        (multiple-value-bind (other found) (gethash name names)
          (when (and found (not (eq other sym)))
            (error 'package-error :package p)))
        (setf (gethash name names) sym)))
    (dolist (sym syms t)
      (let ((name (symbol-name sym)))
        (unless (nth-value 1 (gethash name (%obj-ref p 3)))
          (setf (gethash name (%obj-ref p 2)) sym))
        (when (null (symbol-package sym))
          (%sym-set-pkg sym p))))))

(defun shadow (symbol-names &optional (package *package*))
  (let ((p (%pkg-designator package))
        (names (if (listp symbol-names) symbol-names (list symbol-names))))
    (dolist (nm names t)
      (let ((s (string nm)))
        (multiple-value-bind (sym status) (find-symbol s p)
          (unless (member status '(:external :internal))
            (setq sym (make-symbol s))
            (%sym-set-pkg sym p)
            (setf (gethash s (%obj-ref p 2)) sym))
          (%obj-set p 6 (adjoin sym (%obj-ref p 6) :test #'eq)))))))

(defun %remove-present-symbol (sym name p status)
  (remhash name (%obj-ref p (if (eq status :external) 3 2)))
  (%obj-set p 6 (remove sym (%obj-ref p 6) :test #'eq))
  (when (eq (symbol-package sym) p)
    (%sym-set-pkg sym nil)))

(defun shadowing-import (symbols &optional (package *package*))
  (let ((p (%pkg-designator package))
        (syms (if (listp symbols) symbols (list symbols))))
    (dolist (sym syms t)
      (let ((name (symbol-name sym)))
        (multiple-value-bind (old status) (find-symbol name p)
          (unless (and (eq old sym) (member status '(:external :internal)))
            (when (member status '(:external :internal))
              (%remove-present-symbol old name p status))
            (setf (gethash name (%obj-ref p 2)) sym))
          (%obj-set p 6 (adjoin sym (%obj-ref p 6) :test #'eq)))))))

(defun unintern (sym &optional (package *package*))
  (let ((p (%pkg-designator package))
        (name (symbol-name sym)))
    (multiple-value-bind (old status) (find-symbol name p)
      (when (and (eq old sym) (member status '(:external :internal)))
        (when (member sym (%obj-ref p 6) :test #'eq)
          (let ((inherited nil) (found nil))
            (dolist (up (%obj-ref p 4))
              (multiple-value-bind (other present) (gethash name (%obj-ref up 3))
                (when present
                  (when (and found (not (eq inherited other)))
                    (error 'package-error :package p))
                  (setq inherited other found t))))))
        (%remove-present-symbol sym name p status)
        t))))

;;; ============================================================================
;;; Package Iteration Macros & DEFPACKAGE / IN-PACKAGE
;;; ============================================================================

(defmacro do-symbols ((var &optional (package '*package*) result-form) &body body)
  (let ((p (gensym "PKG-"))
        (seen (gensym "SEEN-"))
        (k (gensym "K-"))
        (sym (gensym "S-"))
        (up (gensym "UP-")))
    (multiple-value-bind (decls doc forms) (%split-decls body)
      (declare (ignore doc))
      `(block nil
         (let ((,p (%pkg-designator ,package))
               (,seen (make-hash-table :test 'eq))
               (,var nil))
           ,@decls
           (maphash (lambda (,k ,sym) (declare (ignore ,k))
                      (unless (gethash ,sym ,seen)
                        (setf (gethash ,sym ,seen) t)
                        (setq ,var ,sym)
                        (tagbody ,@forms)))
                    (%obj-ref ,p 3))
           (maphash (lambda (,k ,sym) (declare (ignore ,k))
                      (unless (gethash ,sym ,seen)
                        (setf (gethash ,sym ,seen) t)
                        (setq ,var ,sym)
                        (tagbody ,@forms)))
                    (%obj-ref ,p 2))
           (dolist (,up (%obj-ref ,p 4))
             (maphash (lambda (,k ,sym)
                        (when (and (eq ,sym (find-symbol ,k ,p)) (not (gethash ,sym ,seen)))
                          (setf (gethash ,sym ,seen) t)
                          (setq ,var ,sym)
                          (tagbody ,@forms)))
                      (%obj-ref ,up 3)))
           (setq ,var nil)
           ,result-form)))))

(defmacro do-external-symbols ((var &optional (package '*package*) result-form) &body body)
  (let ((p (gensym "PKG-"))
        (k (gensym "K-"))
        (sym (gensym "S-")))
    (multiple-value-bind (decls doc forms) (%split-decls body)
      (declare (ignore doc))
      `(block nil
         (let ((,p (%pkg-designator ,package))
               (,var nil))
           ,@decls
           (maphash (lambda (,k ,sym) (declare (ignore ,k))
                      (setq ,var ,sym)
                      (tagbody ,@forms))
                    (%obj-ref ,p 3))
           (setq ,var nil)
           ,result-form)))))

(defmacro do-all-symbols ((var &optional result-form) &body body)
  (let ((p (gensym "PKG-"))
        (k (gensym "K-"))
        (sym (gensym "S-")))
    (multiple-value-bind (decls doc forms) (%split-decls body)
      (declare (ignore doc))
      `(let ((,var nil))
         ,@decls
         (dolist (,p *all-packages* (progn (setq ,var nil) ,result-form))
           (maphash (lambda (,k ,sym) (declare (ignore ,k)) (setq ,var ,sym) (tagbody ,@forms)) (%obj-ref ,p 3))
           (maphash (lambda (,k ,sym) (declare (ignore ,k)) (setq ,var ,sym) (tagbody ,@forms)) (%obj-ref ,p 2)))))))

(defun %collect-pkg-iter-entries (package-list symbol-types)
  (let ((pkgs (if (listp package-list) package-list (list package-list)))
        (want-ext (member :external symbol-types :test #'eq))
        (want-int (member :internal symbol-types :test #'eq))
        (want-inh (member :inherited symbol-types :test #'eq))
        (entries nil))
    (dolist (pd pkgs (nreverse entries))
      (let ((p (%pkg-designator pd))
            (seen (make-hash-table :test 'eq)))
        (when want-ext
          (maphash (lambda (k s) (declare (ignore k))
                     (setf (gethash s seen) t)
                     (push (list s :external p) entries))
                   (%obj-ref p 3)))
        (when want-int
          (maphash (lambda (k s) (declare (ignore k))
                     (unless (gethash s seen)
                       (setf (gethash s seen) t)
                       (push (list s :internal p) entries)))
                   (%obj-ref p 2)))
        (when want-inh
          (dolist (up (%obj-ref p 4))
            (maphash (lambda (k s)
                       (unless (or (gethash s seen)
                                   (nth-value 1 (gethash k (%obj-ref p 3)))
                                   (nth-value 1 (gethash k (%obj-ref p 2))))
                         (setf (gethash s seen) t)
                         (push (list s :inherited p) entries)))
                     (%obj-ref up 3))))))))

(defun %single-inherited-iterator (designator)
  (let* ((p (%pkg-designator designator))
         (uses (%obj-ref p 4)))
    (when (and (consp uses) (null (cdr uses))
               (%strong-hash-table-empty-p (%obj-ref p 2))
               (%strong-hash-table-empty-p (%obj-ref p 3)))
      (values p (%obj-ref (car uses) 3)))))

(defmacro with-package-iterator ((name package-list &rest symbol-types) &body body)
  (when (null symbol-types)
    (error 'simple-program-error
           :format-control "WITH-PACKAGE-ITERATOR requires at least one symbol-type"))
  (dolist (st symbol-types)
    (unless (member st '(:internal :external :inherited) :test #'eq)
      (error 'simple-program-error
             :format-control "WITH-PACKAGE-ITERATOR: invalid symbol-type ~S"
             :format-arguments (list st))))
  (let* ((input (gensym "PI-INPUT-"))
         (p (gensym "PI-PKG-"))
         (table (gensym "PI-TABLE-"))
         (keys (gensym "PI-KEYS-"))
         (vals (gensym "PI-VALS-"))
         (end (gensym "PI-END-"))
         (index (gensym "PI-INDEX-"))
         (cur (gensym "PI-CUR-"))
         (item (gensym "PI-ITEM-"))
         (expansion `(if ,cur
                         (let ((,item (car ,cur)))
                           (setq ,cur (cdr ,cur))
                           (values t (first ,item) (second ,item) (third ,item)))
                         (values nil nil nil nil))))
    (if (and (member :inherited symbol-types)
             (every (lambda (type) (eq type :inherited)) symbol-types))
        `(let ((,input ,package-list))
           (multiple-value-bind (,p ,table)
               (cond ((and (consp ,input) (null (cdr ,input)))
                      (%single-inherited-iterator (car ,input)))
                     ((not (listp ,input)) (%single-inherited-iterator ,input)))
             (multiple-value-bind (,keys ,vals ,end)
                 (if ,table (%strong-hash-cursor ,table) (values nil nil 0))
               (let ((,index 0)
                     (,cur (unless ,table (%collect-pkg-iter-entries ,input ',symbol-types))))
                 (declare (fixnum ,index ,end))
                 (macrolet ((,name ()
                              '(if ,table
                                   (if (%advance-strong-hash-cursor ,keys ,end ,index)
                                       (values t (%strong-hash-cursor-value ,vals ,index) :inherited ,p)
                                       (values nil nil nil nil))
                                   ,expansion)))
                   ,@body)))))
        `(let ((,cur (%collect-pkg-iter-entries ,package-list ',symbol-types)))
           (macrolet ((,name () ',expansion))
             ,@body)))))

(defun %ensure-package (name nicknames use shadow shadowing-import-from import-from export intern &optional local-nicknames)
  (let ((p (%find-package-global name)))
    (dolist (nickname nicknames)
      (let ((owner (%find-package-global nickname)))
        (when (and owner (not (eq owner p)))
          (error 'package-error :package nickname))))
    (unless p (setq p (%make-raw-package name nicknames)))
    (when nicknames (rename-package p name nicknames))
    (when shadow (shadow shadow p))
    (dolist (spec shadowing-import-from)
      (let ((from (%pkg-designator (car spec))))
        (dolist (sn (cdr spec))
          (multiple-value-bind (sym status) (find-symbol (string sn) from)
            (unless status
              (cerror "Intern the missing symbol" 'package-error :package from)
              (setq sym (intern (string sn) from)))
            (shadowing-import (list sym) p)))))
    (when use (use-package use p))
    (dolist (spec import-from)
      (let ((from (%pkg-designator (car spec))))
        (dolist (sn (cdr spec))
          (multiple-value-bind (sym status) (find-symbol (string sn) from)
            (unless status
              (cerror "Intern the missing symbol" 'package-error :package from)
              (setq sym (intern (string sn) from)))
            (import (list sym) p)))))
    (dolist (sn intern) (intern (string sn) p))
    (dolist (sn export) (export (list (intern (string sn) p)) p))
    (dolist (pair local-nicknames)
      (col::add-package-local-nickname (car pair) (cdr pair) p))
    p))

(defmacro defpackage (name &rest options)
  (let ((nicknames nil) (use nil) (use-specified nil)
        (shadow nil) (shadowing-import-from nil)
        (import-from nil) (export nil) (intern nil)
        (local-nicknames nil)
        (seen-doc nil) (seen-size nil)
        (si-names nil) (imp-names nil))
    (dolist (opt options)
      (unless (consp opt)
        (error 'simple-program-error
               :format-control "DEFPACKAGE ~S: invalid option ~S"
               :format-arguments (list name opt)))
      (case (car opt)
        (:nicknames (setq nicknames (append nicknames (mapcar #'string (cdr opt)))))
        (:use (setq use-specified t use (append use (cdr opt))))
        (:shadow (setq shadow (append shadow (mapcar #'string (cdr opt)))))
        (:shadowing-import-from
         (let ((names (mapcar #'string (cddr opt))))
           (setq si-names (append si-names names))
           (push (cons (cadr opt) names) shadowing-import-from)))
        (:import-from
         (let ((names (mapcar #'string (cddr opt))))
           (setq imp-names (append imp-names names))
           (push (cons (cadr opt) names) import-from)))
        (:export (setq export (append export (mapcar #'string (cdr opt)))))
        (:intern (setq intern (append intern (mapcar #'string (cdr opt)))))
        (:local-nicknames
         (dolist (pair (cdr opt))
           (push (cons (string (first pair)) (string (second pair))) local-nicknames)))
        (:documentation
         (when seen-doc
           (error 'simple-program-error
                  :format-control "DEFPACKAGE ~S: duplicate :DOCUMENTATION option"
                  :format-arguments (list name)))
         (unless (and (consp (cdr opt)) (null (cddr opt)) (stringp (cadr opt)))
           (error 'simple-program-error
                  :format-control "DEFPACKAGE ~S: invalid :DOCUMENTATION option ~S"
                  :format-arguments (list name opt)))
         (setq seen-doc t))
        (:size
         (when seen-size
           (error 'simple-program-error
                  :format-control "DEFPACKAGE ~S: duplicate :SIZE option"
                  :format-arguments (list name)))
         (unless (and (consp (cdr opt)) (null (cddr opt)))
           (error 'simple-program-error
                  :format-control "DEFPACKAGE ~S: invalid :SIZE option ~S"
                  :format-arguments (list name opt)))
         (setq seen-size t))
        (otherwise
         (error 'simple-program-error
                :format-control "DEFPACKAGE ~S: unknown option ~S"
                :format-arguments (list name (car opt))))))
    ;; Disjointness checks per ANSI CL 11.2.19
    (flet ((check-disjoint (a b label)
             (dolist (x a)
               (when (member x b :test #'string=)
                 (error 'simple-program-error
                        :format-control "DEFPACKAGE ~S: symbol ~S conflicts in ~A"
                        :format-arguments (list name x label))))))
      (check-disjoint shadow si-names ":SHADOW/:SHADOWING-IMPORT-FROM")
      (check-disjoint shadow imp-names ":SHADOW/:IMPORT-FROM")
      (check-disjoint shadow intern ":SHADOW/:INTERN")
      (check-disjoint si-names imp-names ":SHADOWING-IMPORT-FROM/:IMPORT-FROM")
      (check-disjoint si-names intern ":SHADOWING-IMPORT-FROM/:INTERN")
      (check-disjoint imp-names intern ":IMPORT-FROM/:INTERN")
      (check-disjoint export intern ":EXPORT/:INTERN"))
    `(eval-when (:compile-toplevel :load-toplevel :execute)
       (%ensure-package ,(string name) ',nicknames
                        ',(if use-specified use '("CL"))
                        ',shadow ',(nreverse shadowing-import-from)
                        ',(nreverse import-from) ',export ',intern
                        ',(nreverse local-nicknames)))))

(defmacro in-package (name)
  `(eval-when (:compile-toplevel :load-toplevel :execute)
     (setq *package* (%pkg-designator ',name))))

;;; ============================================================================
;;; Cold-Startup Package Bootstrap (Populates packages from genesis symbols!)
;;; ============================================================================

(defparameter *%extra-ansi-cl-names*
  '("*MACROEXPAND-HOOK*" "*PRINT-PPRINT-DISPATCH*" "ADD-METHOD" "BREAK"
    "BROADCAST-STREAM" "BUILT-IN-CLASS" "CALL-METHOD" "CLASS"
    "COMPILATION-SPEED" "COMPILE-FILE-PATHNAME" "COMPILER-MACRO"
    "COMPILER-MACRO-FUNCTION" "COMPUTE-APPLICABLE-METHODS"
    "CONCATENATED-STREAM" "CONSTANTP" "COPY-PPRINT-DISPATCH" "DEBUG"
    "DECLARATION" "DEFINE-COMPILER-MACRO" "DEFINE-METHOD-COMBINATION"
    "DEFINE-SYMBOL-MACRO" "DESCRIBE-OBJECT" "DRIBBLE" "DYNAMIC-EXTENT"
    "ECHO-STREAM" "ED" "ENCODE-UNIVERSAL-TIME" "ENSURE-GENERIC-FUNCTION"
    "FILE-STREAM" "FIND-METHOD" "FTYPE" "FUNCTION-KEYWORDS"
    "FUNCTION-LAMBDA-EXPRESSION" "GENERIC-FUNCTION" "IGNORABLE" "INLINE"
    "INSPECT" "INVALID-METHOD-ERROR" "INVOKE-DEBUGGER"
    "LEAST-NEGATIVE-LONG-FLOAT" "LEAST-NEGATIVE-NORMALIZED-LONG-FLOAT"
    "LEAST-NEGATIVE-NORMALIZED-SHORT-FLOAT"
    "LEAST-NEGATIVE-NORMALIZED-SINGLE-FLOAT" "LEAST-NEGATIVE-SHORT-FLOAT"
    "LEAST-POSITIVE-LONG-FLOAT" "LEAST-POSITIVE-NORMALIZED-LONG-FLOAT"
    "LEAST-POSITIVE-NORMALIZED-SHORT-FLOAT"
    "LEAST-POSITIVE-NORMALIZED-SINGLE-FLOAT" "LEAST-POSITIVE-SHORT-FLOAT"
    "LOAD-LOGICAL-PATHNAME-TRANSLATIONS" "LOGICAL-PATHNAME"
    "LOGICAL-PATHNAME-TRANSLATIONS" "MAKE-INSTANCES-OBSOLETE"
    "MAKE-LOAD-FORM" "MAKE-LOAD-FORM-SAVING-SLOTS" "MAKE-METHOD" "METHOD"
    "METHOD-COMBINATION" "METHOD-COMBINATION-ERROR" "METHOD-QUALIFIERS"
    "NO-APPLICABLE-METHOD" "NO-NEXT-METHOD" "NOTINLINE" "PATHNAME-MATCH-P"
    "PPRINT-DISPATCH" "PPRINT-EXIT-IF-LIST-EXHAUSTED" "PPRINT-FILL"
    "PPRINT-INDENT" "PPRINT-LINEAR" "PPRINT-LOGICAL-BLOCK" "PPRINT-NEWLINE"
    "PPRINT-POP" "PPRINT-TAB" "PPRINT-TABULAR" "PRINT-NOT-READABLE"
    "PRINT-NOT-READABLE-OBJECT" "PRINT-UNREADABLE-OBJECT" "PROCLAIM"
    "REINITIALIZE-INSTANCE" "REMOVE-METHOD" "RESTART" "SET-PPRINT-DISPATCH"
    "SLOT-MISSING" "SLOT-UNBOUND" "SPACE" "STANDARD" "STANDARD-CLASS"
    "STANDARD-GENERIC-FUNCTION" "STANDARD-METHOD" "STRING-STREAM"
    "STRUCTURE" "STRUCTURE-CLASS" "SYNONYM-STREAM" "TRACE"
    "TRANSLATE-LOGICAL-PATHNAME" "TRANSLATE-PATHNAME" "TWO-WAY-STREAM"
    "UNTRACE" "UPDATE-INSTANCE-FOR-DIFFERENT-CLASS"
    "UPDATE-INSTANCE-FOR-REDEFINED-CLASS" "VARIABLE" "WITH-COMPILATION-UNIT"
    "WITH-PACKAGE-ITERATOR" "Y-OR-N-P" "YES-OR-NO-P"))

(defun %bootstrap-packages ()
  (setq *all-packages* nil)
  (let* ((cl-pkg (%make-raw-package "COMMON-LISP" '("CL")))
         (kw-pkg (%make-raw-package "KEYWORD" nil))
         (usr-pkg (%make-raw-package "COMMON-LISP-USER" '("CL-USER")))
         (col-pkg (%make-raw-package "COL" nil))
         (mop-pkg (%make-raw-package "COL-MOP" '("MOP")))
         (gray-pkg (%make-raw-package "COL-GRAY" '("GRAY"))))
    (setq *cl-package* cl-pkg
          *keyword-package* kw-pkg
          *cl-user-package* usr-pkg
          *package* usr-pkg)
    (use-package cl-pkg usr-pkg)
    (use-package cl-pkg col-pkg)
    (use-package cl-pkg mop-pkg)
    (use-package cl-pkg gray-pkg)
    ;; Register NIL in CL external table!
    (setf (gethash "NIL" (%obj-ref cl-pkg 3)) nil)
    ;; Walk all genesis symbols in (%global-roots) and install into their real packages!
    (dolist (sym (%global-roots))
      (when (and (symbolp sym) (not (null sym)))
        (let* ((pstr (%sym-pkg sym))
               (name (%sym-name sym))
               (pkg (cond
                      ((null pstr) nil)
                      ((packagep pstr) pstr)
                      ((stringp pstr)
                       (or (find-package pstr)
                           (let ((np (%make-raw-package pstr nil)))
                             (use-package cl-pkg np)
                             np)))
                      (t nil))))
          (when pkg
            (%sym-set-pkg sym pkg)
            (if (or (eq pkg cl-pkg) (eq pkg kw-pkg))
                (setf (gethash name (%obj-ref pkg 3)) sym)
                (setf (gethash name (%obj-ref pkg 2)) sym))))))
    ;; Ensure all 978 ANSI CL symbols exist and are exported from COMMON-LISP!
    (dolist (nm *%extra-ansi-cl-names*)
      (multiple-value-bind (sym st) (find-symbol nm cl-pkg)
        (if st
            (export sym cl-pkg)
            (export (intern nm cl-pkg) cl-pkg))))
    ;; Keep both genesis symbols AND *all-packages* strongly rooted for GC!
    (%set-global-roots (cons *all-packages* (%global-roots)))
    t))

(%bootstrap-packages)
