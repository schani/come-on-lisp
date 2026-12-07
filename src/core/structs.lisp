;;;; Come On Lisp — Complete ANSI DEFSTRUCT (Fast WT_INSTANCE + Inheritance + BOA + List/Vector)

(in-package #:cl-user)

;;; ============================================================================
;;; Runtime Struct Layout Descriptor & Registry
;;;   Layout is a simple-vector: #(name ancestor-names slot-names print-fn print-style ctor)
;;; ============================================================================

(defvar *struct-layouts* (make-hash-table :test 'eq))
(defvar *register-struct-class-hook* nil)

(defun %make-struct-layout (name ancestors slot-names print-fn &optional print-style ctor)
  (let ((lay (%alloc-vec 8 6 8)))
    (%svset lay 0 name)
    (%svset lay 1 ancestors)
    (%svset lay 2 slot-names)
    (%svset lay 3 print-fn)
    (%svset lay 4 print-style)
    (%svset lay 5 ctor)
    (setf (gethash name *struct-layouts*) lay)
    (setf (get name '%struct-layout) lay)
    (when *register-struct-class-hook*
      (funcall *register-struct-class-hook* name ancestors slot-names lay))
    lay))

(defun %get-struct-layout (name)
  (declare (optimize (speed 3) (safety 0)))
  (let ((pl (%sym-plist name)))
    (if (and (consp pl) (eq (car pl) '%struct-layout))
        (car (cdr pl))
        (get name '%struct-layout))))

(defun %struct-typep (obj name)
  (and (%instancep obj)
       (let ((lay (%inst-layout obj)))
         (and (simple-vector-p lay)
              (not (eq (svref lay 0) :%clos-class))
              (or (eq (svref lay 0) name)
                  (and (listp (svref lay 1))
                       (not (null (member name (svref lay 1) :test #'eq)))))))))

(defun copy-structure (struct)
  (when (not (%instancep struct))
    (error "COPY-STRUCTURE: ~S is not a structure" struct))
  (let* ((lay (%inst-layout struct))
         (n (%hdr-data struct))
         (copy (%alloc-instance lay n)))
    (dotimes (i n copy)
      (%inst-set copy i (%inst-ref struct i)))))

(defun make-load-form-saving-slots (object &key (slot-names nil slot-names-p) environment)
  (declare (ignore environment))
  (cond
    ((and (%instancep object)
          (simple-vector-p (%inst-layout object))
          (not (eq (svref (%inst-layout object) 0) :%clos-class)))
     (let* ((lay (%inst-layout object))
            (sname (svref lay 0))
            (all-slots (svref lay 2))
            (chosen (if slot-names-p slot-names all-slots))
            (inits nil)
            (i 0))
       (dolist (sn all-slots)
         (when (member sn chosen :test #'eq)
           (push `(%inst-set ,object ,i ',(%inst-ref object i)) inits))
         (setq i (+ i 1)))
       (values `(%alloc-instance (%get-struct-layout ',sname) ,(length all-slots))
               (when inits `(progn ,@(nreverse inits))))))
    (t
     (let* ((cls (class-of object))
            (cname (class-name cls))
            (chosen (if slot-names-p
                        slot-names
                        (mapcar (lambda (sd) (if (consp sd) (car sd) sd))
                                (%clos-class-slot-names cls))))
            (inits nil))
       (dolist (sn chosen)
         (when (slot-boundp object sn)
           (push `(setf (slot-value ,object ',sn) ',(slot-value object sn)) inits)))
       (values `(allocate-instance (find-class ',cname))
               (when inits `(progn ,@(nreverse inits))))))))

;;; ============================================================================
;;; Compile-Time + Runtime DEFSTRUCT Metadata & Macro
;;; ============================================================================

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defvar *col-struct-info* (make-hash-table :test 'eq))

  (defun %record-struct-info (name include slots)
    ;; slots = list of (slot-name initform type read-only)
    (setf (gethash name *col-struct-info*) (list name include slots)))

  (defun %get-struct-info (name)
    (gethash name *col-struct-info*))

  (defun %parse-slot-spec (spec)
    (if (symbolp spec)
        (list spec nil t nil)
        (let ((sname (car spec))
              (init (if (cdr spec) (cadr spec) nil))
              (stype t)
              (ro nil)
              (opts (cddr spec)))
          (do ((p opts (cddr p)))
              ((null p))
            (case (car p)
              (:type (setq stype (cadr p)))
              (:read-only (setq ro (cadr p)))))
          (list sname init stype ro))))

  (defun %boa-arg-vars (ll)
    (let ((vars nil))
      (dolist (x ll (nreverse vars))
        (unless (member x '(&optional &rest &key &allow-other-keys &aux))
          (let ((v (if (consp x) (car x) x)))
            (when (consp v) (setq v (cadr v)))
            (push v vars)
            (when (and (consp x) (cddr x))
              (push (caddr x) vars)))))))

  (defun %struct-conc-sym (prefix sname)
    (if prefix
        (intern (concatenate 'string prefix (symbol-name sname)))
        sname)))

(defmacro defstruct (name-and-options &body slot-descriptions)
  (let* ((name (if (consp name-and-options) (car name-and-options) name-and-options))
         (options (if (consp name-and-options) (cdr name-and-options) nil))
         (doc (when (and (consp slot-descriptions) (stringp (car slot-descriptions)))
                (car slot-descriptions)))
         (raw-slots (if doc (cdr slot-descriptions) slot-descriptions))
         (conc-name (concatenate 'string (symbol-name name) "-"))
         (constructors nil)
         (constructor-specified nil)
         (copier (intern (concatenate 'string "COPY-" (symbol-name name))))
         (predicate (intern (concatenate 'string (symbol-name name) "-P")))
         (predicate-specified nil)
         (include nil)
         (include-overrides nil)
         (print-fn nil)
         (print-style nil)
         (struct-type nil)
         (named nil)
         (initial-offset 0))
    (dolist (opt options)
      (let ((k (if (consp opt) (car opt) opt))
            (args (if (consp opt) (cdr opt) nil)))
        (case k
          (:conc-name
           (setq conc-name (if (or (null args) (null (car args)))
                               nil
                               (string (car args)))))
          (:constructor
           (setq constructor-specified t)
           (cond
             ((null args)
              (push (list (intern (concatenate 'string "MAKE-" (symbol-name name)))) constructors))
             ((null (car args)) nil) ; (:constructor nil) suppresses default
             (t (push args constructors))))
          (:copier
           (setq copier (if args (car args) nil)))
          (:predicate
           (setq predicate-specified t)
           (setq predicate (if args (car args) nil)))
          (:include
           (setq include (car args)
                 include-overrides (cdr args)))
          (:print-function
           (setq print-fn (car args)
                 print-style (when (car args) :function)))
          (:print-object
           (setq print-fn (car args)
                 print-style (when (car args) :object)))
          (:type
           (setq struct-type (car args)))
          (:named
           (setq named t))
          (:initial-offset
           (setq initial-offset (car args))))))
    (unless constructor-specified
      (push (list (intern (concatenate 'string "MAKE-" (symbol-name name)))) constructors))
    (setq constructors (nreverse constructors))
    (when (and struct-type (not named) (not predicate-specified))
      (setq predicate nil))
    ;; Inherit slots from :include parent if present!
    (let* ((parent-info (when include (%get-struct-info include)))
           (parent-slots (if parent-info (copy-list (caddr parent-info)) nil))
           (ancestors (if include
                          (let ((acc (list include)) (cur include))
                            (tagbody
                             lp
                               (let ((pinfo (%get-struct-info cur)))
                                 (when (and pinfo (cadr pinfo))
                                   (setq cur (cadr pinfo))
                                   (push cur acc)
                                   (go lp))))
                            (nreverse acc))
                          nil)))
      ;; Apply :include slot initform overrides
      (dolist (ov include-overrides)
        (let* ((parsed (%parse-slot-spec ov))
               (sn (car parsed)))
          (setq parent-slots
                (mapcar (lambda (ps)
                          (if (string= (symbol-name (car ps)) (symbol-name sn))
                              parsed
                              ps))
                        parent-slots))))
      (let* ((own-slots (mapcar #'%parse-slot-spec raw-slots))
             (all-slots (append parent-slots own-slots))
             (nslots (length all-slots))
             (slot-names (mapcar #'car all-slots))
             (offset (+ initial-offset (if (and struct-type named) 1 0)))
             (kw-ctor (let ((c (find-if (lambda (cs) (null (cdr cs))) constructors)))
                        (when c (car c))))
             (forms nil))
        (do ((names slot-names (cdr names))) ((null names))
          (when (member (car names) (cdr names) :test #'string=)
            (error 'program-error)))
        ;; Record compile-time metadata immediately!
        (%record-struct-info name include all-slots)
        (push `(eval-when (:compile-toplevel :load-toplevel :execute)
                 (%record-struct-info ',name ',include ',all-slots))
              forms)
        ;; Register runtime layout for normal (instance) structs
        (unless struct-type
          (push `(%make-struct-layout ',name ',ancestors ',slot-names
                                      ,(if print-fn `#',print-fn nil)
                                      ',print-style
                                      ',kw-ctor)
                forms))
        (when doc
          (push `(setf (documentation ',name 'structure) ,doc) forms)
          (unless struct-type
            (push `(setf (documentation ',name 'type) ,doc) forms)))
        ;; Predicate
        (when predicate
          (cond
            ((null struct-type)
             (push `(defun ,predicate (x) (%struct-typep x ',name)) forms))
            ((and (eq struct-type 'list) named)
             (push `(defun ,predicate (x) (and (consp x) (eq (nth ,initial-offset x) ',name))) forms))
            ((and (or (eq struct-type 'vector) (and (consp struct-type) (eq (car struct-type) 'vector))) named)
             (push `(defun ,predicate (x)
                      (and (vectorp x) (> (length x) ,initial-offset)
                           (eq (aref x ,initial-offset) ',name)))
                   forms))))
        ;; Copier
        (when copier
          (cond
            ((null struct-type)
             (push `(defun ,copier (x) (copy-structure x)) forms))
            ((eq struct-type 'list)
             (push `(defun ,copier (x) (copy-list x)) forms))
            (t
             (push `(defun ,copier (x) (copy-seq x)) forms))))
        ;; Constructors (keyword and BOA!)
        (dolist (cspec constructors)
          (let ((cname (car cspec)))
            (if (null (cdr cspec))
                ;; Default keyword constructor
                (let* ((vars (mapcar (lambda (s) (gensym (symbol-name (car s)))) all-slots))
                       (kparams (mapcar (lambda (s var)
                                          (list (list (intern (symbol-name (car s)) :keyword) var)
                                                (second s)))
                                        all-slots vars)))
                  (cond
                    ((null struct-type)
                     (let ((obj (gensym "ST-")))
                       (push `(defun ,cname (&key ,@kparams)
                                (let ((,obj (%alloc-instance (%get-struct-layout ',name) ,nslots)))
                                  ,@(let ((sets nil) (i 0))
                                      (dolist (var vars (nreverse sets))
                                        (push `(%inst-set ,obj ,i ,var) sets)
                                        (setq i (+ i 1))))
                                  ,obj))
                             forms)))
                    ((eq struct-type 'list)
                     (push `(defun ,cname (&key ,@kparams)
                              (list ,@(make-list initial-offset :initial-element nil)
                                    ,@(when named `(',name))
                                    ,@vars))
                           forms))
                    (t
                     (push `(defun ,cname (&key ,@kparams)
                              (vector ,@(make-list initial-offset :initial-element nil)
                                      ,@(when named `(',name))
                                      ,@vars))
                           forms))))
                ;; BOA constructor: (cname boa-ll)
                (let* ((boa-ll (cadr cspec))
                       (bound-vars (%boa-arg-vars boa-ll))
                       (slot-exprs
                         (mapcar (lambda (s)
                                   (let ((sn (car s)))
                                     (if (member sn bound-vars :test #'eq)
                                         sn
                                         (cadr s))))
                                 all-slots)))
                  (cond
                    ((null struct-type)
                     (let ((obj (gensym "ST-")))
                       (push `(defun ,cname ,boa-ll
                                (let ((,obj (%alloc-instance (%get-struct-layout ',name) ,nslots)))
                                  ,@(let ((sets nil) (i 0))
                                      (dolist (ex slot-exprs (nreverse sets))
                                        (push `(%inst-set ,obj ,i ,ex) sets)
                                        (setq i (+ i 1))))
                                  ,obj))
                             forms)))
                    ((eq struct-type 'list)
                     (push `(defun ,cname ,boa-ll
                              (list ,@(make-list initial-offset :initial-element nil)
                                    ,@(when named `(',name))
                                    ,@slot-exprs))
                           forms))
                    (t
                     (push `(defun ,cname ,boa-ll
                              (vector ,@(make-list initial-offset :initial-element nil)
                                      ,@(when named `(',name))
                                      ,@slot-exprs))
                           forms)))))))
        ;; Slot accessors & setters!
        (let ((idx 0))
          (dolist (s all-slots)
            (let* ((sn (car s))
                   (stype (caddr s))
                   (ro (cadddr s))
                   (acc (%struct-conc-sym conc-name sn))
                   (pos (+ offset idx)))
              (cond
                ((null struct-type)
                 (if (eq stype t)
                     (push `(defun ,acc (x) (%inst-ref x ,idx)) forms)
                     (push `(defun ,acc (x) (the ,stype (%inst-ref x ,idx))) forms))
                 (unless ro
                   (push `(defun (setf ,acc) (v x) (%inst-set x ,idx v)) forms)))
                ((eq struct-type 'list)
                 (push `(defun ,acc (x) (nth ,pos x)) forms)
                 (unless ro
                   (push `(defun (setf ,acc) (v x) (setf (nth ,pos x) v)) forms)))
                (t
                 (push `(defun ,acc (x) (aref x ,pos)) forms)
                 (unless ro
                   (push `(defun (setf ,acc) (v x) (setf (aref x ,pos) v)) forms)))))
            (setq idx (+ idx 1))))
        `(progn ,@(nreverse forms) ',name)))))
