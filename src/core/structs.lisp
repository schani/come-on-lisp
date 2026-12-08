;;;; Come On Lisp — Complete ANSI DEFSTRUCT (Fast WT_INSTANCE + Inheritance + BOA + List/Vector)

(in-package #:cl-user)

;;; ============================================================================
;;; Runtime Struct Layout Descriptor & Registry
;;;   Layout is a simple-vector: #(name ancestor-names slot-names print-fn print-style ctor initfunctions marker root-name ... name)
;;; ============================================================================

(defvar *struct-layouts* (make-hash-table :test 'eq))
(defvar *register-struct-class-hook* nil)
(defvar *struct-type-cells* (make-hash-table :test 'eq))

(defun %make-struct-layout (name ancestors slot-names print-fn &optional print-style ctor initfunctions)
  (let ((lay (%alloc-vec 8 (+ 9 (length ancestors)) 8)))
    (%svset lay 7 :%structure-lineage)
    (do ((names (cons name ancestors) (cdr names)) (i (+ 8 (length ancestors)) (1- i)))
        ((null names))
      (%svset lay i (car names)))
    (%svset lay 0 name)
    (%svset lay 1 ancestors)
    (%svset lay 2 slot-names)
    (%svset lay 3 print-fn)
    (%svset lay 4 print-style)
    (%svset lay 5 ctor)
    (%svset lay 6 initfunctions)
    ;; A leaf with a single definition can be tested by layout identity.
    ;; Invalidate that shortcut for existing code on inclusion or redefinition.
    (let ((old (gethash name *struct-type-cells*)))
      (if old (setf (cdr old) nil)
          (setf (gethash name *struct-type-cells*) (cons nil lay))))
    (dolist (parent ancestors)
      (let ((cell (gethash parent *struct-type-cells*)))
        (when cell (setf (cdr cell) nil))))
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

(defun %require-structure-by-name (object name)
  (unless (%struct-typep object name) (%type-error object name))
  object)

(defun %check-structure (object layout name depth)
  (declare (ignore layout depth))
  (%require-structure-by-name object name))

(defun %included-slot-default (parent index)
  (let ((fn (nth index (svref (%get-struct-layout parent) 6))))
    (when fn (funcall fn))))

(defun %checked-struct-element (value type)
  (unless (typep value type) (%type-error value type))
  value)

(defun copy-structure (struct)
  (unless (and (%instancep struct)
               (let ((layout (%inst-layout struct)))
                 (and (simple-vector-p layout) (not (eq (%svref layout 0) :%clos-class)))))
    (%type-error struct 'structure-object))
  (%rt-call 230 struct))

(defun %structure-equalp (x y)
  (declare (optimize (speed 3) (safety 0)))
  (let ((lay (%inst-layout x)))
    (when (and (eq lay (%inst-layout y))
               (not (and (%otherp lay) (= (the fixnum (%widetag-of lay)) 8)
                         (> (the fixnum (%hdr-data lay)) 0)
                         (eq (%svref lay 0) :%clos-class))))
      (let ((n (%hdr-data x)))
        (declare (type fixnum n))
        (macrolet ((slot-equalp (i)
                     `(let ((a (%inst-ref x ,i)) (b (%inst-ref y ,i)))
                        (or (eq a b) (equalp a b)))))
          (case n
            (0 t)
            (1 (slot-equalp 0))
            (2 (and (slot-equalp 0) (slot-equalp 1)))
            (3 (and (slot-equalp 0) (slot-equalp 1) (slot-equalp 2)))
            (t
             (dotimes (i n t)
               (declare (type fixnum i))
               (unless (slot-equalp i) (return nil))))))))))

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

  (defun %record-struct-info (name include slots &optional layout representation accessors)
    (when (get name '%declaration-name) (error "~S names a declaration" name))
    ;; Each slot has a name, initform, type, read-only flag and optional unbound flag.
    ;; A typed layout contains slot indices, quoted name tags and NIL padding.
    (setf (gethash name *col-struct-info*) (list name include slots layout representation accessors)))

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

  (defun %struct-slot-value-form (type form)
    (cond ((eq type t) form)
          ((member type '(fixnum double-float)) `(%checked-struct-element ,form ',type))
          (t (let ((value (gensym)))
               `(let ((,value ,form))
                  (unless (typep ,value ',type) (%type-error ,value ',type))
                  ,value)))))

  (defmacro %require-structure (object name)
    (let ((depth (loop for info = (%get-struct-info name) then (%get-struct-info (second info))
                       while (second info) count t)))
      `(%check-structure ,object (load-time-value (%get-struct-layout ',name)) ',name ,depth)))

  (defun %expand-structure-store (value receiver name index type)
    (let ((v (gensym)) (x (gensym)))
      `(let ((,v ,value) (,x ,receiver))
         (%require-structure ,x ,name)
         (%inst-set ,x ,index ,(%struct-slot-value-form type v)))))

  (defun %typed-struct-constructor (representation layout values)
    (let ((element-type (if (and (consp representation) (cdr representation))
                            (second representation) t)))
      (if (eq element-type t)
          `(,(if (eq representation 'list) 'list 'vector)
            ,@(mapcar (lambda (entry) (if (integerp entry) (nth entry values) entry)) layout))
          (let ((array (gensym "ARRAY-")))
            `(let ((,array (make-array ,(length layout) :element-type ',element-type)))
               ,@(do ((entries layout (cdr entries)) (i 0 (1+ i)) (sets nil))
                     ((null entries) (nreverse sets))
                   (let ((entry (car entries)))
                     (when entry
                       (push `(setf (aref ,array ,i)
                                    (%checked-struct-element ,(if (integerp entry) (nth entry values) entry) ',element-type))
                             sets))))
               ,array)))))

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
           (when args (setq copier (car args))))
          (:predicate
           (setq predicate-specified t)
           (when args (setq predicate (car args))))
          (:include
           (unless (and (symbolp (car args)) (car args)) (error "Invalid :INCLUDE ~S" args))
           (setq include (car args)
                 include-overrides (cdr args)))
          (:print-function
           (setq print-fn (car args)
                 print-style (when (car args) :function)))
          (:print-object
           (setq print-fn (car args)
                 print-style (when (car args) :object)))
          (:type
           (setq struct-type (if (member (car args) '((vector) (vector t)) :test #'equal)
                                 'vector (car args))))
          (:named
           (setq named t))
          (:initial-offset
           (setq initial-offset (car args))))))
    (unless constructor-specified
      (push (list (intern (concatenate 'string "MAKE-" (symbol-name name)))) constructors))
    (setq constructors (nreverse constructors))
    (when (and struct-type (not named) (not predicate-specified))
      (setq predicate nil))
    (when (and struct-type predicate (not named)) (error "Structure predicate requires :NAMED"))
    (when (and named (consp struct-type) (not (typep name (second struct-type))))
      (error "Structure name is incompatible with ~S" struct-type))
    ;; Inherit slots from :include parent if present!
    (let* ((parent-info (when include (%get-struct-info include)))
           (parent-slots (if parent-info (copy-list (caddr parent-info)) nil))
           (ancestors (if include
                          (let ((acc (list include)) (cur include))
                            (tagbody
                             lp
                               (when (eq name cur) (error "Circular structure inclusion for ~S" name))
                               (let ((pinfo (%get-struct-info cur)))
                                 (when (and pinfo (cadr pinfo))
                                   (setq cur (cadr pinfo))
                                   (push cur acc)
                                   (go lp))))
                            (nreverse acc))
                          nil)))
      (when (and include (or (null parent-info) (not (equal struct-type (fifth parent-info)))))
        (error "Cannot include ~S in structure ~S" include name))
      ;; Apply :include slot initform overrides
      (dolist (ov include-overrides)
        (let* ((parsed (%parse-slot-spec ov))
               (sn (car parsed)))
          (setq parent-slots
                (mapcar (lambda (ps)
                          (if (string= (symbol-name (car ps)) (symbol-name sn))
                              (if (and (consp ov) (not (eq (getf (cddr ov) :type :unspecified) :unspecified)))
                                  parsed
                                  (list* (first parsed) (second parsed) (third ps) (cdddr parsed)))
                              ps))
                        parent-slots))))
      (let* ((own-slots (mapcar #'%parse-slot-spec raw-slots))
             (all-slots (append parent-slots own-slots))
             (origins (loop for slot in all-slots
                            collect (if (and include (not struct-type) (member slot (third parent-info)))
                                        include name)))
             (defaults (loop for slot in all-slots for origin in origins for i from 0
                             collect (if (eq origin name) (second slot)
                                         `(%included-slot-default ',origin ,i))))
             (nslots (length all-slots))
             (slot-names (mapcar #'car all-slots))
             (parent-accessors (sixth parent-info))
             (accessors (loop for sn in slot-names for i from 0
                              collect (adjoin (%struct-conc-sym conc-name sn) (nth i parent-accessors))))
             (parent-layout (fourth parent-info))
             (tag-position (+ (length parent-layout) initial-offset))
             (layout (when struct-type
                       (append parent-layout (make-list initial-offset)
                               (when named (list `',name))
                               (do ((i (length parent-slots) (1+ i)) (indices nil))
                                   ((= i nslots) (nreverse indices))
                                 (push i indices)))))
             (element-type (if (and (consp struct-type) (cdr struct-type)) (second struct-type) t))
             (kw-ctor (let ((c (find-if (lambda (cs) (null (cdr cs))) constructors)))
                        (when c (car c))))
             (forms nil))
        (do ((names slot-names (cdr names))) ((null names))
          (when (member (car names) (cdr names) :test #'string=)
            (error 'program-error)))
        ;; Record compile-time metadata immediately!
        (%record-struct-info name include all-slots layout struct-type accessors)
        (push `(eval-when (:compile-toplevel :load-toplevel :execute)
                 (%record-struct-info ',name ',include ',all-slots ',layout ',struct-type ',accessors))
              forms)
        ;; Register runtime layout for normal (instance) structs
        (unless struct-type
          (push `(%make-struct-layout ',name ',ancestors ',slot-names
                                      ,(cond ((null print-fn) nil)
                                             ((symbolp print-fn) `',print-fn)
                                             (t `#',print-fn))
                                      ',print-style
                                      ',kw-ctor
                                      (list ,@(mapcar (lambda (s default)
                                                        (unless (fifth s) `(lambda () ,default)))
                                                      all-slots defaults)))
                forms))
        (when doc
          (push `(setf (documentation ',name 'structure) ,doc) forms)
          (unless struct-type
            (push `(setf (documentation ',name 'type) ,doc) forms)))
        ;; Predicate
        (when predicate
          (cond
            ((null struct-type)
             (push `(defun ,predicate (x)
                      (and (%instancep x)
                           (let ((layout (%inst-layout x))
                                 (cache (load-time-value (list nil))))
                             (or (and layout (eq layout (car cache)))
                                 (when (%struct-typep x ',name)
                                   (rplaca cache layout)
                                   t)))))
                   forms))
            ((and (eq struct-type 'list) named)
             (push `(defun ,predicate (x)
                      (do ((p x (cdr p)) (i 0 (1+ i)))
                          ((or (= i ,tag-position) (atom p))
                           (and (consp p) (eq (car p) ',name)))))
                   forms))
            ((and (or (eq struct-type 'vector) (and (consp struct-type) (eq (car struct-type) 'vector))) named)
             (push `(defun ,predicate (x)
                      (and (vectorp x) (> (length x) ,tag-position)
                           (eq (aref x ,tag-position) ',name)))
                   forms))))
        ;; Copier
        (when copier
          (cond
            ((null struct-type)
             (push (if (<= nslots 8)
                       `(defun ,copier (x)
                          (declare (optimize (speed 3) (safety 1)))
                          (%require-structure x ,name)
                          (locally (declare (optimize (safety 0)))
                            (if (= (the fixnum (%hdr-data x)) ,nslots)
                                (let ((copy (%alloc-instance (%inst-layout x) ,nslots)))
                                  ,@(loop for i below nslots collect `(%inst-set copy ,i (%inst-ref x ,i)))
                                  copy)
                                (copy-structure x))))
                       `(defun ,copier (x)
                          (%require-structure x ,name)
                          (copy-structure x)))
                   forms))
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
                       (kparams (mapcar (lambda (s var default)
                                          (list (list (intern (symbol-name (car s)) :keyword) var) default))
                                        all-slots vars defaults))
                       (values (loop for slot in all-slots for var in vars collect (%struct-slot-value-form (third slot) var))))
                  (cond
                    ((null struct-type)
                     (let ((obj (gensym "ST-")))
                       (push `(defun ,cname (&key ,@kparams)
                                (declare (col::structure-slot-origins ,@origins))
                                (let ((,obj (%alloc-instance (%get-struct-layout ',name) ,nslots)))
                                  ,@(let ((sets nil) (i 0))
                                      (dolist (var values (nreverse sets))
                                        (push `(%inst-set ,obj ,i ,var) sets)
                                        (setq i (+ i 1))))
                                  ,obj))
                             forms)))
                    (t
                     (push `(defun ,cname (&key ,@kparams)
                              ,(%typed-struct-constructor struct-type layout values))
                           forms))))
                ;; BOA constructor: (cname boa-ll)
                (let* ((mode nil)
                       (boa-ll
                         (mapcar (lambda (param)
                                   (cond ((member param lambda-list-keywords) (setq mode param) param)
                                         ((and (member mode '(&optional &key))
                                               (or (symbolp param) (null (cdr param))))
                                          (let* ((arg (if (consp param) (car param) param))
                                                 (index (position (if (consp arg) (second arg) arg) slot-names)))
                                            (if index (list arg (nth index defaults)) param)))
                                         (t param)))
                                 (cadr cspec)))
                       (bound-vars (%boa-arg-vars boa-ll))
                       (uninitialized
                         (loop for param in (cdr (member '&aux boa-ll))
                               when (or (symbolp param) (null (cdr param)))
                               collect (if (consp param) (car param) param)))
                       (slot-exprs
                         (mapcar (lambda (s default)
                                   (unless (member (car s) uninitialized)
                                     (%struct-slot-value-form (third s) (if (member (car s) bound-vars) (car s) default))))
                                 all-slots defaults)))
                  (cond
                    ((null struct-type)
                     (let ((obj (gensym "ST-")))
                       (push `(defun ,cname ,boa-ll
                                (let ((,obj (%alloc-instance (%get-struct-layout ',name) ,nslots)))
                                  ,@(let ((sets nil) (i 0))
                                      (dolist (ex slot-exprs (nreverse sets))
                                        (unless (member (nth i slot-names) uninitialized)
                                          (push `(%inst-set ,obj ,i ,ex) sets))
                                        (setq i (+ i 1))))
                                  ,obj))
                             forms)))
                    (t
                     (push `(defun ,cname ,boa-ll
                              ,(%typed-struct-constructor struct-type layout slot-exprs))
                           forms)))))))
        ;; Slot accessors & setters!
        (let ((idx 0))
          (dolist (s all-slots)
            (let* ((stype (caddr s))
                   (ro (cadddr s))
                   (acc (%struct-conc-sym conc-name (car s)))
                   (pos (when struct-type (position idx layout))))
              (cond
                ((member acc (nth idx parent-accessors)))
                ((null struct-type)
                 (let ((guard `(%require-structure x ,name)))
                   (push `(defun ,acc (x) ,guard (the ,stype (%inst-ref x ,idx))) forms)
                   (unless ro
                     (push `(defun (setf ,acc) (v x)
                              ,guard (%inst-set x ,idx ,(%struct-slot-value-form (third s) 'v))) forms)
                     (push `(define-compiler-macro (setf ,acc) (value object)
                              (%expand-structure-store value object ',name ,idx ',stype)) forms))))
                ((eq struct-type 'list)
                 (push `(defun ,acc (x) ,(if (< pos 4)
                                              (list (nth pos '(car cadr caddr cadddr)) 'x)
                                              `(nth ,pos x))) forms)
                 (unless ro
                   (push `(defun (setf ,acc) (v x) (setf (nth ,pos x) ,(%struct-slot-value-form (third s) 'v))) forms)))
                (t
                 (push `(defun ,acc (x) (aref x ,pos)) forms)
                 (push `(define-compiler-macro ,acc (object) (list 'aref object ,pos)) forms)
                 (unless ro
                   (push `(defun (setf ,acc) (v x)
                            (setf (aref x ,pos) ,(%struct-slot-value-form (third s) (if (eq element-type t) 'v `(%checked-struct-element v ',element-type)))))
                         forms)
                   (when (and (eq element-type t) (eq stype t))
                     (push `(define-compiler-macro (setf ,acc) (value object)
                              (let ((v (gensym)))
                                (list 'let (list (list v value))
                                      (list 'setf (list 'aref object ,pos) v)))) forms))))))
            (setq idx (+ idx 1))))
        `(progn ,@(nreverse forms) ',name)))))
