;;;; Come On Lisp — Complete ANSI CLOS + AMOP (COL-MOP)
;;;; DEFCLASS, DEFGENERIC, DEFMETHOD, MAKE-INSTANCE, SLOT-VALUE, WITH-SLOTS,
;;;; WITH-ACCESSORS, IN-PLACE CHANGE-CLASS, REINITIALIZE-INSTANCE,
;;;; Forward-Referenced Superclasses, Lazy Finalization, :ALLOCATION :CLASS,
;;;; Custom Metaclasses, Funcallable Standard Objects, Slot/Method/EQL Metaobjects,
;;;; DEFINE-METHOD-COMBINATION + All 10 Standard Combinations, Fast Inline Dispatch Cache!

(in-package #:cl-user)

;;; ============================================================================
;;; Class Descriptor Representation (18-slot Simple-Vector)
;;;   0:  :%clos-class marker
;;;   1:  name (symbol)
;;;   2:  direct-superclasses (list of class descriptors)
;;;   3:  cpl (list of class descriptors, most-specific first)
;;;   4:  direct-slots (list of direct-slot-definition instances)
;;;   5:  effective-slots (simple-vector of effective-slot-definition instances)
;;;   6:  slot-index-map (hash-table: instance slot-name -> fixnum index in slots-vec)
;;;   7:  initarg-map (alist: initarg-kw -> slot-name)
;;;   8:  default-initargs (alist: (initarg-kw initform initfn))
;;;   9:  class-id (unique fixnum for O(1) GF dispatch cache)
;;;   10: kind (:built-in-class :standard-class :structure-class :forward-referenced-class :funcallable-standard-class)
;;;   11: metaclass (class descriptor of this class)
;;;   12: direct-subclasses (list of class descriptors)
;;;   13: finalized-p (boolean)
;;;   14: prototype (lazily allocated instance)
;;;   15: class-slots-ht (hash-table: :class slot-name -> (cons val nil))
;;;   16: direct-default-initargs (alist: (initarg-kw initform initfn))
;;;   17: meta-slots (hash-table for custom metaclass slots on this class object, or nil)
;;; ============================================================================

(defvar *clos-classes* (make-hash-table :test 'eq))
(defvar *clos-class-id-counter* 0)
(defvar *clos-generic-functions* (make-hash-table :test 'equal))
(defvar *clos-gf-by-fn* (make-hash-table :test 'eq))
(defvar *clos-funcallable-instances* (make-hash-table :test 'eq)) ; closure -> (list backing-inst fn-cell)
(defvar *clos-eql-specializers* (make-hash-table :test 'eql))
(defvar *clos-method-combinations* (make-hash-table :test 'eq))
(defvar *clos-direct-methods* (make-hash-table :test 'eq)) ; specializer -> list of methods
(defvar *%clos-unbound-slot* (make-symbol "%UNBOUND-SLOT"))
(defvar *%clos-custom-svuc-p* nil)

(defun %clos-class-p (x)
  (and (simple-vector-p x)
       (= (length x) 18)
       (eq (svref x 0) :%clos-class)))

(defun %cls-name (c)             (svref c 1))
(defun %cls-supers (c)           (svref c 2))
(defun %cls-cpl (c)              (svref c 3))
(defun %cls-dslots (c)           (svref c 4))
(defun %cls-eslots (c)           (svref c 5))
(defun %cls-slot-map (c)         (svref c 6))
(defun %cls-initargs (c)         (svref c 7))
(defun %cls-def-inits (c)        (svref c 8))
(defun %cls-id (c)               (svref c 9))
(defun %cls-kind (c)             (svref c 10))
(defun %cls-metaclass (c)        (svref c 11))
(defun %cls-subclasses (c)       (svref c 12))
(defun %cls-finalized-p (c)      (svref c 13))
(defun %cls-prototype (c)        (svref c 14))
(defun %cls-class-slots (c)      (svref c 15))
(defun %cls-direct-def-inits (c) (svref c 16))
(defun %cls-meta-slots (c)       (svref c 17))

(defun %alloc-class-vec (name kind metaclass)
  (let ((c (%alloc-vec 8 18 8))
        (id (setq *clos-class-id-counter* (+ *clos-class-id-counter* 1))))
    (%svset c 0 :%clos-class)
    (%svset c 1 name)
    (%svset c 2 nil)
    (%svset c 3 nil)
    (%svset c 4 nil)
    (%svset c 5 (%alloc-vec 8 0 8))
    (%svset c 6 (make-hash-table :test 'eq))
    (%svset c 7 nil)
    (%svset c 8 nil)
    (%svset c 9 id)
    (%svset c 10 kind)
    (%svset c 11 metaclass)
    (%svset c 12 nil)
    (%svset c 13 nil)
    (%svset c 14 nil)
    (%svset c 15 (make-hash-table :test 'eq))
    (%svset c 16 nil)
    (%svset c 17 nil)
    c))

(defun class-name (class)
  (if (%clos-class-p class) (%cls-name class) nil))

(defun (setf class-name) (new-name class)
  (when (%clos-class-p class)
    (%svset class 1 new-name))
  new-name)

(defun find-class (name &optional (errorp t) env)
  (declare (ignore env))
  (let ((c (gethash name *clos-classes*)))
    (cond
      (c c)
      (errorp (error "FIND-CLASS: no class named ~S" name))
      (t nil))))

(defun (setf find-class) (new-val name &optional errorp env)
  (declare (ignore errorp env))
  (if new-val
      (setf (gethash name *clos-classes*) new-val)
      (remhash name *clos-classes*))
  new-val)

;;; ============================================================================
;;; Slot Definition Representation (Simple-Vector Metaobject for Fast Access)
;;;   0: :%clos-slot-def
;;;   1: kind (:direct or :effective)
;;;   2: name
;;;   3: initargs
;;;   4: initform
;;;   5: initfunction
;;;   6: allocation (:instance or :class)
;;;   7: type
;;;   8: readers (direct only)
;;;   9: writers (direct only)
;;;   10: location (fixnum index for :instance, cons cell for :class, nil for direct)
;;;   11: documentation
;;; ============================================================================

(defun %slot-def-p (x)
  (and (simple-vector-p x)
       (= (length x) 12)
       (eq (svref x 0) :%clos-slot-def)))

(defun %make-slot-def (kind name initargs initform initfn allocation type readers writers location doc)
  (let ((sd (%alloc-vec 8 12 8)))
    (%svset sd 0 :%clos-slot-def)
    (%svset sd 1 kind)
    (%svset sd 2 name)
    (%svset sd 3 initargs)
    (%svset sd 4 initform)
    (%svset sd 5 initfn)
    (%svset sd 6 (or allocation :instance))
    (%svset sd 7 (or type t))
    (%svset sd 8 readers)
    (%svset sd 9 writers)
    (%svset sd 10 location)
    (%svset sd 11 doc)
    sd))

(defun col-mop::slot-definition-name (sd)
  (if (%slot-def-p sd) (svref sd 2) (%raw-slot-value sd 'name)))
(defun col-mop::slot-definition-initargs (sd)
  (if (%slot-def-p sd) (svref sd 3) (if (%raw-slot-boundp sd 'initargs) (%raw-slot-value sd 'initargs) nil)))
(defun col-mop::slot-definition-initform (sd)
  (if (%slot-def-p sd) (svref sd 4) (if (%raw-slot-boundp sd 'initform) (%raw-slot-value sd 'initform) nil)))
(defun col-mop::slot-definition-initfunction (sd)
  (if (%slot-def-p sd) (svref sd 5) (if (%raw-slot-boundp sd 'initfunction) (%raw-slot-value sd 'initfunction) nil)))
(defun col-mop::slot-definition-allocation (sd)
  (if (%slot-def-p sd) (svref sd 6) (if (%raw-slot-boundp sd 'allocation) (%raw-slot-value sd 'allocation) :instance)))
(defun col-mop::slot-definition-type (sd)
  (if (%slot-def-p sd) (svref sd 7) (if (%raw-slot-boundp sd 'type) (%raw-slot-value sd 'type) t)))
(defun col-mop::slot-definition-readers (sd)
  (if (%slot-def-p sd) (svref sd 8) (if (%raw-slot-boundp sd 'readers) (%raw-slot-value sd 'readers) nil)))
(defun col-mop::slot-definition-writers (sd)
  (if (%slot-def-p sd) (svref sd 9) (if (%raw-slot-boundp sd 'writers) (%raw-slot-value sd 'writers) nil)))
(defun col-mop::slot-definition-location (sd)
  (if (%slot-def-p sd) (svref sd 10) (if (%raw-slot-boundp sd 'location) (%raw-slot-value sd 'location) nil)))
(defun %sd-set-location (sd loc)
  (if (%slot-def-p sd) (%svset sd 10 loc) (%raw-set-slot-value loc sd 'location)))
(defun %sd-doc (sd)
  (if (%slot-def-p sd) (svref sd 11) (if (%raw-slot-boundp sd 'documentation) (%raw-slot-value sd 'documentation) nil)))

;;; ============================================================================
;;; EQL Specializer Metaobject (Simple-Vector: #(:%clos-eql-spec object))
;;; ============================================================================

(defun %eql-spec-p (x)
  (and (simple-vector-p x)
       (= (length x) 2)
       (eq (svref x 0) :%clos-eql-spec)))

(defun col-mop::intern-eql-specializer (object)
  (or (gethash object *clos-eql-specializers*)
      (let ((sp (%alloc-vec 8 2 8)))
        (%svset sp 0 :%clos-eql-spec)
        (%svset sp 1 object)
        (setf (gethash object *clos-eql-specializers*) sp)
        sp)))

(defun col-mop::eql-specializer-object (sp)
  (if (%eql-spec-p sp)
      (svref sp 1)
      (error "EQL-SPECIALIZER-OBJECT: ~S is not an eql-specializer" sp)))

;;; ============================================================================
;;; Method Metaobject Representation (8-slot Simple-Vector)
;;;   0: :%clos-method
;;;   1: qualifiers (list)
;;;   2: specializers (list of class or eql-specializer)
;;;   3: function (raw method lambda taking args)
;;;   4: lambda-list (specialized lambda-list)
;;;   5: generic-function (callable GF closure, or nil)
;;;   6: slot-definition (for reader/writer methods, or nil)
;;;   7: method-class (standard-method / reader / writer)
;;; ============================================================================

(defun %clos-method-p (x)
  (and (simple-vector-p x)
       (= (length x) 8)
       (eq (svref x 0) :%clos-method)))

(defun method-qualifiers (m)               (svref m 1))
(defun col-mop::method-specializers (m)    (svref m 2))
(defun col-mop::method-function (m)        (svref m 3))
(defun col-mop::method-lambda-list (m)     (svref m 4))
(defun col-mop::method-generic-function (m)(svref m 5))
(defun col-mop::accessor-method-slot-definition (m) (svref m 6))

(defun function-keywords (method)
  (let ((ll (col-mop::method-lambda-list method))
        (in-key nil)
        (keys nil)
        (aok nil))
    (dolist (item ll)
      (cond
        ((eq item '&key) (setq in-key t))
        ((eq item '&allow-other-keys) (setq aok t in-key nil))
        ((eq item '&aux) (setq in-key nil))
        (in-key
         (let* ((vspec (if (consp item) (first item) item))
                (kw (if (consp vspec) (first vspec)
                        (intern (symbol-name vspec) *keyword-package*))))
           (push kw keys)))))
    (values (nreverse keys) aok)))

;;; ============================================================================
;;; CPL Linearization (CLOS Topological Sort)
;;; ============================================================================

(defun %compute-cpl (cls direct-supers)
  (let ((all-classes (list cls))
        (edges nil)) ; list of (before . after)
    (labels ((collect (c supers)
               (let ((prev c))
                 (dolist (s supers)
                   (push (cons prev s) edges)
                   (setq prev s)
                   (unless (member s all-classes :test #'eq)
                     (push s all-classes)
                     (collect s (%cls-supers s)))))))
      (collect cls direct-supers))
    (let ((result nil)
          (remaining (copy-list all-classes)))
      (tagbody
       lp
         (when (null remaining) (return-from %compute-cpl (nreverse result)))
         (let ((cands nil))
           (dolist (c remaining)
             (unless (some (lambda (e)
                             (and (eq (cdr e) c)
                                  (member (car e) remaining :test #'eq)))
                           edges)
               (push c cands)))
           (when (null cands)
             (error "Inconsistent class precedence list for ~S" (%cls-name cls)))
           (let ((chosen (if (= (length cands) 1)
                             (car cands)
                             (let ((best (car cands)))
                               (dolist (r result)
                                 (let ((hit (find-if (lambda (c) (member c (%cls-supers r) :test #'eq))
                                                     cands)))
                                   (when hit (setq best hit) (return))))
                               best))))
             (push chosen result)
             (setq remaining (remove chosen remaining :test #'eq))))
         (go lp)))))

(defun %register-direct-subclass (super sub)
  (unless (member sub (%cls-subclasses super) :test #'eq)
    (%svset super 12 (cons sub (%cls-subclasses super)))))

(defun %unregister-direct-subclass (super sub)
  (%svset super 12 (remove sub (%cls-subclasses super) :test #'eq)))

;;; ============================================================================
;;; Bootstrap Built-in & Metaobject Class Hierarchy
;;; ============================================================================

(defun %make-boot-class (name super-names kind &optional metaclass)
  (let* ((supers (mapcar (lambda (sn) (find-class sn)) super-names))
         (c (%alloc-class-vec name kind metaclass)))
    (%svset c 2 supers)
    (dolist (s supers) (%register-direct-subclass s c))
    (%svset c 3 (%compute-cpl c supers))
    (%svset c 13 t)
    (setf (gethash name *clos-classes*) c)
    c))

;; Core root & metaobject hierarchy
(defvar *class-t*                (%make-boot-class 't nil :built-in-class))
(defvar *class-standard-object*  (%make-boot-class 'standard-object '(t) :standard-class))
(defvar *class-structure-object* (%make-boot-class 'structure-object '(t) :structure-class))
(defvar *class-function*         (%make-boot-class 'function '(t) :built-in-class))
(defvar *class-metaobject*       (%make-boot-class 'col-mop::metaobject '(standard-object) :standard-class))
(defvar *class-specializer*      (%make-boot-class 'col-mop::specializer '(col-mop::metaobject) :standard-class))
(defvar *class-eql-specializer*  (%make-boot-class 'col-mop::eql-specializer '(col-mop::specializer) :standard-class))
(defvar *class-class*            (%make-boot-class 'class '(col-mop::specializer) :standard-class))
(defvar *class-built-in-class*   (%make-boot-class 'built-in-class '(class) :standard-class))
(defvar *class-forward-referenced-class*
  (%make-boot-class 'col-mop::forward-referenced-class '(class) :standard-class))
(defvar *class-standard-class*   (%make-boot-class 'standard-class '(class) :standard-class))
(defvar *class-structure-class*  (%make-boot-class 'structure-class '(class) :standard-class))
(defvar *class-funcallable-standard-class*
  (%make-boot-class 'col-mop::funcallable-standard-class '(class) :standard-class))
(defvar *class-funcallable-standard-object*
  (%make-boot-class 'col-mop::funcallable-standard-object '(standard-object function) :funcallable-standard-class))
(defvar *class-generic-function*
  (%make-boot-class 'generic-function '(col-mop::metaobject col-mop::funcallable-standard-object) :funcallable-standard-class))
(defvar *class-standard-generic-function*
  (%make-boot-class 'standard-generic-function '(generic-function) :funcallable-standard-class))
(defvar *class-method*           (%make-boot-class 'method '(col-mop::metaobject) :standard-class))
(defvar *class-standard-method*  (%make-boot-class 'standard-method '(method) :standard-class))
(defvar *class-standard-accessor-method*
  (%make-boot-class 'col-mop::standard-accessor-method '(standard-method) :standard-class))
(defvar *class-standard-reader-method*
  (%make-boot-class 'col-mop::standard-reader-method '(col-mop::standard-accessor-method) :standard-class))
(defvar *class-standard-writer-method*
  (%make-boot-class 'col-mop::standard-writer-method '(col-mop::standard-accessor-method) :standard-class))
(defvar *class-slot-definition*  (%make-boot-class 'col-mop::slot-definition '(col-mop::metaobject) :standard-class))
(defvar *class-direct-slot-definition*
  (%make-boot-class 'col-mop::direct-slot-definition '(col-mop::slot-definition) :standard-class))
(defvar *class-effective-slot-definition*
  (%make-boot-class 'col-mop::effective-slot-definition '(col-mop::slot-definition) :standard-class))
(defvar *class-standard-slot-definition*
  (%make-boot-class 'col-mop::standard-slot-definition '(col-mop::slot-definition) :standard-class))
(%svset *class-standard-slot-definition* 4
  (list (%make-slot-def :direct 'name '(:name) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'initargs '(:initargs) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'initform '(:initform) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'initfunction '(:initfunction :initfn) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'allocation '(:allocation) ':instance (lambda () :instance) :instance t nil nil nil nil)
        (%make-slot-def :direct 'type '(:type) 't (lambda () t) :instance t nil nil nil nil)
        (%make-slot-def :direct 'readers '(:readers) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'writers '(:writers) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'location '(:location) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'documentation '(:documentation) nil nil :instance t nil nil nil nil)))
(defvar *class-standard-direct-slot-definition*
  (%make-boot-class 'col-mop::standard-direct-slot-definition
                    '(col-mop::standard-slot-definition col-mop::direct-slot-definition) :standard-class))
(defvar *class-standard-effective-slot-definition*
  (%make-boot-class 'col-mop::standard-effective-slot-definition
                    '(col-mop::standard-slot-definition col-mop::effective-slot-definition) :standard-class))
(defvar *class-method-combination*
  (%make-boot-class 'method-combination '(col-mop::metaobject) :standard-class))

;; Patch metaclass pointers on bootstrap classes
(dolist (c (list *class-t* *class-function*))
  (%svset c 11 *class-built-in-class*))
(%svset *class-structure-object* 11 *class-structure-class*)
(dolist (c (list *class-standard-object* *class-metaobject* *class-specializer*
                 *class-eql-specializer* *class-class* *class-built-in-class*
                 *class-forward-referenced-class* *class-standard-class*
                 *class-structure-class* *class-funcallable-standard-class*
                 *class-method* *class-standard-method* *class-standard-accessor-method*
                 *class-standard-reader-method* *class-standard-writer-method*
                 *class-slot-definition* *class-direct-slot-definition*
                 *class-effective-slot-definition* *class-standard-slot-definition*
                 *class-standard-direct-slot-definition* *class-standard-effective-slot-definition*
                 *class-method-combination*))
  (%svset c 11 *class-standard-class*))
(dolist (c (list *class-funcallable-standard-object* *class-generic-function*
                 *class-standard-generic-function*))
  (%svset c 11 *class-funcallable-standard-class*))

(defun %make-builtin-class (name super-names)
  (%make-boot-class name super-names :built-in-class *class-built-in-class*))

;; Built-in ANSI CL classes
(defvar *class-number*              (%make-builtin-class 'number '(t)))
(defvar *class-real*                (%make-builtin-class 'real '(number)))
(defvar *class-rational*            (%make-builtin-class 'rational '(real)))
(defvar *class-integer*             (%make-builtin-class 'integer '(rational)))
(defvar *class-fixnum*              (%make-builtin-class 'fixnum '(integer)))
(defvar *class-bignum*              (%make-builtin-class 'bignum '(integer)))
(defvar *class-ratio*               (%make-builtin-class 'ratio '(rational)))
(defvar *class-float*               (%make-builtin-class 'float '(real)))
(defvar *class-single-float*        (%make-builtin-class 'single-float '(float)))
(defvar *class-double-float*        (%make-builtin-class 'double-float '(float)))
(defvar *class-complex*             (%make-builtin-class 'complex '(number)))
(defvar *class-symbol*              (%make-builtin-class 'symbol '(t)))
(defvar *class-sequence*            (%make-builtin-class 'sequence '(t)))
(defvar *class-list*                (%make-builtin-class 'list '(sequence)))
(defvar *class-null*                (%make-builtin-class 'null '(symbol list)))
(defvar *class-cons*                (%make-builtin-class 'cons '(list)))
(defvar *class-character*           (%make-builtin-class 'character '(t)))
(defvar *class-array*               (%make-builtin-class 'array '(t)))
(defvar *class-vector*              (%make-builtin-class 'vector '(array sequence)))
(defvar *class-string*              (%make-builtin-class 'string '(vector)))
(defvar *class-bit-vector*          (%make-builtin-class 'bit-vector '(vector)))
(defvar *class-hash-table*          (%make-builtin-class 'hash-table '(t)))
(defvar *class-package*             (%make-builtin-class 'package '(t)))
(defvar *class-stream*              (%make-builtin-class 'stream '(t)))
(defvar *class-file-stream*         (%make-builtin-class 'file-stream '(stream)))
(defvar *class-string-stream*       (%make-builtin-class 'string-stream '(stream)))
(defvar *class-synonym-stream*      (%make-builtin-class 'synonym-stream '(stream)))
(defvar *class-broadcast-stream*    (%make-builtin-class 'broadcast-stream '(stream)))
(defvar *class-concatenated-stream* (%make-builtin-class 'concatenated-stream '(stream)))
(defvar *class-echo-stream*         (%make-builtin-class 'echo-stream '(stream)))
(defvar *class-two-way-stream*      (%make-builtin-class 'two-way-stream '(stream)))
(defvar *class-pathname*            (%make-builtin-class 'pathname '(t)))
(defvar *class-logical-pathname*    (%make-builtin-class 'logical-pathname '(pathname)))
(defvar *class-readtable*           (%make-builtin-class 'readtable '(t)))
(defvar *class-random-state*        (%make-builtin-class 'random-state '(t)))
(defvar *class-restart*             (%make-builtin-class 'restart '(t)))

(defun class-of (obj)
  (cond
    ((%instancep obj)
     (let ((layout (%inst-layout obj)))
       (if (%clos-class-p layout)
           layout
           (if (simple-vector-p layout)
               (or (gethash (svref layout 0) *clos-classes*) *class-structure-object*)
               *class-structure-object*))))
    ((%clos-class-p obj) (%cls-metaclass obj))
    ((%clos-method-p obj) (or (svref obj 7) *class-standard-method*))
    ((%slot-def-p obj)
     (if (eq (svref obj 1) :direct)
         *class-standard-direct-slot-definition*
         *class-standard-effective-slot-definition*))
    ((%eql-spec-p obj) *class-eql-specializer*)
    ((functionp obj)
     (let ((fi (gethash obj *clos-funcallable-instances*)))
       (if fi
           (%inst-layout (car fi))
           (let ((gf (gethash obj *clos-gf-by-fn*)))
             (if gf (or (svref gf 12) *class-standard-generic-function*) *class-function*)))))
    ((fixnump obj) *class-fixnum*)
    ((null obj) *class-null*)
    ((consp obj) *class-cons*)
    ((symbolp obj) *class-symbol*)
    ((characterp obj) *class-character*)
    ((single-float-p obj) *class-single-float*)
    ((double-float-p obj) *class-double-float*)
    ((bignump obj) *class-bignum*)
    ((ratiop obj) *class-ratio*)
    ((complexp obj) *class-complex*)
    ((stringp obj) *class-string*)
    ((bit-vector-p obj) *class-bit-vector*)
    ((vectorp obj) *class-vector*)
    ((arrayp obj) *class-array*)
    ((hash-table-p obj) *class-hash-table*)
    ((packagep obj) *class-package*)
    ((%otherp-wt obj 23)
     (case (%obj-ref obj 0)
       (:fd *class-file-stream*)
       ((:string-in :string-out) *class-string-stream*)
       (:synonym *class-synonym-stream*)
       (:broadcast *class-broadcast-stream*)
       (:concatenated *class-concatenated-stream*)
       (:echo *class-echo-stream*)
       (:two-way *class-two-way-stream*)
       (otherwise *class-stream*)))
    ((pathnamep obj)
     (if (stringp (%obj-ref obj 0)) *class-logical-pathname* *class-pathname*))
    ((readtablep obj) *class-readtable*)
    ((random-state-p obj) *class-random-state*)
    (t *class-t*)))

(defun %ensure-finalized (cls)
  (unless (%cls-finalized-p cls)
    (%finalize-class-internal cls))
  cls)

(defun %clos-subclassp (c1 c2)
  (when (eq c1 c2) (return-from %clos-subclassp t))
  (let ((cpl (%cls-cpl c1)))
    (when (and (null cpl) (not (eq (%cls-kind c1) :forward-referenced-class)))
      (ignore-errors (%finalize-class-internal c1))
      (setq cpl (%cls-cpl c1)))
    (not (null (member c2 cpl :test #'eq)))))

(defun col-mop::subclassp (c1 c2)
  (let ((a (if (symbolp c1) (find-class c1) c1))
        (b (if (symbolp c2) (find-class c2) c2)))
    (%clos-subclassp a b)))

(defun %clos-typep (obj typespec)
  (let ((target (if (%clos-class-p typespec)
                    typespec
                    (and (symbolp typespec) (gethash typespec *clos-classes*)))))
    (when target
      (%clos-subclassp (class-of obj) target))))

;;; ============================================================================
;;; Forward-Referenced Classes, Finalization & Structure Class Integration
;;; ============================================================================

(defun %ensure-forward-referenced-class (name)
  (or (gethash name *clos-classes*)
      (let ((c (%alloc-class-vec name :forward-referenced-class *class-forward-referenced-class*)))
        (setf (gethash name *clos-classes*) c)
        c)))

(defun %invalidate-all-gf-caches ()
  (maphash (lambda (k gf)
             (declare (ignore k))
             (%svset gf 3 nil)
             (%svset gf 4 nil)
             (%svset gf 9 (%alloc-vec 8 64 8))
             (clrhash (svref gf 5)))
           *clos-generic-functions*))

(defun %can-finalize-p (cls)
  (and (not (eq (%cls-kind cls) :forward-referenced-class))
       (every (lambda (s) (%can-finalize-p s)) (%cls-supers cls))))

(defun %default-compute-slots (cls)
  (let* ((cpl (%cls-cpl cls))
         (mc (%cls-metaclass cls))
         (custom-mc-p (and (fboundp 'col-mop::compute-effective-slot-definition)
                           (not (eq mc *class-standard-class*))
                           (not (eq mc *class-funcallable-standard-class*))
                           (not (eq mc *class-structure-class*))
                           (not (eq mc *class-built-in-class*)))))
    (if custom-mc-p
        (let ((slot-order nil)
              (dsd-groups (make-hash-table :test 'eq)))
          ;; Collect direct slot definitions in most-specific-first order (CPL order)
          (dolist (sc cpl)
            (dolist (dsd (%cls-dslots sc))
              (let ((sname (col-mop::slot-definition-name dsd)))
                (multiple-value-bind (cur found) (gethash sname dsd-groups)
                  (unless found (push sname slot-order))
                  (setf (gethash sname dsd-groups) (cons dsd cur))))))
          (let ((res nil))
            (dolist (sname (nreverse slot-order) (nreverse res))
              (let ((dsds (nreverse (gethash sname dsd-groups))))
                (push (col-mop::compute-effective-slot-definition cls sname dsds) res)))))
        (let ((slot-order nil)
              (slot-merged (make-hash-table :test 'eq))
              (class-slots-ht (%cls-class-slots cls)))
          (dolist (sc (reverse cpl))
            ;; Merge direct slots
            (dolist (dsd (%cls-dslots sc))
              (let* ((sname (col-mop::slot-definition-name dsd))
                     (prev (gethash sname slot-merged)))
                (unless prev (push sname slot-order))
                (let* ((initargs (append (col-mop::slot-definition-initargs dsd)
                                         (when prev (col-mop::slot-definition-initargs prev))))
                       (has-fn (col-mop::slot-definition-initfunction dsd))
                       (initform (if has-fn
                                     (col-mop::slot-definition-initform dsd)
                                     (when prev (col-mop::slot-definition-initform prev))))
                       (initfn (or has-fn (when prev (col-mop::slot-definition-initfunction prev))))
                       (alloc (or (col-mop::slot-definition-allocation dsd)
                                  (when prev (col-mop::slot-definition-allocation prev))
                                  :instance))
                       (stype (let ((t1 (col-mop::slot-definition-type dsd))
                                    (t2 (when prev (col-mop::slot-definition-type prev))))
                                (cond ((and t2 (not (eq t2 t)) (not (eq t1 t))) `(and ,t1 ,t2))
                                      ((not (eq t1 t)) t1)
                                      (t2 t2)
                                      (t t))))
                       (doc (or (%sd-doc dsd) (when prev (%sd-doc prev))))
                       ;; For :class allocation, inherit shared cons cell from defining superclass!
                       (loc (when (eq alloc :class)
                              (or (and (not (eq sc cls))
                                       (gethash sname (%cls-class-slots sc)))
                                  (gethash sname class-slots-ht)
                                  (let ((cell (cons *%clos-unbound-slot* nil)))
                                    (when initfn (rplaca cell (funcall initfn)))
                                    cell)))))
                  (setf (gethash sname slot-merged)
                        (%make-slot-def :effective sname initargs initform initfn
                                        alloc stype nil nil loc doc))))))
          (let ((res nil))
            (dolist (sname (nreverse slot-order) (nreverse res))
              (push (gethash sname slot-merged) res)))))))

(defun %finalize-class-internal (cls)
  (when (eq (%cls-kind cls) :forward-referenced-class)
    (error "FINALIZE-INHERITANCE: cannot finalize forward-referenced class ~S" (%cls-name cls)))
  ;; Finalize all superclasses first
  (dolist (s (%cls-supers cls))
    (unless (%cls-finalized-p s)
      (%finalize-class-internal s)))
  (let ((cpl (%compute-cpl cls (%cls-supers cls))))
    (%svset cls 3 cpl)
    ;; Compute default initargs across CPL (least-specific to most-specific)
    (let ((merged-def-inits nil)
          (class-slots-ht (%cls-class-slots cls)))
      (dolist (sc (reverse cpl))
        (dolist (di (%cls-direct-def-inits sc))
          (setq merged-def-inits
                (cons di (remove (car di) merged-def-inits :key #'car :test #'eq)))))
      ;; Compute effective slots (calling customizable col-mop::compute-slots for custom metaclasses)
      (let* ((mc (%cls-metaclass cls))
             (esd-list (if (and (fboundp 'col-mop::compute-slots)
                                (not (eq mc *class-standard-class*))
                                (not (eq mc *class-funcallable-standard-class*))
                                (not (eq mc *class-structure-class*))
                                (not (eq mc *class-built-in-class*)))
                           (col-mop::compute-slots cls)
                           (%default-compute-slots cls)))
             (nslots (length esd-list))
             (evec (%alloc-vec 8 nslots 8))
             (smap (make-hash-table :test 'eq))
             (imap nil)
             (inst-idx 0)
             (ei 0))
        (dolist (esd esd-list)
          (let ((sname (col-mop::slot-definition-name esd)))
            (if (eq (col-mop::slot-definition-allocation esd) :class)
                (let ((cell (or (col-mop::slot-definition-location esd)
                                (let ((inh nil))
                                  (dolist (sc (cdr cpl) inh)
                                    (let ((c (gethash sname (%cls-class-slots sc))))
                                      (when c (setq inh c) (return inh)))))
                                (gethash sname class-slots-ht)
                                (let ((c (cons *%clos-unbound-slot* nil))
                                      (fn (col-mop::slot-definition-initfunction esd)))
                                  (when fn (rplaca c (funcall fn)))
                                  c))))
                  (%sd-set-location esd cell)
                  (setf (gethash sname class-slots-ht) cell))
                (progn
                  (%sd-set-location esd inst-idx)
                  (setf (gethash sname smap) inst-idx)
                  (setq inst-idx (+ inst-idx 1))))
            (%svset evec ei esd)
            (dolist (ia (col-mop::slot-definition-initargs esd))
              (push (cons ia sname) imap))
            (setq ei (+ ei 1))))
        (%svset cls 5 evec)
        (%svset cls 6 smap)
        (%svset cls 7 (nreverse imap))
        (%svset cls 8 merged-def-inits)
        (%svset cls 13 t)
        (%svset cls 14 nil))))
  ;; Re-finalize any already-finalized subclasses
  (dolist (sub (%cls-subclasses cls))
    (when (%cls-finalized-p sub)
      (%finalize-class-internal sub)))
  cls)

(defun %clos-class-slot-names (cls)
  (%ensure-finalized cls)
  (let* ((ev (%cls-eslots cls))
         (res nil))
    (dotimes (i (length ev) (nreverse res))
      (push (col-mop::slot-definition-name (svref ev i)) res))))

(defun %register-struct-clos-class (name ancestors slot-names &optional lay)
  (declare (ignore lay))
  (let* ((parent-name (first ancestors))
         (super (if parent-name
                    (or (gethash parent-name *clos-classes*)
                        (let ((play (%get-struct-layout parent-name)))
                          (when play
                            (%register-struct-clos-class (svref play 0) (svref play 1) (svref play 2) play)))
                        *class-structure-object*)
                    *class-structure-object*))
         (existing (gethash name *clos-classes*))
         (c (or existing (%alloc-class-vec name :structure-class *class-structure-class*))))
    (%svset c 1 name)
    (%svset c 2 (list super))
    (%svset c 10 :structure-class)
    (%svset c 11 *class-structure-class*)
    (%register-direct-subclass super c)
    (let ((dslots nil)
          (eslots (%alloc-vec 8 (length slot-names) 8))
          (smap (make-hash-table :test 'eq))
          (i 0))
      (dolist (sn slot-names)
        (let ((dsd (%make-slot-def :direct sn nil nil nil :instance t nil nil nil nil))
              (esd (%make-slot-def :effective sn nil nil nil :instance t nil nil i nil)))
          (push dsd dslots)
          (%svset eslots i esd)
          (setf (gethash sn smap) i)
          (setq i (+ i 1))))
      (%svset c 4 (nreverse dslots))
      (%svset c 5 eslots)
      (%svset c 6 smap)
      (%svset c 3 (%compute-cpl c (list super)))
      (%svset c 13 t))
    (setf (gethash name *clos-classes*) c)
    c))

;; Hook into structs.lisp and retroactively register all core structs!
(setq *register-struct-class-hook* #'%register-struct-clos-class)
(maphash (lambda (k lay)
           (declare (ignore k))
           (%register-struct-clos-class (svref lay 0) (svref lay 1) (svref lay 2) lay))
         *struct-layouts*)

;;; ============================================================================
;;; DEFCLASS & Class Creation
;;; ============================================================================

(defun %ensure-class-ct (name super-names metaclass-name)
  "Compile-time class registration so FIND-CLASS works during COMPILE-FILE."
  (unless (gethash name *clos-classes*)
    (let* ((mc (if metaclass-name
                   (or (gethash metaclass-name *clos-classes*) *class-standard-class*)
                   *class-standard-class*))
           (kind (if (eq mc *class-funcallable-standard-class*)
                     :funcallable-standard-class
                     :standard-class))
           (c (%alloc-class-vec name kind mc)))
      (when super-names
        (%svset c 2 (mapcar (lambda (sn)
                              (or (gethash sn *clos-classes*)
                                  (%ensure-forward-referenced-class sn)))
                            super-names)))
      (setf (gethash name *clos-classes*) c)))
  name)

(defun %parse-slot-plist-to-dsd (plist)
  (%make-slot-def :direct
                  (getf plist :name)
                  (getf plist :initargs)
                  (getf plist :initform)
                  (or (getf plist :initfunction) (getf plist :initfn))
                  (or (getf plist :allocation) :instance)
                  (or (getf plist :type) t)
                  (getf plist :readers)
                  (getf plist :writers)
                  nil
                  (getf plist :documentation)))

(defun %ensure-class (name super-names direct-slot-plists default-initargs
                           &key metaclass extra-options initargs)
  (let* ((mc (cond
               ((null metaclass) *class-standard-class*)
               ((%clos-class-p metaclass) metaclass)
               (t (or (gethash metaclass *clos-classes*)
                      (error "DEFCLASS ~S: unknown metaclass ~S" name metaclass)))))
         (is-funcallable (%clos-subclassp mc *class-funcallable-standard-class*))
         (is-forward (%clos-subclassp mc *class-forward-referenced-class*))
         (kind (cond
                 (is-forward :forward-referenced-class)
                 (is-funcallable :funcallable-standard-class)
                 (t :standard-class)))
         (supers (cond
                   (super-names
                    (mapcar (lambda (sn)
                              (cond
                                ((%clos-class-p sn) sn)
                                ((gethash sn *clos-classes*))
                                (t (%ensure-forward-referenced-class sn))))
                            super-names))
                   (is-forward nil)
                   (t (list (if is-funcallable
                                *class-funcallable-standard-object*
                                *class-standard-object*)))))
         (existing (gethash name *clos-classes*))
         (old-mc (when existing (%cls-metaclass existing)))
         (old-kind (when existing (%cls-kind existing))))
    (when (and existing (or (eq old-kind :built-in-class) (eq old-kind :structure-class)))
      (error 'simple-error
             :format-control "Cannot redefine ~A class ~S with DEFCLASS"
             :format-arguments (list old-kind name)))
    (when *%clos-strict-gf*
      (dolist (sc supers)
        (when (and (%clos-class-p sc) (eq (%cls-kind sc) :built-in-class))
          (error 'simple-error
                 :format-control "Cannot subclass built-in class ~S"
                 :format-arguments (list (%cls-name sc))))))
    (let* ((c (or existing (%alloc-class-vec name kind mc)))
           (old-supers (when existing (%cls-supers existing))))
      ;; Unlink old direct-subclass edges if redefining
      (dolist (os old-supers)
        (%unregister-direct-subclass os c))
      (%svset c 1 name)
      (%svset c 2 supers)
      (%svset c 10 kind)
      (%svset c 11 mc)
      (%svset c 4
        (if (and (fboundp 'col-mop::direct-slot-definition-class)
                 (not (eq mc *class-standard-class*))
                 (not (eq mc *class-funcallable-standard-class*))
                 (not (eq mc *class-forward-referenced-class*))
                 (not (eq mc *class-structure-class*))
                 (not (eq mc *class-built-in-class*)))
            (mapcar (lambda (plist)
                      (let ((dsd-cls (apply #'col-mop::direct-slot-definition-class c plist)))
                        (if (eq dsd-cls *class-standard-direct-slot-definition*)
                            (%parse-slot-plist-to-dsd plist)
                            (apply #'make-instance dsd-cls plist))))
                    direct-slot-plists)
            (mapcar #'%parse-slot-plist-to-dsd direct-slot-plists)))
      (%svset c 13 nil)
      (%svset c 14 nil)
      (%svset c 16 default-initargs)
      (dolist (s supers)
        (%register-direct-subclass s c))
      (setf (gethash name *clos-classes*) c)
      ;; Initialize any custom metaclass slots from initargs and extra-options
      (when (and (not (eq mc *class-standard-class*))
                 (not (eq mc *class-funcallable-standard-class*))
                 (not (eq mc *class-forward-referenced-class*)))
        (%ensure-finalized mc)
        (unless (%cls-meta-slots c)
          (%svset c 17 (make-hash-table :test 'eq)))
        (let ((all-initargs initargs))
          (when extra-options
            (let ((extra-plist nil))
              (dolist (opt extra-options)
                (let ((k (car opt))
                      (v (if (and (consp (cdr opt)) (null (cddr opt))) (cadr opt) (cdr opt))))
                  (push k extra-plist)
                  (push v extra-plist)))
              (setq all-initargs (append all-initargs (nreverse extra-plist)))))
          (if (fboundp 'initialize-instance)
              (let ((full-initargs (%merge-default-initargs mc all-initargs)))
                (if (and existing (eq old-mc mc) (not (eq old-kind :forward-referenced-class)))
                    (apply #'reinitialize-instance c full-initargs)
                    (apply #'initialize-instance c full-initargs)))
              (let ((ms (%cls-meta-slots c))
                    (eslots (%cls-eslots mc))
                    (imap (%cls-initargs mc)))
                (let ((p all-initargs))
                  (tagbody
                   ilp (when (null p) (go idn))
                       (let ((k (car p)) (v (cadr p)))
                         (dolist (pair imap)
                           (when (eq (car pair) k)
                             (setf (gethash (cdr pair) ms) v))))
                       (setq p (cddr p))
                       (go ilp)
                   idn))
                (dotimes (i (length eslots))
                  (let* ((esd (svref eslots i))
                         (sname (col-mop::slot-definition-name esd)))
                    (multiple-value-bind (val found) (gethash sname ms)
                      (declare (ignore val))
                      (unless found
                        (let ((fn (col-mop::slot-definition-initfunction esd)))
                          (when fn (setf (gethash sname ms) (funcall fn))))))))))))
      ;; Finalize immediately if all superclasses are already defined!
      (when (%can-finalize-p c)
        (%finalize-class-internal c)
        (when existing (%invalidate-all-gf-caches)))
      c)))

(defmacro defclass (name superclasses slot-specs &rest options)
  (unless (and (symbolp name) (not (null name)))
    (error 'simple-program-error
           :format-control "DEFCLASS: invalid class name ~S"
           :format-arguments (list name)))
  (unless (listp superclasses)
    (error 'simple-program-error
           :format-control "DEFCLASS ~S: superclasses must be a list, got ~S"
           :format-arguments (list name superclasses)))
  (let ((parsed-slots nil)
        (seen-slots nil)
        (accessor-forms nil)
        (default-initargs nil)
        (seen-def-inits nil)
        (seen-class-opts nil)
        (metaclass-opt nil)
        (extra-opts nil))
    (dolist (opt options)
      (unless (consp opt)
        (error 'simple-program-error
               :format-control "DEFCLASS ~S: invalid class option ~S"
               :format-arguments (list name opt)))
      (let ((ok (car opt)))
        (when (member ok seen-class-opts :test #'eq)
          (error 'simple-program-error
                 :format-control "DEFCLASS ~S: duplicate class option ~S"
                 :format-arguments (list name ok)))
        (push ok seen-class-opts)
        (cond
          ((eq ok :default-initargs)
           (let ((p (cdr opt)))
             (tagbody
              dlp
                (when (null p) (go ddn))
                (when (null (cdr p))
                  (error 'simple-program-error
                         :format-control "DEFCLASS ~S: odd number of :DEFAULT-INITARGS"
                         :format-arguments (list name)))
                (let ((ik (car p)))
                  (when (member ik seen-def-inits :test #'eq)
                    (error 'simple-program-error
                           :format-control "DEFCLASS ~S: duplicate :DEFAULT-INITARG ~S"
                           :format-arguments (list name ik)))
                  (push ik seen-def-inits)
                  (push `(list ',ik ',(cadr p) (lambda () ,(cadr p))) default-initargs))
                (setq p (cddr p))
                (go dlp)
              ddn)))
          ((eq ok :metaclass)
           (unless (and (consp (cdr opt)) (null (cddr opt)))
             (error 'simple-program-error
                    :format-control "DEFCLASS ~S: malformed :METACLASS option ~S"
                    :format-arguments (list name opt)))
           (setq metaclass-opt (second opt)))
          ((eq ok :documentation)
           (unless (and (consp (cdr opt)) (null (cddr opt)) (stringp (cadr opt)))
             (error 'simple-program-error
                    :format-control "DEFCLASS ~S: malformed :DOCUMENTATION option ~S"
                    :format-arguments (list name opt))))
          (t
           (push `',opt extra-opts)))))
    (dolist (spec slot-specs)
      (let* ((sname (if (consp spec) (car spec) spec))
             (opts (if (consp spec) (cdr spec) nil))
             (initargs nil)
             (has-initform nil)
             (has-alloc nil)
             (has-type nil)
             (has-doc nil)
             (initform nil)
             (allocation :instance)
             (stype t)
             (doc nil)
             (readers nil)
             (writers nil)
             (extra-slot-opts nil))
        (unless (and (symbolp sname) (not (null sname)) (not (keywordp sname)) (not (eq sname t)))
          (error 'simple-program-error
                 :format-control "DEFCLASS ~S: invalid slot name ~S"
                 :format-arguments (list name sname)))
        (when (member sname seen-slots :test #'eq)
          (error 'simple-program-error
                 :format-control "DEFCLASS ~S: duplicate slot name ~S"
                 :format-arguments (list name sname)))
        (push sname seen-slots)
        (let ((p opts))
          (tagbody
           olp
             (when (null p) (go odn))
             (when (null (cdr p))
               (error 'simple-program-error
                      :format-control "DEFCLASS ~S: odd number of slot options for ~S"
                      :format-arguments (list name sname)))
             (let ((k (car p)) (v (cadr p)))
               (case k
                 (:initarg (push v initargs))
                 (:initform
                  (when has-initform
                    (error 'simple-program-error
                           :format-control "DEFCLASS ~S: duplicate :INITFORM for slot ~S"
                           :format-arguments (list name sname)))
                  (setq has-initform t initform v))
                 (:allocation
                  (when has-alloc
                    (error 'simple-program-error
                           :format-control "DEFCLASS ~S: duplicate :ALLOCATION for slot ~S"
                           :format-arguments (list name sname)))
                  (setq has-alloc t allocation v))
                 (:type
                  (when has-type
                    (error 'simple-program-error
                           :format-control "DEFCLASS ~S: duplicate :TYPE for slot ~S"
                           :format-arguments (list name sname)))
                  (setq has-type t stype v))
                 (:documentation
                  (when has-doc
                    (error 'simple-program-error
                           :format-control "DEFCLASS ~S: duplicate :DOCUMENTATION for slot ~S"
                           :format-arguments (list name sname)))
                  (setq has-doc t doc v))
                 (:reader (push v readers))
                 (:writer (push v writers))
                 (:accessor (push v readers) (push (list 'setf v) writers))
                 (otherwise
                  (let ((cell (assoc k extra-slot-opts :test #'eq)))
                    (if cell
                        (rplacd cell (cons v (cdr cell)))
                        (push (list k v) extra-slot-opts))))))
             (setq p (cddr p))
             (go olp)
           odn))
        (setq readers (nreverse readers)
              writers (nreverse writers))
        (let ((extra-slot-forms nil))
          (dolist (entry (nreverse extra-slot-opts))
            (push (list 'quote (car entry)) extra-slot-forms)
            (push (list 'quote (if (null (cddr entry)) (cadr entry) (nreverse (cdr entry))))
                  extra-slot-forms))
          (push `(list :name ',sname
                       :initargs ',(nreverse initargs)
                       :initform ',initform
                       :initfunction ,(if has-initform `(lambda () ,initform) nil)
                       :allocation ',allocation
                       :type ',stype
                       :readers ',readers
                       :writers ',writers
                       :documentation ,doc
                       ,@(nreverse extra-slot-forms))
                parsed-slots))
        (dolist (r readers)
          (let ((rc (gensym "RC-")) (lay (gensym "LAY-")) (sv (gensym "SV-")) (v (gensym "V-")) (idx (gensym "IDX-")))
            (push `(let ((,rc (cons nil 0)))
                     (%add-method ',r nil (list ',name)
                                  (lambda (%obj)
                                    (declare (optimize (speed 3) (safety 0)))
                                    (if (and (null *%clos-custom-svuc-p*) (%instancep %obj))
                                        (let ((,lay (%inst-layout %obj))
                                              (,sv (%inst-ref %obj 0)))
                                          (if (and (eq (svref ,lay 6) (car ,rc)) (< (cdr ,rc) (%hdr-data ,sv)))
                                              (let ((,v (svref ,sv (cdr ,rc))))
                                                (if (eq ,v *%clos-unbound-slot*)
                                                    (slot-value %obj ',sname)
                                                    ,v))
                                              (let ((,idx (%find-slot-index %obj ',sname)))
                                                (if (and ,idx (< ,idx (%hdr-data ,sv)))
                                                    (let ((,v (svref ,sv ,idx)))
                                                      (rplaca ,rc (svref ,lay 6))
                                                      (rplacd ,rc ,idx)
                                                      (if (eq ,v *%clos-unbound-slot*)
                                                          (slot-value %obj ',sname)
                                                          ,v))
                                                    (slot-value %obj ',sname)))))
                                        (slot-value %obj ',sname)))
                                  t '((%obj ,name))))
                  accessor-forms)))
        (dolist (w writers)
          (let ((wc (gensym "WC-")) (lay (gensym "LAY-")) (sv (gensym "SV-")) (idx (gensym "IDX-")))
            (push `(let ((,wc (cons nil 0)))
                     (%add-method ',w nil (list 't ',name)
                                  (lambda (%val %obj)
                                    (declare (optimize (speed 3) (safety 0)))
                                    (if (and (null *%clos-custom-svuc-p*) (%instancep %obj))
                                        (let ((,lay (%inst-layout %obj))
                                              (,sv (%inst-ref %obj 0)))
                                          (if (and (eq (svref ,lay 6) (car ,wc)) (< (cdr ,wc) (%hdr-data ,sv)))
                                              (progn (%svset ,sv (cdr ,wc) %val) %val)
                                              (let ((,idx (%find-slot-index %obj ',sname)))
                                                (if (and ,idx (< ,idx (%hdr-data ,sv)))
                                                    (progn
                                                      (rplaca ,wc (svref ,lay 6))
                                                      (rplacd ,wc ,idx)
                                                      (%svset ,sv ,idx %val)
                                                      %val)
                                                    (setf (slot-value %obj ',sname) %val)))))
                                        (setf (slot-value %obj ',sname) %val)))
                                  t '(%val (%obj ,name))))
                  accessor-forms)))))
    `(progn
       (eval-when (:compile-toplevel)
         (when (fboundp '%ensure-class-ct)
           (%ensure-class-ct ',name ',superclasses ',metaclass-opt)))
       (%ensure-class ',name ',superclasses
                      (list ,@(nreverse parsed-slots))
                      (list ,@(nreverse default-initargs))
                      ,@(when metaclass-opt `(:metaclass ',metaclass-opt))
                      ,@(when extra-opts `(:extra-options (list ,@(nreverse extra-opts)))))
       ,@(nreverse accessor-forms)
       (find-class ',name))))

;;; ============================================================================
;;; Slot Access, Funcallable Instances & Instance Creation
;;; Standard CLOS instance layout: WT_INSTANCE with layout = cls, slot 0 = simple-vector of slot values!
;;; This enables 100% true IN-PLACE CHANGE-CLASS & class redefinition!
;;; ============================================================================

(defun %unwrap-clos-instance (obj)
  (cond
    ((%instancep obj) obj)
    ((functionp obj)
     (let ((fi (gethash obj *clos-funcallable-instances*)))
       (if fi (car fi) nil)))
    (t nil)))

(defun %find-slot-index (inst slot-name)
  (when (%instancep inst)
    (let ((cls (%inst-layout inst)))
      (when (%clos-class-p cls)
        (gethash slot-name (%cls-slot-map cls))))))

(defun %find-effective-slotd (cls slot-name)
  (%ensure-finalized cls)
  (let* ((eslots (%cls-eslots cls))
         (n (length eslots)))
    (dotimes (i n nil)
      (let ((esd (svref eslots i)))
        (when (eq (col-mop::slot-definition-name esd) slot-name)
          (return esd))))))

(defun %ensure-instance-up-to-date (inst)
  "If inst's class was redefined with more slots, grow slots-vec lazily."
  (let* ((cls (%inst-layout inst))
         (svec (%inst-ref inst 0))
         (need (hash-table-count (%cls-slot-map cls))))
    (when (and (simple-vector-p svec) (< (length svec) need))
      (let ((ns (%alloc-vec 8 need 8)))
        (dotimes (i (length svec)) (%svset ns i (svref svec i)))
        (do ((i (length svec) (+ i 1))) ((>= i need))
          (%svset ns i *%clos-unbound-slot*))
        (%inst-set inst 0 ns)
        (setq svec ns)))
    svec))

(defun col-mop::standard-instance-access (inst location)
  (let* ((real (or (%unwrap-clos-instance inst) inst))
         (svec (%inst-ref real 0)))
    (if (consp location)
        (car location)
        (svref svec location))))

(defun (setf col-mop::standard-instance-access) (new-val inst location)
  (let* ((real (or (%unwrap-clos-instance inst) inst))
         (svec (%inst-ref real 0)))
    (if (consp location)
        (rplaca location new-val)
        (%svset svec location new-val))
    new-val))

(defun col-mop::funcallable-standard-instance-access (inst location)
  (col-mop::standard-instance-access inst location))

(defun (setf col-mop::funcallable-standard-instance-access) (new-val inst location)
  (setf (col-mop::standard-instance-access inst location) new-val))

(defun %raw-slot-value (inst slot-name)
  (cond
    ;; Class object with custom metaclass slots
    ((%clos-class-p inst)
     (let ((ms (%cls-meta-slots inst))
           (mc (%cls-metaclass inst)))
       (when ms
         (multiple-value-bind (v found) (gethash slot-name ms)
           (when found
             (if (eq v *%clos-unbound-slot*)
                 (return-from %raw-slot-value (slot-unbound mc inst slot-name))
                 (return-from %raw-slot-value v)))))
       (%ensure-finalized mc)
       (if (gethash slot-name (%cls-slot-map mc))
           (slot-unbound mc inst slot-name)
           (slot-missing mc inst slot-name 'slot-value))))
    ;; Standard/funcallable instance or struct instance
    (t
     (let ((real (%unwrap-clos-instance inst)))
       (unless real
         (error "SLOT-VALUE: ~S is not a CLOS or structure instance" inst))
       (let ((lay (%inst-layout real)))
         (cond
           ((%clos-class-p lay)
            (let ((idx (gethash slot-name (%cls-slot-map lay))))
              (cond
                (idx
                 (let* ((svec (%ensure-instance-up-to-date real))
                        (val (svref svec idx)))
                   (if (eq val *%clos-unbound-slot*)
                       (slot-unbound lay inst slot-name)
                       val)))
                (t
                 (let ((cell (gethash slot-name (%cls-class-slots lay))))
                   (if cell
                       (let ((val (car cell)))
                         (if (eq val *%clos-unbound-slot*)
                             (slot-unbound lay inst slot-name)
                             val))
                       (slot-missing lay inst slot-name 'slot-value)))))))
           ((simple-vector-p lay)
            ;; Struct instance
            (let ((pos (position slot-name (svref lay 2) :test #'eq)))
              (if pos
                  (%inst-ref real pos)
                  (error "SLOT-VALUE: slot ~S missing from struct ~S" slot-name inst))))
           (t (error "SLOT-VALUE: invalid instance ~S" inst))))))))

(defun %raw-set-slot-value (new-val inst slot-name)
  (cond
    ((%clos-class-p inst)
     (let ((ms (%cls-meta-slots inst)))
       (unless ms
         (setq ms (make-hash-table :test 'eq))
         (%svset inst 17 ms))
       (setf (gethash slot-name ms) new-val)
       new-val))
    (t
     (let ((real (%unwrap-clos-instance inst)))
       (unless real
         (error "(SETF SLOT-VALUE): ~S is not a CLOS or structure instance" inst))
       (let ((lay (%inst-layout real)))
         (cond
           ((%clos-class-p lay)
            (let ((idx (gethash slot-name (%cls-slot-map lay))))
              (cond
                (idx
                 (let ((svec (%ensure-instance-up-to-date real)))
                   (%svset svec idx new-val)
                   new-val))
                (t
                 (let ((cell (gethash slot-name (%cls-class-slots lay))))
                   (if cell
                       (progn (rplaca cell new-val) new-val)
                       (progn (slot-missing lay inst slot-name 'setf new-val) new-val)))))))
           ((simple-vector-p lay)
            (let ((pos (position slot-name (svref lay 2) :test #'eq)))
              (if pos
                  (progn (%inst-set real pos new-val) new-val)
                  (error "(SETF SLOT-VALUE): slot ~S missing from struct ~S" slot-name inst))))
           (t (error "(SETF SLOT-VALUE): invalid instance ~S" inst))))))))

(defun %raw-slot-boundp (inst slot-name)
  (cond
    ((%clos-class-p inst)
     (let ((ms (%cls-meta-slots inst)))
       (if ms
           (multiple-value-bind (v found) (gethash slot-name ms)
             (and found (not (eq v *%clos-unbound-slot*))))
           nil)))
    (t
     (let ((real (%unwrap-clos-instance inst)))
       (unless real
         (error "SLOT-BOUNDP: ~S is not a CLOS instance" inst))
       (let ((lay (%inst-layout real)))
         (cond
           ((%clos-class-p lay)
            (let ((idx (gethash slot-name (%cls-slot-map lay))))
              (cond
                (idx (not (eq (svref (%ensure-instance-up-to-date real) idx) *%clos-unbound-slot*)))
                (t
                 (let ((cell (gethash slot-name (%cls-class-slots lay))))
                   (if cell
                       (not (eq (car cell) *%clos-unbound-slot*))
                       (slot-missing lay inst slot-name 'slot-boundp)))))))
           ((simple-vector-p lay)
            (not (null (position slot-name (svref lay 2) :test #'eq))))
           (t nil)))))))

(defun %raw-slot-makunbound (inst slot-name)
  (cond
    ((%clos-class-p inst)
     (let ((ms (%cls-meta-slots inst)))
       (when ms (setf (gethash slot-name ms) *%clos-unbound-slot*)))
     inst)
    (t
     (let ((real (%unwrap-clos-instance inst)))
       (unless real
         (error "SLOT-MAKUNBOUND: ~S is not a CLOS instance" inst))
       (let ((lay (%inst-layout real)))
         (if (%clos-class-p lay)
             (let ((idx (gethash slot-name (%cls-slot-map lay))))
               (cond
                 (idx
                  (%svset (%ensure-instance-up-to-date real) idx *%clos-unbound-slot*)
                  inst)
                 (t
                  (let ((cell (gethash slot-name (%cls-class-slots lay))))
                    (if cell
                        (progn (rplaca cell *%clos-unbound-slot*) inst)
                        (progn (slot-missing lay inst slot-name 'slot-makunbound) inst))))))
             (error "SLOT-MAKUNBOUND: ~S is not a CLOS instance" inst)))))))

(defun slot-value (inst slot-name)
  (if *%clos-custom-svuc-p*
      (let* ((cls (class-of inst))
             (slotd (%find-effective-slotd cls slot-name)))
        (if slotd
            (col-mop::slot-value-using-class cls inst slotd)
            (slot-missing cls inst slot-name 'slot-value)))
      (%raw-slot-value inst slot-name)))

(defun (setf slot-value) (new-val inst slot-name)
  (if *%clos-custom-svuc-p*
      (let* ((cls (class-of inst))
             (slotd (%find-effective-slotd cls slot-name)))
        (if slotd
            (funcall #'(setf col-mop::slot-value-using-class) new-val cls inst slotd)
            (progn (slot-missing cls inst slot-name 'setf new-val) new-val)))
      (%raw-set-slot-value new-val inst slot-name)))

(defun slot-boundp (inst slot-name)
  (if *%clos-custom-svuc-p*
      (let* ((cls (class-of inst))
             (slotd (%find-effective-slotd cls slot-name)))
        (if slotd
            (col-mop::slot-boundp-using-class cls inst slotd)
            (slot-missing cls inst slot-name 'slot-boundp)))
      (%raw-slot-boundp inst slot-name)))

(defun slot-makunbound (inst slot-name)
  (if *%clos-custom-svuc-p*
      (let* ((cls (class-of inst))
             (slotd (%find-effective-slotd cls slot-name)))
        (if slotd
            (col-mop::slot-makunbound-using-class cls inst slotd)
            (progn (slot-missing cls inst slot-name 'slot-makunbound) inst)))
      (%raw-slot-makunbound inst slot-name)))

(defun slot-exists-p (inst slot-name)
  (cond
    ((%clos-class-p inst)
     (not (null (%find-effective-slotd (%cls-metaclass inst) slot-name))))
    (t
     (let ((real (%unwrap-clos-instance inst)))
       (when real
         (let ((lay (%inst-layout real)))
           (cond
             ((%clos-class-p lay)
              (or (not (null (gethash slot-name (%cls-slot-map lay))))
                  (not (null (gethash slot-name (%cls-class-slots lay))))))
             ((simple-vector-p lay)
              (not (null (position slot-name (svref lay 2) :test #'eq))))
             (t nil))))))))

(defun %default-allocate-instance (class)
  (let ((cls (if (symbolp class) (find-class class) class)))
    (%ensure-finalized cls)
    (let* ((nslots (hash-table-count (%cls-slot-map cls)))
           (svec (%alloc-vec 8 nslots 8))
           (inst (%alloc-instance cls 1)))
      (dotimes (i nslots)
        (%svset svec i *%clos-unbound-slot*))
      (%inst-set inst 0 svec)
      (if (eq (%cls-kind cls) :funcallable-standard-class)
          (let* ((fn-cell (cons (lambda (&rest args)
                                  (declare (ignore args))
                                  (error "Funcallable instance ~S has no function set" cls))
                                nil))
                 (closure (lambda (&rest args)
                            (apply (car fn-cell) args))))
            (setf (gethash closure *clos-funcallable-instances*) (list inst fn-cell))
            closure)
          inst))))

(defun col-mop::set-funcallable-instance-function (fso fn)
  (let ((entry (gethash fso *clos-funcallable-instances*)))
    (unless entry
      (error "SET-FUNCALLABLE-INSTANCE-FUNCTION: ~S is not a funcallable-standard-object" fso))
    (rplaca (second entry) fn)
    fso))

(defun %default-shared-initialize (inst slot-names initargs)
  (let* ((real (or (%unwrap-clos-instance inst) inst))
         (cls (if (%clos-class-p inst) (%cls-metaclass inst) (%inst-layout real))))
    (%ensure-finalized cls)
    (let* ((eslots (%cls-eslots cls))
           (imap (%cls-initargs cls))
           (nslots (length eslots))
           (filled (make-hash-table :test 'eq)))
      ;; 1. Apply explicit initargs (first occurrence wins per ANSI CL)
      (let ((p initargs))
        (tagbody
         ilp
           (when (null p) (go idn))
           (let ((k (car p))
                 (v (cadr p)))
             (dolist (pair imap)
               (when (eq (car pair) k)
                 (let ((sname (cdr pair)))
                   (unless (gethash sname filled)
                     (setf (slot-value inst sname) v)
                     (setf (gethash sname filled) t))))))
           (setq p (cddr p))
           (go ilp)
         idn))
      ;; 2. Apply initforms for requested still-unbound slots
      (dotimes (i nslots)
        (let* ((esd (svref eslots i))
               (sname (col-mop::slot-definition-name esd)))
          (when (and (or (eq slot-names t) (member sname slot-names :test #'eq))
                     (not (slot-boundp inst sname)))
            (let ((fn (col-mop::slot-definition-initfunction esd)))
              (when fn (setf (slot-value inst sname) (funcall fn))))))))
    inst))

(defun %merge-default-initargs (cls initargs)
  (%ensure-finalized cls)
  (let ((def-inits (%cls-def-inits cls)))
    (if (null def-inits)
        initargs
        (let ((extra nil))
          (dolist (di def-inits)
            (let ((k (first di)) (found nil) (p initargs))
              (tagbody
               klp (when (null p) (go kdn))
                   (when (eq (car p) k) (setq found t) (go kdn))
                   (setq p (cddr p))
                   (go klp)
               kdn)
              (unless found
                (push k extra)
                (push (funcall (third di)) extra))))
          (if extra
              (append initargs (nreverse extra))
              initargs)))))

(defun %default-make-instance (class &rest initargs)
  (let* ((cls (if (symbolp class) (find-class class) class))
         (full-initargs (%merge-default-initargs cls initargs))
         (inst (apply #'allocate-instance cls full-initargs)))
    (apply #'initialize-instance inst full-initargs)
    inst))

(defun %default-change-class (inst new-class &rest initargs)
  "Mutate INST's class IN PLACE and copy matching slots!"
  (let* ((real (or (%unwrap-clos-instance inst) inst))
         (old-cls (%inst-layout real))
         (new-cls (if (symbolp new-class) (find-class new-class) new-class)))
    (%ensure-finalized new-cls)
    ;; Make a shallow snapshot of old instance for update-instance-for-different-class
    (let* ((old-svec (%inst-ref real 0))
           (old-copy-svec (%alloc-vec 8 (length old-svec) 8))
           (old-copy (%alloc-instance old-cls 1)))
      (dotimes (i (length old-svec))
        (%svset old-copy-svec i (svref old-svec i)))
      (%inst-set old-copy 0 old-copy-svec)
      ;; Build new slots vector with matching bound slots preserved
      (let* ((old-smap (%cls-slot-map old-cls))
             (new-eslots (%cls-eslots new-cls))
             (new-inst-nslots (hash-table-count (%cls-slot-map new-cls)))
             (new-svec (%alloc-vec 8 new-inst-nslots 8)))
        (dotimes (i new-inst-nslots)
          (%svset new-svec i *%clos-unbound-slot*))
        (dotimes (i (length new-eslots))
          (let* ((esd (svref new-eslots i))
                 (sname (col-mop::slot-definition-name esd)))
            (when (eq (col-mop::slot-definition-allocation esd) :instance)
              (let ((old-idx (gethash sname old-smap)))
                (when old-idx
                  (%svset new-svec (col-mop::slot-definition-location esd)
                          (svref old-svec old-idx)))))))
        ;; Mutate layout (slot -1!) and slots-vector (slot 0) IN PLACE!
        (%inst-set real -1 new-cls)
        (%inst-set real 0 new-svec)
        (apply #'update-instance-for-different-class old-copy inst initargs)
        inst))))

(defmacro with-slots (slot-entries instance-form &body body)
  (let ((inst-var (gensym "INST-"))
        (bindings nil))
    (dolist (entry slot-entries)
      (let ((var (if (consp entry) (first entry) entry))
            (sname (if (consp entry) (second entry) entry)))
        (push `(,var (slot-value ,inst-var ',sname)) bindings)))
    `(let ((,inst-var ,instance-form))
       (symbol-macrolet ,(nreverse bindings)
         ,@body))))

(defmacro with-accessors (slot-entries instance-form &body body)
  (let ((inst-var (gensym "INST-"))
        (bindings nil))
    (dolist (entry slot-entries)
      (let ((var (first entry))
            (acc (second entry)))
        (push `(,var (,acc ,inst-var)) bindings)))
    `(let ((,inst-var ,instance-form))
       (symbol-macrolet ,(nreverse bindings)
         ,@body))))

;;; ============================================================================
;;; Method Combinations (Standard + 9 Built-in Short Combinations + DEFINE-METHOD-COMBINATION)
;;; ============================================================================

(defun %register-short-method-combination (name operator identity-with-one-arg)
  (setf (gethash name *clos-method-combinations*)
        (list :short name operator identity-with-one-arg)))

(dolist (spec '((+ + t)
                (and and t)
                (append append t)
                (list list nil)
                (max max t)
                (min min t)
                (nconc nconc t)
                (or or t)
                (progn progn t)))
  (%register-short-method-combination (first spec) (second spec) (third spec)))

(setf (gethash 'standard *clos-method-combinations*) (list :standard))

(defmacro define-method-combination (name &rest args)
  (cond
    ;; Short form: (define-method-combination name &key documentation identity-with-one-argument operator)
    ((or (null args) (keywordp (car args)))
     (let ((op (or (getf args :operator) name))
           (id1 (getf args :identity-with-one-argument)))
       `(%register-short-method-combination ',name ',op ',id1)))
    ;; Long form: (define-method-combination name lambda-list (method-group-spec*) ...)
    (t
     (let* ((ll (first args))
            (group-specs (second args))
            (rest-body (cddr args))
            (gf-var nil)
            (body rest-body))
       (when (and body (consp (car body)) (eq (caar body) :arguments))
         (setq body (cdr body)))
       (when (and body (consp (car body)) (eq (caar body) :generic-function))
         (setq gf-var (second (car body))
               body (cdr body)))
       (let ((gf-arg (or gf-var (gensym "GF-")))
             (methods-arg (gensym "METHODS-"))
             (mc-args (gensym "MC-ARGS-")))
         `(setf (gethash ',name *clos-method-combinations*)
                (list :long ',name
                      (lambda (,gf-arg ,methods-arg ,mc-args)
                        (declare (ignorable ,gf-arg))
                        (destructuring-bind ,ll ,mc-args
                          (let (,@(mapcar (lambda (gs) `(,(car gs) nil)) group-specs))
                            (dolist (%m ,methods-arg)
                              (let ((%q (method-qualifiers %m)))
                                (cond
                                  ,@(mapcar
                                     (lambda (gs)
                                       (let* ((gvar (first gs))
                                              (patterns nil)
                                              (p (cdr gs)))
                                         (tagbody
                                          plp
                                            (when (or (null p) (keywordp (car p))) (go pdn))
                                            (push (car p) patterns)
                                            (setq p (cdr p))
                                            (go plp)
                                          pdn)
                                         (setq patterns (nreverse patterns))
                                         `((%mc-qualifiers-match-p %q ',patterns)
                                           (push %m ,gvar))))
                                     group-specs))))
                            ,@(mapcar
                               (lambda (gs)
                                 (let* ((gvar (first gs))
                                        (order (getf (member :order (cdr gs)) :order :most-specific-first)))
                                   (if (eq order :most-specific-last)
                                       `(setq ,gvar ,gvar)
                                       `(setq ,gvar (nreverse ,gvar)))))
                               group-specs)
                            ,@body))))))))))

(defun %mc-pattern-match-p (quals pat)
  (cond
    ((eq pat '*) t)
    ((symbolp pat) (and (fboundp pat) (funcall pat quals)))
    ((listp pat)
     (labels ((match (q p)
                (cond
                  ((and (null q) (null p)) t)
                  ((eq p '*) t)
                  ((null p) nil)
                  ((eq (car p) '*) (or (match q (cdr p)) (and q (match (cdr q) p))))
                  ((null q) nil)
                  ((equal (car q) (car p)) (match (cdr q) (cdr p)))
                  (t nil))))
       (match quals pat)))
    (t nil)))

(defun %mc-qualifiers-match-p (quals patterns)
  (some (lambda (pat) (%mc-pattern-match-p quals pat)) patterns))

(defun %expand-call-method-form (m next-ms)
  (let ((n-forms (mapcar (lambda (nm)
                           (if (and (consp nm) (eq (car nm) 'make-method))
                               `(lambda (&rest %em-ca)
                                  (let ((*%clos-current-args* %em-ca))
                                    ,(second nm)))
                               (list 'quote (svref nm 3))))
                         next-ms)))
    `(let ((*%clos-next-methods* (list ,@n-forms)))
       ,(if (and (consp m) (eq (car m) 'make-method))
            (second m)
            `(apply ',(svref m 3) *%clos-current-args*)))))

(defun %compile-effective-method-form (em-form gf-fn)
  "Compile a long-form method-combination effective method form into a native function."
  (eval `(lambda (&rest %em-args)
           (let ((*%clos-current-gf* ',gf-fn)
                 (*%clos-current-args* %em-args))
             (macrolet ((call-method (m &optional next-ms)
                          (%expand-call-method-form m next-ms))
                        (make-method (form)
                          form))
               ,em-form)))))

;;; ============================================================================
;;; Generic Functions, Method Dispatch, Fast Polymorphic Inline Cache
;;;   GF descriptor vector (15 slots):
;;;     0: name
;;;     1: nreq (number of required args)
;;;     2: methods (list of method vectors)
;;;     3: cache-cls0 (fast 1-entry cache: class of arg 0)
;;;     4: cache-emf0 (fast 1-entry cache: effective method fn)
;;;     5: cache-ht   (hash-table: class-key -> effective method fn)
;;;     6: has-eql-p  (t if any method uses an eql specializer)
;;;     7: has-multi-p (t if any method specializes arg index >= 1)
;;;     8: gf-closure (the callable function object)
;;;     9: class-id-cache-vec (simple-vector indexed by class-id)
;;;     10: fixed-arity-p
;;;     11: lambda-list
;;;     12: gf-class (standard-generic-function or custom subclass)
;;;     13: method-combination-spec (list like '(standard) or '(progn :most-specific-last))
;;;     14: argument-precedence-order (list of req arg indices, or nil = 0..nreq-1)
;;; ============================================================================

(defvar *%clos-next-methods* nil)
(defvar *%clos-current-args* nil)
(defvar *%clos-current-gf* nil)
(defvar *%clos-current-method* nil)

(defun next-method-p ()
  (not (null *%clos-next-methods*)))

(defun call-next-method (&rest new-args)
  (when (null *%clos-next-methods*)
    (return-from call-next-method
      (apply #'no-next-method
             *%clos-current-gf*
             *%clos-current-method*
             (if new-args new-args *%clos-current-args*))))
  (let ((next-fn (car *%clos-next-methods*))
        (*%clos-next-methods* (cdr *%clos-next-methods*))
        (args (if new-args new-args *%clos-current-args*)))
    (apply next-fn args)))

(defun %invoke-next-method (next-ms orig-args gf new-args)
  (let ((args (if new-args new-args orig-args)))
    (when (null next-ms)
      (return-from %invoke-next-method
        (apply #'no-next-method gf nil args)))
    (let ((next-fn (car next-ms))
          (*%clos-next-methods* (cdr next-ms))
          (*%clos-current-args* args)
          (*%clos-current-gf* gf))
      (apply next-fn args))))

(defun %spec-matches-p (spec arg arg-cls)
  (cond
    ((eq spec *class-t*) t)
    ((%eql-spec-p spec)
     (eql arg (svref spec 1)))
    ((%clos-class-p spec)
     (%clos-subclassp arg-cls spec))
    (t nil)))

(defun %spec-more-specific-p (s1 s2 arg-cls)
  "Return :less (<), :greater (>), or :equal comparing S1 vs S2 wrt ARG-CLS."
  (cond
    ((eq s1 s2) :equal)
    ((%eql-spec-p s1) (if (%eql-spec-p s2) :equal :less))
    ((%eql-spec-p s2) :greater)
    (t
     (let ((cpl (%cls-cpl arg-cls)))
       (let ((p1 (position s1 cpl :test #'eq))
             (p2 (position s2 cpl :test #'eq)))
         (cond
           ((and p1 p2 (< p1 p2)) :less)
           ((and p1 p2 (> p1 p2)) :greater)
           (t :equal)))))))

(defun %method-more-specific-p (m1 m2 arg-classes &optional apo)
  (let ((sp1 (svref m1 2))
        (sp2 (svref m2 2)))
    (if (null apo)
        (do ((a sp1 (cdr a))
             (b sp2 (cdr b))
             (c arg-classes (cdr c)))
            ((or (null a) (null b) (null c)) nil)
          (let ((cmp (%spec-more-specific-p (car a) (car b) (car c))))
            (when (eq cmp :less) (return t))
            (when (eq cmp :greater) (return nil))))
        (dolist (idx apo nil)
          (let ((cmp (%spec-more-specific-p (nth idx sp1) (nth idx sp2) (nth idx arg-classes))))
            (when (eq cmp :less) (return t))
            (when (eq cmp :greater) (return nil)))))))

(defun %compute-applicable-methods-internal (gf-desc args arg-classes)
  (let ((applicable nil))
    (dolist (m (svref gf-desc 2))
      (let ((specs (svref m 2))
            (ok t))
        (do ((s specs (cdr s))
             (a args (cdr a))
             (c arg-classes (cdr c)))
            ((or (null s) (null a)))
          (unless (%spec-matches-p (car s) (car a) (car c))
            (setq ok nil)
            (return)))
        (when ok (push m applicable))))
    (sort applicable (lambda (m1 m2) (%method-more-specific-p m1 m2 arg-classes (svref gf-desc 14))))))

(defun %compute-effective-method (gf-desc args arg-classes)
  (let ((applicable (%compute-applicable-methods-internal gf-desc args arg-classes))
        (gf-fn (svref gf-desc 8)))
    (when (null applicable)
      (return-from %compute-effective-method
        (lambda (&rest call-args)
          (apply #'no-applicable-method gf-fn call-args))))
    (let* ((mc-spec (or (svref gf-desc 13) '(standard)))
           (mc-name (car mc-spec))
           (mc-args (cdr mc-spec))
           (mc-def (gethash mc-name *clos-method-combinations*)))
      ;; Non-standard method combination?
      (when (and mc-def (not (eq (car mc-def) :standard)))
        (cond
          ((eq (car mc-def) :short)
           (let* ((op (third mc-def))
                  (id1 (fourth mc-def))
                  (order (or (car mc-args) :most-specific-first))
                  (arounds nil)
                  (primaries nil))
             (dolist (m applicable)
               (let ((q (svref m 1)))
                 (cond
                   ((equal q '(:around)) (push (svref m 3) arounds))
                   ((equal q (list mc-name)) (push (svref m 3) primaries)))))
             (setq arounds (nreverse arounds))
             (setq primaries (if (eq order :most-specific-last) primaries (nreverse primaries)))
             (when (null primaries)
               (error "No primary ~S method for generic function ~S" mc-name (svref gf-desc 0)))
             (let ((core-fn
                     (cond
                       ((and id1 (null (cdr primaries))) (car primaries))
                       ((eq op 'progn)
                        (lambda (&rest ca)
                          (let ((res nil))
                            (dolist (pf primaries res) (setq res (apply pf ca))))))
                       ((eq op 'and)
                        (lambda (&rest ca)
                          (let ((res t))
                            (dolist (pf primaries res)
                              (setq res (apply pf ca))
                              (unless res (return nil))))))
                       ((eq op 'or)
                        (lambda (&rest ca)
                          (dolist (pf primaries nil)
                            (let ((v (apply pf ca))) (when v (return v))))))
                       (t
                        (let ((op-fn (symbol-function op)))
                          (lambda (&rest ca)
                            (apply op-fn (mapcar (lambda (pf) (apply pf ca)) primaries))))))))
               (if (null arounds)
                   (return-from %compute-effective-method core-fn)
                   (let* ((chain (append arounds (list core-fn)))
                          (a0 (car chain)) (arest (cdr chain)))
                     (return-from %compute-effective-method
                       (lambda (&rest ca)
                         (let ((*%clos-next-methods* arest)
                               (*%clos-current-args* ca)
                               (*%clos-current-gf* gf-fn))
                           (apply a0 ca)))))))))
          ((eq (car mc-def) :long)
           (let ((em-form (funcall (third mc-def) gf-fn applicable mc-args)))
             (return-from %compute-effective-method
               (%compile-effective-method-form em-form gf-fn))))))
      ;; Standard method combination (:around, :before, primary, :after)
      (let ((arounds nil) (befores nil) (primaries nil) (afters nil))
        (dolist (m applicable)
          (let ((q (svref m 1))
                (fn (svref m 3)))
            (cond
              ((null q) (push fn primaries))
              ((member :around q) (push fn arounds))
              ((member :before q) (push fn befores))
              ((member :after q) (push fn afters)))))
        (setq arounds (nreverse arounds)
              befores (nreverse befores)
              primaries (nreverse primaries)
              afters (nreverse afters))
        (when (null primaries)
          (error "No primary method for generic function ~S" (svref gf-desc 0)))
        ;; Fast path: single primary method, no before/after/around!
        (when (and (null arounds) (null befores) (null afters) (null (cdr primaries)))
          (return-from %compute-effective-method (car primaries)))
        (let ((core-fn
                (if (and (null befores) (null afters))
                    (let ((p0 (car primaries))
                          (prest (cdr primaries)))
                      (lambda (&rest call-args)
                        (let ((*%clos-next-methods* prest)
                              (*%clos-current-args* call-args)
                              (*%clos-current-gf* gf-fn))
                          (apply p0 call-args))))
                    (let ((p0 (car primaries))
                          (prest (cdr primaries))
                          (rev-afters (reverse afters)))
                      (lambda (&rest call-args)
                        (dolist (bf befores) (apply bf call-args))
                        (multiple-value-prog1
                            (let ((*%clos-next-methods* prest)
                                  (*%clos-current-args* call-args)
                                  (*%clos-current-gf* gf-fn))
                              (apply p0 call-args))
                          (dolist (af rev-afters) (apply af call-args))))))))
          (if (null arounds)
              core-fn
              (let* ((chain (append arounds (list core-fn)))
                     (a0 (car chain))
                     (arest (cdr chain)))
                (lambda (&rest call-args)
                  (let ((*%clos-next-methods* arest)
                        (*%clos-current-args* call-args)
                        (*%clos-current-gf* gf-fn))
                    (apply a0 call-args))))))))))

(defun %gf-cache-set (gf-desc cid emf)
  (declare (type fixnum cid))
  (let* ((cvec (svref gf-desc 9))
         (len (%hdr-data cvec)))
    (declare (type fixnum len))
    (when (>= cid len)
      (let* ((new-len (max (+ cid 16) (* len 2)))
             (nv (%alloc-vec 8 new-len 8)))
        (dotimes (i len) (%svset nv i (svref cvec i)))
        (%svset gf-desc 9 nv)
        (setq cvec nv)))
    (%svset cvec cid emf)))

(defun %gf-dispatch-slow (gf-desc args)
  (let* ((nreq (svref gf-desc 1))
         (arg-classes nil))
    (let ((p args))
      (dotimes (i nreq)
        (push (class-of (car p)) arg-classes)
        (setq p (cdr p))))
    (setq arg-classes (nreverse arg-classes))
    (let ((emf (%compute-effective-method gf-desc args arg-classes)))
      (unless (svref gf-desc 6)
        (cond
          ((and (>= nreq 1) (not (svref gf-desc 7)))
           (let ((c0 (car arg-classes)))
             (%svset gf-desc 3 c0)
             (%svset gf-desc 4 emf)
             (%gf-cache-set gf-desc (%cls-id c0) emf)
             (setf (gethash c0 (svref gf-desc 5)) emf)))
          ((= nreq 2)
           (let ((key (+ (* (%cls-id (first arg-classes)) 65536)
                         (%cls-id (second arg-classes)))))
             (setf (gethash key (svref gf-desc 5)) emf)))))
      (apply emf args))))

(defun %install-gf-function (name fn)
  (when name
    (if (and (consp name) (eq (car name) 'setf))
        (%sym-set-setf-fn (second name) fn)
        (%sym-set-fn name fn)))
  fn)

(defun %make-gf-trampoline (gf nreq fixed-arity-p)
  (cond
    ((and (= nreq 1) fixed-arity-p)
     (lambda (a0)
       (locally
           (declare (optimize (speed 3) (safety 0)))
         (if (and (null (svref gf 6)) (null (svref gf 7)) (%instancep a0))
             (let ((lay (%inst-layout a0)))
               (if (and (simple-vector-p lay) (eq (svref lay 0) :%clos-class))
                   (let ((cid (svref lay 9))
                         (cvec (svref gf 9)))
                     (declare (type fixnum cid))
                     (if (< cid (%hdr-data cvec))
                         (let ((emf (svref cvec cid)))
                           (if emf
                               (funcall emf a0)
                               (%gf-dispatch-slow gf (list a0))))
                         (%gf-dispatch-slow gf (list a0))))
                   (%gf-dispatch-slow gf (list a0))))
             (if (and (null (svref gf 6)) (null (svref gf 7)))
                 (let* ((c0 (class-of a0))
                        (cid (svref c0 9))
                        (cvec (svref gf 9)))
                   (declare (type fixnum cid))
                   (if (< cid (%hdr-data cvec))
                       (let ((emf (svref cvec cid)))
                         (if emf
                             (funcall emf a0)
                             (%gf-dispatch-slow gf (list a0))))
                       (%gf-dispatch-slow gf (list a0))))
                 (%gf-dispatch-slow gf (list a0)))))))
    ((= nreq 1)
     (lambda (a0 &rest more)
       (locally
           (declare (optimize (speed 3) (safety 0)))
         (if (and (null (svref gf 6)) (null (svref gf 7)))
             (let* ((c0 (if (%instancep a0)
                            (let ((lay (%inst-layout a0)))
                              (if (and (simple-vector-p lay) (eq (svref lay 0) :%clos-class))
                                  lay
                                  (class-of a0)))
                            (class-of a0)))
                    (cid (svref c0 9))
                    (cvec (svref gf 9)))
               (declare (type fixnum cid))
               (let ((emf (if (< cid (%hdr-data cvec)) (svref cvec cid) nil)))
                 (if emf
                     (if more (apply emf a0 more) (funcall emf a0))
                     (%gf-dispatch-slow gf (cons a0 more)))))
             (%gf-dispatch-slow gf (cons a0 more))))))
    ((and (= nreq 2) fixed-arity-p)
     (lambda (a0 a1)
       (locally
           (declare (optimize (speed 3) (safety 0)))
         (if (null (svref gf 6))
             (if (null (svref gf 7))
                 (let* ((c0 (if (%instancep a0)
                                (let ((lay (%inst-layout a0)))
                                  (if (and (simple-vector-p lay) (eq (svref lay 0) :%clos-class))
                                      lay
                                      (class-of a0)))
                                (class-of a0)))
                        (cid (svref c0 9))
                        (cvec (svref gf 9)))
                   (declare (type fixnum cid))
                   (let ((emf (if (< cid (%hdr-data cvec)) (svref cvec cid) nil)))
                     (if emf
                         (funcall emf a0 a1)
                         (%gf-dispatch-slow gf (list a0 a1)))))
                 (let* ((key (+ (* (%cls-id (class-of a0)) 65536)
                                (%cls-id (class-of a1))))
                        (emf (gethash key (svref gf 5))))
                   (if emf
                       (funcall emf a0 a1)
                       (%gf-dispatch-slow gf (list a0 a1)))))
             (%gf-dispatch-slow gf (list a0 a1))))))
    ((= nreq 2)
     (lambda (a0 a1 &rest more)
       (locally
           (declare (optimize (speed 3) (safety 0)))
         (if (null (svref gf 6))
             (if (null (svref gf 7))
                 (let* ((c0 (class-of a0))
                        (cid (svref c0 9))
                        (cvec (svref gf 9)))
                   (declare (type fixnum cid))
                   (let ((emf (if (< cid (%hdr-data cvec)) (svref cvec cid) nil)))
                     (if emf
                         (if more (apply emf a0 a1 more) (funcall emf a0 a1))
                         (%gf-dispatch-slow gf (cons a0 (cons a1 more))))))
                 (let* ((key (+ (* (%cls-id (class-of a0)) 65536)
                                (%cls-id (class-of a1))))
                        (emf (gethash key (svref gf 5))))
                   (if emf
                       (if more (apply emf a0 a1 more) (funcall emf a0 a1))
                       (%gf-dispatch-slow gf (cons a0 (cons a1 more))))))
             (%gf-dispatch-slow gf (cons a0 (cons a1 more)))))))
    (t
     (lambda (&rest args)
       (when (< (length args) nreq)
         (error 'simple-program-error
                :format-control "Too few arguments to generic function ~S: expected at least ~D, got ~D"
                :format-arguments (list (svref gf 0) nreq (length args))))
       (when (and fixed-arity-p (> (length args) nreq))
         (error 'simple-program-error
                :format-control "Too many arguments to generic function ~S: expected ~D, got ~D"
                :format-arguments (list (svref gf 0) nreq (length args))))
       (%gf-dispatch-slow gf args)))))

(defvar *%clos-strict-gf* nil)

(defun %ensure-generic-function (name nreq &optional (fixed-arity-p t) lambda-list
                                      method-combination apo gf-class)
  (let ((existing (and name (gethash name *clos-generic-functions*))))
    (when existing
      (when lambda-list (%svset existing 11 lambda-list))
      (when method-combination (%svset existing 13 method-combination))
      (when apo (%svset existing 14 apo))
      (when (and (svref existing 10) (not fixed-arity-p))
        (%svset existing 10 nil)
        (let ((closure (%make-gf-trampoline existing (svref existing 1) nil)))
          (setf (gethash closure *clos-gf-by-fn*) existing)
          (%svset existing 8 closure)
          (%install-gf-function name closure)))
      (return-from %ensure-generic-function existing))
    (when (and *%clos-strict-gf* name)
      (unless (or (symbolp name)
                  (and (consp name) (eq (car name) 'setf)
                       (consp (cdr name)) (symbolp (cadr name)) (null (cddr name))))
        (%type-error name '(or symbol (cons (eql setf) (cons symbol null)))))
      (when (or (and (symbolp name) (or (special-operator-p name) (macro-function name)))
                (fboundp name))
        (error 'simple-program-error
               :format-control "~S already names an ordinary function, macro, or special operator"
               :format-arguments (list name))))
    (let* ((gfc (cond
                  ((null gf-class) *class-standard-generic-function*)
                  ((%clos-class-p gf-class) gf-class)
                  (t (or (gethash gf-class *clos-classes*) *class-standard-generic-function*))))
           (gf (%alloc-vec 8 15 8)))
      (%svset gf 0 name)
      (%svset gf 1 nreq)
      (%svset gf 2 nil)
      (%svset gf 3 nil)
      (%svset gf 4 nil)
      (%svset gf 5 (make-hash-table :test 'eql))
      (%svset gf 6 nil)
      (%svset gf 7 nil)
      (%svset gf 9 (%alloc-vec 8 64 8))
      (%svset gf 10 fixed-arity-p)
      (%svset gf 11 lambda-list)
      (%svset gf 12 gfc)
      (%svset gf 13 (or method-combination '(standard)))
      (%svset gf 14 apo)
      (let ((closure (if (eq gfc *class-standard-generic-function*)
                         (%make-gf-trampoline gf nreq fixed-arity-p)
                         ;; Custom generic-function-class: allocate as funcallable-standard-object!
                         (let ((fso (%default-allocate-instance gfc)))
                           (col-mop::set-funcallable-instance-function
                            fso (%make-gf-trampoline gf nreq fixed-arity-p))
                           fso))))
        (%svset gf 8 closure)
        (setf (gethash closure *clos-gf-by-fn*) gf)
        (when name
          (setf (gethash name *clos-generic-functions*) gf)
          (%install-gf-function name closure))
        gf))))

(defun %gf-desc-of (gf)
  (cond
    ((functionp gf) (gethash gf *clos-gf-by-fn*))
    ((and (simple-vector-p gf) (= (length gf) 15)) gf)
    ((or (symbolp gf) (and (consp gf) (eq (car gf) 'setf)))
     (gethash gf *clos-generic-functions*))
    (t nil)))

(defun %resolve-specializer (spec)
  (cond
    ((or (null spec) (eq spec t)) *class-t*)
    ((%eql-spec-p spec) spec)
    ((and (consp spec) (eq (car spec) 'eql))
     (col-mop::intern-eql-specializer (second spec)))
    ((symbolp spec)
     (or (gethash spec *clos-classes*)
         (%ensure-forward-referenced-class spec)))
    ((%clos-class-p spec) spec)
    (t (error "DEFMETHOD: invalid specializer ~S" spec))))

(defun %gf-recompute-flags (gf)
  (%svset gf 6 nil)
  (%svset gf 7 nil)
  (dolist (m (svref gf 2))
    (let ((idx 0))
      (dolist (sp (svref m 2))
        (when (%eql-spec-p sp) (%svset gf 6 t))
        (when (and (> idx 0) (not (eq sp *class-t*))) (%svset gf 7 t))
        (setq idx (+ idx 1)))))
  (%svset gf 3 nil)
  (%svset gf 4 nil)
  (%svset gf 9 (%alloc-vec 8 64 8))
  (clrhash (svref gf 5)))

(defun %parse-ll-shape (ll)
  "Return (values nreq nopt has-rest has-key key-names has-aok) for congruence checks."
  (let ((nreq 0) (nopt 0) (has-rest nil) (has-key nil) (key-names nil) (has-aok nil)
        (state :req))
    (dolist (x ll)
      (cond
        ((eq x '&optional) (setq state :opt))
        ((eq x '&rest) (setq state :rest has-rest t))
        ((eq x '&key) (setq state :key has-key t))
        ((eq x '&allow-other-keys) (setq has-aok t))
        ((eq x '&aux) (return))
        ((eq state :req) (setq nreq (+ nreq 1)))
        ((eq state :opt) (setq nopt (+ nopt 1)))
        ((eq state :rest) (setq state :after-rest))
        ((eq state :key)
         (let* ((spec (if (consp x) (car x) x))
                (kw (if (consp spec) (car spec) (intern (symbol-name spec) *keyword-package*))))
           (push kw key-names)))))
    (values nreq nopt has-rest has-key key-names has-aok)))

(defun %check-method-congruence (gf-ll meth-ll gf-name)
  (when (and *%clos-strict-gf* gf-ll meth-ll)
    (multiple-value-bind (gnreq gnopt grest gkey gkeys gaok) (%parse-ll-shape gf-ll)
      (declare (ignore gaok))
      (multiple-value-bind (mnreq mnopt mrest mkey mkeys maok) (%parse-ll-shape meth-ll)
        (unless (= gnreq mnreq)
          (error 'simple-error
                 :format-control "Method on ~S has ~D required params, generic function expects ~D"
                 :format-arguments (list gf-name mnreq gnreq)))
        (unless (= gnopt mnopt)
          (error 'simple-error
                 :format-control "Method on ~S has ~D optional params, generic function expects ~D"
                 :format-arguments (list gf-name mnopt gnopt)))
        (when (and (or grest gkey) (not (or mrest mkey)))
          (error 'simple-error
                 :format-control "Method on ~S must accept &REST or &KEY to match generic function"
                 :format-arguments (list gf-name)))
        (when (and (not (or grest gkey)) (or mrest mkey))
          (error 'simple-error
                 :format-control "Method on ~S has &REST/&KEY not present in generic function"
                 :format-arguments (list gf-name)))
        (when (and gkey mkey (not maok))
          (dolist (k gkeys)
            (unless (member k mkeys :test #'eq)
              (error 'simple-error
                     :format-control "Method on ~S missing required keyword ~S from generic function"
                     :format-arguments (list gf-name k)))))))))

(defun %add-method (name qualifiers raw-specs fn &optional (fixed-arity-p t) lambda-list)
  (let* ((nreq (length raw-specs))
         (existing-gf (gethash name *clos-generic-functions*))
         (gf (if existing-gf
                 (progn
                   (%check-method-congruence (svref existing-gf 11) lambda-list name)
                   (when (and *%clos-strict-gf* (/= nreq (svref existing-gf 1)))
                     (error 'simple-error
                            :format-control "Method on ~S has ~D required params, generic function expects ~D"
                            :format-arguments (list name nreq (svref existing-gf 1))))
                   existing-gf)
                 (%ensure-generic-function name nreq fixed-arity-p lambda-list)))
         (specs (mapcar #'%resolve-specializer raw-specs))
         (m (%alloc-vec 8 8 8)))
    (%svset m 0 :%clos-method)
    (%svset m 1 qualifiers)
    (%svset m 2 specs)
    (%svset m 3 fn)
    (%svset m 4 lambda-list)
    (%svset m 5 (svref gf 8))
    (%svset m 6 nil)
    (%svset m 7 *class-standard-method*)
    ;; Track custom slot-value-using-class methods!
    (when (member name '(col-mop::slot-value-using-class
                         (setf col-mop::slot-value-using-class)
                         col-mop::slot-boundp-using-class
                         col-mop::slot-makunbound-using-class)
                  :test #'equal)
      (setq *%clos-custom-svuc-p* t))
    (let ((old (remove-if (lambda (om)
                            (and (equal (svref om 1) qualifiers)
                                 (equal (svref om 2) specs)))
                          (svref gf 2))))
      (%svset gf 2 (cons m old)))
    (dolist (sp specs)
      (pushnew m (gethash sp *clos-direct-methods*) :test #'eq))
    (%gf-recompute-flags gf)
    m))

;;; ============================================================================
;;; DEFGENERIC & DEFMETHOD Macros
;;; ============================================================================

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %count-req-params (ll)
    (let ((n 0))
      (dolist (x ll n)
        (when (member x '(&optional &rest &key &allow-other-keys &aux))
          (return n))
        (setq n (+ n 1)))))
  (defun %req-param-names (ll)
    (let ((res nil))
      (dolist (x ll (nreverse res))
        (when (member x '(&optional &rest &key &allow-other-keys &aux))
          (return (nreverse res)))
        (push x res))))
  (defun %ll-fixed-arity-p (ll)
    (dolist (x ll t)
      (when (member x '(&optional &rest &key &allow-other-keys))
        (return nil))))
  (defun %validate-gf-lambda-list (name ll)
    (unless (listp ll)
      (error 'simple-program-error
             :format-control "DEFGENERIC ~S: invalid lambda-list ~S"
             :format-arguments (list name ll)))
    (let ((state :req)
          (seen-vars nil))
      (flet ((check-var (v)
               (unless (and (symbolp v) (not (null v)) (not (keywordp v)) (not (eq v t)))
                 (error 'simple-program-error
                        :format-control "DEFGENERIC ~S: invalid parameter name ~S"
                        :format-arguments (list name v)))
               (when (member v seen-vars :test #'eq)
                 (error 'simple-program-error
                        :format-control "DEFGENERIC ~S: duplicate parameter ~S"
                        :format-arguments (list name v)))
               (push v seen-vars)))
        (let ((cur ll))
          (tagbody
           lp
             (when (null cur) (go dn))
             (unless (consp cur)
               (error 'simple-program-error
                      :format-control "DEFGENERIC ~S: dotted lambda-list ~S"
                      :format-arguments (list name ll)))
             (let ((x (car cur)))
               (cond
                 ((eq x '&optional)
                  (unless (eq state :req)
                    (error 'simple-program-error
                           :format-control "DEFGENERIC ~S: misplaced &OPTIONAL in ~S"
                           :format-arguments (list name ll)))
                  (setq state :opt))
                 ((eq x '&rest)
                  (unless (member state '(:req :opt))
                    (error 'simple-program-error
                           :format-control "DEFGENERIC ~S: misplaced &REST in ~S"
                           :format-arguments (list name ll)))
                  (setq state :rest))
                 ((eq x '&key)
                  (unless (member state '(:req :opt :after-rest))
                    (error 'simple-program-error
                           :format-control "DEFGENERIC ~S: misplaced &KEY in ~S"
                           :format-arguments (list name ll)))
                  (setq state :key))
                 ((eq x '&allow-other-keys)
                  (unless (eq state :key)
                    (error 'simple-program-error
                           :format-control "DEFGENERIC ~S: misplaced &ALLOW-OTHER-KEYS in ~S"
                           :format-arguments (list name ll)))
                  (setq state :aok))
                 ((member x '(&aux &body &whole &environment))
                  (error 'simple-program-error
                         :format-control "DEFGENERIC ~S: ~S not allowed in generic function lambda-list"
                         :format-arguments (list name x)))
                 ((eq state :req)
                  (check-var x))
                 ((eq state :opt)
                  (cond
                    ((symbolp x) (check-var x))
                    ((and (consp x) (null (cdr x))) (check-var (car x)))
                    (t (error 'simple-program-error
                              :format-control "DEFGENERIC ~S: default value not allowed for &OPTIONAL param ~S"
                              :format-arguments (list name x)))))
                 ((eq state :rest)
                  (check-var x)
                  (setq state :after-rest))
                 ((eq state :after-rest)
                  (error 'simple-program-error
                         :format-control "DEFGENERIC ~S: extra parameter ~S after &REST"
                         :format-arguments (list name x)))
                 ((eq state :key)
                  (cond
                    ((symbolp x) (check-var x))
                    ((and (consp x) (null (cdr x)))
                     (let ((k (car x)))
                       (if (consp k)
                           (if (and (symbolp (car k)) (consp (cdr k)) (null (cddr k)))
                               (check-var (cadr k))
                               (error 'simple-program-error
                                      :format-control "DEFGENERIC ~S: malformed &KEY param ~S"
                                      :format-arguments (list name x)))
                           (check-var k))))
                    (t (error 'simple-program-error
                              :format-control "DEFGENERIC ~S: default value not allowed for &KEY param ~S"
                              :format-arguments (list name x)))))
                 (t
                  (error 'simple-program-error
                         :format-control "DEFGENERIC ~S: unexpected element ~S in lambda-list"
                         :format-arguments (list name x)))))
             (setq cur (cdr cur))
             (go lp)
           dn))
        (when (eq state :rest)
          (error 'simple-program-error
                 :format-control "DEFGENERIC ~S: missing parameter after &REST"
                 :format-arguments (list name)))))))

(defmacro defgeneric (name lambda-list &rest options)
  (%validate-gf-lambda-list name lambda-list)
  (let ((nreq (%count-req-params lambda-list))
        (fixed-p (%ll-fixed-arity-p lambda-list))
        (req-names (%req-param-names lambda-list))
        (method-forms nil)
        (mc-spec nil)
        (apo nil)
        (gf-class nil)
        (seen-opts nil))
    (dolist (opt options)
      (unless (consp opt)
        (error 'simple-program-error
               :format-control "DEFGENERIC ~S: invalid option ~S"
               :format-arguments (list name opt)))
      (let ((ok (car opt)))
        (unless (member ok '(:method declare) :test #'eq)
          (when (member ok seen-opts :test #'eq)
            (error 'simple-program-error
                   :format-control "DEFGENERIC ~S: duplicate option ~S"
                   :format-arguments (list name ok)))
          (push ok seen-opts))
        (case ok
          (:method (push `(defmethod ,name ,@(cdr opt)) method-forms))
          (declare nil)
          (:documentation
           (unless (and (consp (cdr opt)) (null (cddr opt)) (stringp (cadr opt)))
             (error 'simple-program-error
                    :format-control "DEFGENERIC ~S: invalid :DOCUMENTATION option ~S"
                    :format-arguments (list name opt))))
          (:method-combination (setq mc-spec (cdr opt)))
          (:generic-function-class (setq gf-class (second opt)))
          (:method-class nil)
          (:argument-precedence-order
           (let ((order (cdr opt))
                 (seen-apo nil))
             (unless (= (length order) (length req-names))
               (error 'simple-program-error
                      :format-control "DEFGENERIC ~S: :ARGUMENT-PRECEDENCE-ORDER must list every required param exactly once"
                      :format-arguments (list name)))
             (dolist (s order)
               (when (or (not (member s req-names :test #'eq))
                         (member s seen-apo :test #'eq))
                 (error 'simple-program-error
                        :format-control "DEFGENERIC ~S: invalid :ARGUMENT-PRECEDENCE-ORDER ~S"
                        :format-arguments (list name order)))
               (push s seen-apo))
             (setq apo (mapcar (lambda (s) (position s req-names :test #'eq)) order))))
          (otherwise
           (error 'simple-program-error
                  :format-control "DEFGENERIC ~S: unknown option ~S"
                  :format-arguments (list name ok))))))
    `(progn
       (%ensure-generic-function ',name ,nreq ,fixed-p ',lambda-list
                                 ',mc-spec ',apo ',gf-class)
       ,@(nreverse method-forms)
       (fdefinition ',name))))

(defmacro defmethod (name &rest rest)
  (let ((qualifiers nil)
        (p rest))
    (tagbody
     qlp
       (when (and p (not (listp (car p))))
         (push (car p) qualifiers)
         (setq p (cdr p))
         (go qlp)))
    (setq qualifiers (nreverse qualifiers))
    (let* ((sll (car p))
           (body (cdr p))
           (fixed-p (%ll-fixed-arity-p sll))
           (plain-ll nil)
           (spec-exprs nil)
           (in-req t)
           (bname (if (consp name) (second name) name)))
      (dolist (param sll)
        (cond
          ((member param '(&optional &rest &key &allow-other-keys &aux))
           (setq in-req nil)
           (push param plain-ll))
          (in-req
           (if (consp param)
               (let ((v (first param))
                     (sp (second param)))
                 (push v plain-ll)
                 (if (and (consp sp) (eq (car sp) 'eql))
                     (push `(list 'eql ,(second sp)) spec-exprs)
                     (push `',sp spec-exprs)))
               (progn
                 (push param plain-ll)
                 (push ''t spec-exprs))))
          (t (push param plain-ll))))
      (let* ((rev-ll (nreverse plain-ll))
             (has-init-ll (or (member '&optional rev-ll)
                              (member '&key rev-ll)
                              (member '&aux rev-ll))))
        (multiple-value-bind (decls doc forms) (%split-decls body t)
          (declare (ignore doc))
          (let ((cnm-next (gensym "CNM-NEXT-"))
                (cnm-args (gensym "CNM-ARGS-"))
                (cnm-gf (gensym "CNM-GF-")))
            (if has-init-ll
                (let ((meth-args (gensym "METH-ARGS-")))
                  `(%add-method ',name ',qualifiers (list ,@(nreverse spec-exprs))
                                (lambda (&rest ,meth-args)
                                  (let ((,cnm-next *%clos-next-methods*)
                                        (,cnm-args *%clos-current-args*)
                                        (,cnm-gf *%clos-current-gf*))
                                    (setq *%clos-next-methods* nil)
                                    (flet ((next-method-p ()
                                             (not (null ,cnm-next)))
                                           (call-next-method (&rest %cnm-new-args)
                                             (%invoke-next-method ,cnm-next ,cnm-args ,cnm-gf %cnm-new-args)))
                                      (apply (lambda ,rev-ll
                                               ,@decls
                                               (block ,bname ,@forms))
                                             ,meth-args))))
                                ,fixed-p ',sll))
                `(%add-method ',name ',qualifiers (list ,@(nreverse spec-exprs))
                              (lambda ,rev-ll
                                ,@decls
                                (let ((,cnm-next *%clos-next-methods*)
                                      (,cnm-args *%clos-current-args*)
                                      (,cnm-gf *%clos-current-gf*))
                                  (setq *%clos-next-methods* nil)
                                  (flet ((next-method-p ()
                                           (not (null ,cnm-next)))
                                         (call-next-method (&rest %cnm-new-args)
                                           (%invoke-next-method ,cnm-next ,cnm-args ,cnm-gf %cnm-new-args)))
                                    (block ,bname ,@forms))))
                              ,fixed-p ',sll))))))))

;;; ============================================================================
;;; Standard CLOS Generic Functions
;;; ============================================================================

(defgeneric allocate-instance (class &rest initargs))
(defmethod allocate-instance ((class class) &rest initargs)
  (declare (ignore initargs))
  (%default-allocate-instance class))
(defmethod allocate-instance ((class symbol) &rest initargs)
  (declare (ignore initargs))
  (%default-allocate-instance (find-class class)))

(defgeneric shared-initialize (instance slot-names &rest initargs))
(defmethod shared-initialize ((instance standard-object) slot-names &rest initargs)
  (%default-shared-initialize instance slot-names initargs))
(defmethod shared-initialize ((instance t) slot-names &rest initargs)
  (%default-shared-initialize instance slot-names initargs))

(defgeneric initialize-instance (instance &rest initargs))
(defmethod initialize-instance ((instance standard-object) &rest initargs)
  (apply #'shared-initialize instance t initargs))
(defmethod initialize-instance ((instance t) &rest initargs)
  (apply #'shared-initialize instance t initargs))

(defgeneric reinitialize-instance (instance &rest initargs))
(defmethod reinitialize-instance ((instance standard-object) &rest initargs)
  (apply #'shared-initialize instance nil initargs))
(defmethod reinitialize-instance ((instance t) &rest initargs)
  (apply #'shared-initialize instance nil initargs))

(defgeneric make-instance (class &rest initargs))
(defmethod make-instance ((class class) &rest initargs)
  (apply #'%default-make-instance class initargs))
(defmethod make-instance ((class symbol) &rest initargs)
  (apply #'make-instance (find-class class) initargs))

(defgeneric update-instance-for-different-class (previous current &rest initargs))
(defmethod update-instance-for-different-class ((previous standard-object) (current standard-object) &rest initargs)
  (apply #'shared-initialize current t initargs))

(defgeneric update-instance-for-redefined-class (instance added-slots discarded-slots property-list &rest initargs))
(defmethod update-instance-for-redefined-class ((instance standard-object) added-slots discarded-slots property-list &rest initargs)
  (declare (ignore discarded-slots property-list))
  (apply #'shared-initialize instance added-slots initargs))

(defgeneric change-class (instance new-class &rest initargs))
(defmethod change-class ((instance standard-object) (new-class class) &rest initargs)
  (apply #'%default-change-class instance new-class initargs))
(defmethod change-class ((instance standard-object) (new-class symbol) &rest initargs)
  (apply #'change-class instance (find-class new-class) initargs))

(defgeneric make-instances-obsolete (class))
(defmethod make-instances-obsolete ((class class)) class)
(defmethod make-instances-obsolete ((class symbol)) (find-class class))

(defgeneric no-applicable-method (gf &rest args))
(defmethod no-applicable-method (gf &rest args)
  (let ((d (%gf-desc-of gf)))
    (error "No applicable method for generic function ~S with arguments ~S"
           (if d (svref d 0) gf) args)))

(defgeneric no-next-method (gf method &rest args))
(defmethod no-next-method (gf method &rest args)
  (declare (ignore method))
  (let ((d (%gf-desc-of gf)))
    (error "No next method for generic function ~S with arguments ~S"
           (if d (svref d 0) gf) args)))

(defgeneric slot-missing (class object slot-name operation &optional new-value))
(defmethod slot-missing (class object slot-name operation &optional new-value)
  (declare (ignore class new-value))
  (error "~S: slot ~S is missing from ~S" operation slot-name object))

(defgeneric slot-unbound (class instance slot-name))
(defmethod slot-unbound (class instance slot-name)
  (declare (ignore class))
  (error 'unbound-slot :name slot-name :instance instance))

(defgeneric make-load-form (object &optional environment))
(defmethod make-load-form ((object structure-object) &optional env)
  (make-load-form-saving-slots object :environment env))
(defmethod make-load-form ((object t) &optional env)
  (declare (ignore env))
  (error "No MAKE-LOAD-FORM method defined for ~S" object))

(defgeneric print-object (object stream))
(defmethod print-object ((object standard-object) stream)
  (write-string "#<" stream)
  (write-string (symbol-name (class-name (class-of object))) stream)
  (write-char #\> stream)
  object)
(defmethod print-object ((object structure-object) stream)
  (%write-struct-default object stream)
  object)
(defmethod print-object ((object class) stream)
  (write-string "#<" stream)
  (write-string (symbol-name (class-name (class-of object))) stream)
  (write-char #\Space stream)
  (prin1 (class-name object) stream)
  (write-char #\> stream)
  object)
(defmethod print-object ((object method) stream)
  (write-string "#<STANDARD-METHOD " stream)
  (let ((gf (col-mop::method-generic-function object)))
    (when gf (prin1 (col-mop::generic-function-name gf) stream)))
  (write-char #\> stream)
  object)
(defmethod print-object ((object col-mop::slot-definition) stream)
  (write-string "#<" stream)
  (write-string (symbol-name (class-name (class-of object))) stream)
  (write-char #\Space stream)
  (prin1 (col-mop::slot-definition-name object) stream)
  (write-char #\> stream)
  object)
(defmethod print-object ((object col-mop::eql-specializer) stream)
  (write-string "#<EQL-SPECIALIZER " stream)
  (prin1 (col-mop::eql-specializer-object object) stream)
  (write-char #\> stream)
  object)
(defmethod print-object ((object standard-generic-function) stream)
  (write-string "#<STANDARD-GENERIC-FUNCTION " stream)
  (prin1 (col-mop::generic-function-name object) stream)
  (write-char #\> stream)
  object)
(defmethod print-object ((object t) stream)
  (%write-object object stream 0)
  object)

(setq *print-object-hook* (lambda (obj stream) (print-object obj stream)))

;;; ============================================================================
;;; Standard CL & AMOP Introspection Functions (COL-MOP)
;;; ============================================================================

(defun add-method (gf method)
  (let ((d (%gf-desc-of gf)))
    (unless d (error "ADD-METHOD: ~S is not a generic function" gf))
    (when (and (svref method 5) (not (eq (svref method 5) (svref d 8))))
      (error 'simple-error
             :format-control "ADD-METHOD: method ~S already belongs to another generic function"
             :format-arguments (list method)))
    (%check-method-congruence (svref d 11) (svref method 4) (svref d 0))
    (let* ((quals (svref method 1))
           (specs (svref method 2)))
      (unless (= (length specs) (svref d 1))
        (error 'simple-error
               :format-control "ADD-METHOD: method has ~D specializers, generic function ~S expects ~D"
               :format-arguments (list (length specs) (svref d 0) (svref d 1))))
      (let ((old (remove-if (lambda (om)
                              (and (equal (svref om 1) quals)
                                   (equal (svref om 2) specs)))
                            (svref d 2))))
        (%svset method 5 (svref d 8))
        (%svset d 2 (cons method old))
        (dolist (sp specs)
          (pushnew method (gethash sp *clos-direct-methods*) :test #'eq))
        (%gf-recompute-flags d)
        (svref d 8)))))

(defun remove-method (gf method)
  (let ((d (%gf-desc-of gf)))
    (unless d (error "REMOVE-METHOD: ~S is not a generic function" gf))
    (%svset d 2 (remove method (svref d 2) :test #'eq))
    (%svset method 5 nil)
    (dolist (sp (svref method 2))
      (setf (gethash sp *clos-direct-methods*)
            (remove method (gethash sp *clos-direct-methods*) :test #'eq)))
    (%gf-recompute-flags d)
    (svref d 8)))

(defun find-method (gf qualifiers specializers &optional (errorp t))
  (let ((d (%gf-desc-of gf)))
    (unless d (error "FIND-METHOD: ~S is not a generic function" gf))
    (unless (= (length specializers) (svref d 1))
      (error 'simple-error
             :format-control "FIND-METHOD: expected ~D specializers for ~S, got ~D"
             :format-arguments (list (svref d 1) (svref d 0) (length specializers))))
    (let* ((specs (mapcar #'%resolve-specializer specializers))
           (hit (find-if (lambda (m)
                           (and (equal (svref m 1) qualifiers)
                                (equal (svref m 2) specs)))
                         (svref d 2))))
      (cond
        (hit hit)
        (errorp (error "FIND-METHOD: no method on ~S with qualifiers ~S and specializers ~S"
                       (svref d 0) qualifiers specializers))
        (t nil)))))

(defun compute-applicable-methods (gf args)
  (let ((d (%gf-desc-of gf)))
    (unless d (error "COMPUTE-APPLICABLE-METHODS: ~S is not a generic function" gf))
    (let ((arg-classes (mapcar #'class-of args)))
      (%compute-applicable-methods-internal d args arg-classes))))

(defun col-mop::compute-applicable-methods-using-classes (gf classes)
  (let ((d (%gf-desc-of gf)))
    (unless d (error "COMPUTE-APPLICABLE-METHODS-USING-CLASSES: ~S is not a generic function" gf))
    (if (svref d 6)
        (values nil nil)
        (let ((applicable nil))
          (dolist (m (svref d 2))
            (let ((specs (svref m 2)) (ok t))
              (do ((s specs (cdr s)) (c classes (cdr c)))
                  ((or (null s) (null c)))
                (unless (and (%clos-class-p (car s)) (%clos-subclassp (car c) (car s)))
                  (setq ok nil) (return)))
              (when ok (push m applicable))))
          (values (sort applicable (lambda (m1 m2) (%method-more-specific-p m1 m2 classes (svref d 14))))
                  t)))))

(defun ensure-generic-function (name &key lambda-list argument-precedence-order
                                          declare documentation environment
                                          generic-function-class method-class
                                          method-combination)
  (declare (ignore declare documentation environment method-class))
  (let* ((nreq (if lambda-list (%count-req-params lambda-list) 1))
         (fixed-p (if lambda-list (%ll-fixed-arity-p lambda-list) nil))
         (req-names (when lambda-list (%req-param-names lambda-list)))
         (apo (when (and argument-precedence-order req-names)
                (mapcar (lambda (s) (or (position s req-names :test #'eq) 0))
                        argument-precedence-order)))
         (d (%ensure-generic-function name nreq fixed-p lambda-list
                                      method-combination apo generic-function-class)))
    (svref d 8)))

(defun col-mop::ensure-generic-function-using-class (gf name &rest keys)
  (declare (ignore gf))
  (apply #'ensure-generic-function name keys))

;; Class introspection (AMOP)
(defun col-mop::class-direct-superclasses (c) (%cls-supers c))
(defun col-mop::class-direct-subclasses (c)   (%cls-subclasses c))
(defun col-mop::class-direct-slots (c)        (%cls-dslots c))
(defun col-mop::class-finalized-p (c)         (%cls-finalized-p c))
(defun col-mop::class-direct-default-initargs (c) (%cls-direct-def-inits c))

(defun col-mop::finalize-inheritance (c)
  (%finalize-class-internal c)
  nil)

(defun col-mop::class-precedence-list (c)
  (%ensure-finalized c)
  (%cls-cpl c))

(defun col-mop::class-slots (c)
  (%ensure-finalized c)
  (let* ((ev (%cls-eslots c))
         (res nil))
    (dotimes (i (length ev) (nreverse res))
      (push (svref ev i) res))))

(defun col-mop::class-default-initargs (c)
  (%ensure-finalized c)
  (%cls-def-inits c))

(defun col-mop::class-prototype (c)
  (%ensure-finalized c)
  (or (%cls-prototype c)
      (let ((p (allocate-instance c)))
        (%svset c 14 p)
        p)))

(defun col-mop::add-direct-subclass (super sub)
  (%register-direct-subclass super sub)
  sub)

(defun col-mop::remove-direct-subclass (super sub)
  (%unregister-direct-subclass super sub)
  sub)

;; Generic Function introspection (AMOP)
(defun col-mop::generic-function-name (gf)
  (let ((d (%gf-desc-of gf))) (when d (svref d 0))))

(defun col-mop::generic-function-lambda-list (gf)
  (let ((d (%gf-desc-of gf))) (when d (svref d 11))))

(defun col-mop::generic-function-methods (gf)
  (let ((d (%gf-desc-of gf))) (when d (svref d 2))))

(defun col-mop::generic-function-method-class (gf)
  (declare (ignore gf))
  *class-standard-method*)

(defun col-mop::generic-function-method-combination (gf)
  (let ((d (%gf-desc-of gf))) (when d (svref d 13))))

(defun col-mop::generic-function-argument-precedence-order (gf)
  (let ((d (%gf-desc-of gf)))
    (when d
      (let ((ll (svref d 11))
            (apo (svref d 14)))
        (let ((reqs (when ll (%req-param-names ll))))
          (if (and apo reqs)
              (mapcar (lambda (i) (nth i reqs)) apo)
              reqs))))))

(defun col-mop::generic-function-declarations (gf)
  (declare (ignore gf))
  nil)

(defun col-mop::specializer-direct-methods (sp)
  (gethash sp *clos-direct-methods*))

(defun col-mop::specializer-direct-generic-functions (sp)
  (let ((gfs nil))
    (dolist (m (gethash sp *clos-direct-methods*) gfs)
      (let ((gf (svref m 5)))
        (when gf (pushnew gf gfs :test #'eq))))))

(defun col-mop::add-direct-method (sp m)
  (pushnew m (gethash sp *clos-direct-methods*) :test #'eq)
  m)

(defun col-mop::remove-direct-method (sp m)
  (setf (gethash sp *clos-direct-methods*)
        (remove m (gethash sp *clos-direct-methods*) :test #'eq))
  m)

(defun col-mop::extract-lambda-list (sll)
  (let ((res nil) (in-req t))
    (dolist (p sll (nreverse res))
      (cond
        ((member p '(&optional &rest &key &allow-other-keys &aux))
         (setq in-req nil) (push p res))
        (in-req (push (if (consp p) (car p) p) res))
        (t (push p res))))))

(defun col-mop::extract-specializer-names (sll)
  (let ((res nil))
    (dolist (p sll (nreverse res))
      (when (member p '(&optional &rest &key &allow-other-keys &aux))
        (return (nreverse res)))
      (push (if (consp p) (second p) t) res))))

;; AMOP Generic Protocols (customizable by user metaclasses!)
(defgeneric col-mop::validate-superclass (class superclass))
(defmethod col-mop::validate-superclass ((class class) (superclass class)) t)

(defgeneric col-mop::compute-class-precedence-list (class))
(defmethod col-mop::compute-class-precedence-list ((class class))
  (%compute-cpl class (%cls-supers class)))

(defgeneric col-mop::compute-slots (class))
(defmethod col-mop::compute-slots ((class class))
  (%default-compute-slots class))

(defmethod make-instance ((class (eql *class-standard-effective-slot-definition*))
                          &key name initargs initform initfunction
                               (allocation :instance) (type t)
                               readers writers location documentation
                          &allow-other-keys)
  (%make-slot-def :effective name initargs initform initfunction
                  allocation type readers writers location documentation))

(defmethod make-instance ((class (eql *class-standard-direct-slot-definition*))
                          &key name initargs initform initfunction
                               (allocation :instance) (type t)
                               readers writers location documentation
                          &allow-other-keys)
  (%make-slot-def :direct name initargs initform initfunction
                  allocation type readers writers location documentation))

(defgeneric col-mop::compute-effective-slot-definition (class name direct-slot-definitions))
(defmethod col-mop::compute-effective-slot-definition ((class class) name direct-slot-definitions)
  (let ((initargs nil)
        (initform nil)
        (initfn nil)
        (has-init nil)
        (alloc nil)
        (stype t)
        (doc nil))
    ;; direct-slot-definitions is ordered most-specific-first (AMOP)
    (dolist (d direct-slot-definitions)
      (dolist (ia (col-mop::slot-definition-initargs d))
        (pushnew ia initargs :test #'eq))
      (when (and (not has-init) (col-mop::slot-definition-initfunction d))
        (setq has-init t
              initform (col-mop::slot-definition-initform d)
              initfn (col-mop::slot-definition-initfunction d)))
      (unless alloc
        (setq alloc (col-mop::slot-definition-allocation d)))
      (let ((dt (col-mop::slot-definition-type d)))
        (unless (eq dt t)
          (setq stype (if (eq stype t) dt `(and ,stype ,dt)))))
      (unless doc
        (setq doc (%sd-doc d))))
    (let* ((alloc (or alloc :instance))
           (initargs (nreverse initargs))
           (esd-initargs (list :name name
                               :initargs initargs
                               :initform initform
                               :initfunction initfn
                               :allocation alloc
                               :type stype
                               :documentation doc))
           (esd-cls (apply #'col-mop::effective-slot-definition-class class esd-initargs)))
      (if (eq esd-cls *class-standard-effective-slot-definition*)
          (%make-slot-def :effective name initargs initform initfn
                          alloc stype nil nil nil doc)
          (apply #'make-instance esd-cls esd-initargs)))))

(defgeneric col-mop::compute-default-initargs (class))
(defmethod col-mop::compute-default-initargs ((class class))
  (col-mop::class-default-initargs class))

(defgeneric col-mop::direct-slot-definition-class (class &rest initargs))
(defmethod col-mop::direct-slot-definition-class ((class class) &rest initargs)
  (declare (ignore class initargs))
  *class-standard-direct-slot-definition*)

(defgeneric col-mop::effective-slot-definition-class (class &rest initargs))
(defmethod col-mop::effective-slot-definition-class ((class class) &rest initargs)
  (declare (ignore class initargs))
  *class-standard-effective-slot-definition*)

(defgeneric col-mop::reader-method-class (class direct-slot &rest initargs))
(defmethod col-mop::reader-method-class ((class class) direct-slot &rest initargs)
  (declare (ignore class direct-slot initargs))
  *class-standard-reader-method*)

(defgeneric col-mop::writer-method-class (class direct-slot &rest initargs))
(defmethod col-mop::writer-method-class ((class class) direct-slot &rest initargs)
  (declare (ignore class direct-slot initargs))
  *class-standard-writer-method*)

(defgeneric col-mop::slot-value-using-class (class object slotd))
(defmethod col-mop::slot-value-using-class ((class standard-class) object (slotd col-mop::standard-effective-slot-definition))
  (%raw-slot-value object (col-mop::slot-definition-name slotd)))
(defmethod col-mop::slot-value-using-class ((class class) object slotd)
  (%raw-slot-value object (col-mop::slot-definition-name slotd)))

(defgeneric (setf col-mop::slot-value-using-class) (new-value class object slotd))
(defmethod (setf col-mop::slot-value-using-class) (new-value (class standard-class) object (slotd col-mop::standard-effective-slot-definition))
  (%raw-set-slot-value new-value object (col-mop::slot-definition-name slotd)))
(defmethod (setf col-mop::slot-value-using-class) (new-value (class class) object slotd)
  (%raw-set-slot-value new-value object (col-mop::slot-definition-name slotd)))

(defgeneric col-mop::slot-boundp-using-class (class object slotd))
(defmethod col-mop::slot-boundp-using-class ((class standard-class) object (slotd col-mop::standard-effective-slot-definition))
  (%raw-slot-boundp object (col-mop::slot-definition-name slotd)))
(defmethod col-mop::slot-boundp-using-class ((class class) object slotd)
  (%raw-slot-boundp object (col-mop::slot-definition-name slotd)))

(defgeneric col-mop::slot-makunbound-using-class (class object slotd))
(defmethod col-mop::slot-makunbound-using-class ((class standard-class) object (slotd col-mop::standard-effective-slot-definition))
  (%raw-slot-makunbound object (col-mop::slot-definition-name slotd)))
(defmethod col-mop::slot-makunbound-using-class ((class class) object slotd)
  (%raw-slot-makunbound object (col-mop::slot-definition-name slotd)))

;; Reset custom-svuc flag after installing the standard built-in methods above!
(setq *%clos-custom-svuc-p* nil)

(defun col-mop::ensure-class (name &rest keys &key direct-superclasses direct-slots
                                                  direct-default-initargs metaclass
                                                  &allow-other-keys)
  (let ((slot-plists
          (mapcar (lambda (sd)
                    (if (%slot-def-p sd)
                        (list :name (svref sd 2) :initargs (svref sd 3)
                              :initform (svref sd 4) :initfunction (svref sd 5)
                              :allocation (svref sd 6) :type (svref sd 7)
                              :readers (svref sd 8) :writers (svref sd 9)
                              :documentation (svref sd 11))
                        sd))
                  direct-slots)))
    (%ensure-class name direct-superclasses slot-plists direct-default-initargs
                   :metaclass metaclass :initargs keys)))

(defun col-mop::ensure-class-using-class (class name &rest keys)
  (declare (ignore class))
  (apply #'col-mop::ensure-class name keys))

(defun col-mop::compute-effective-method (gf mc methods)
  (declare (ignore gf mc))
  (if (null methods)
      nil
      `(call-method ,(car methods) ,(cdr methods))))

(defun col-mop::make-method-lambda (gf method lambda-expr env)
  (declare (ignore gf method env))
  (values lambda-expr nil))

;;; ============================================================================
;;; Export All AMOP Symbols from COL-MOP
;;; ============================================================================

(let ((mop-pkg (find-package "COL-MOP")))
  (dolist (sym '(;; Metaobject classes
                 col-mop::metaobject col-mop::specializer col-mop::eql-specializer
                 class built-in-class col-mop::forward-referenced-class
                 standard-class structure-class col-mop::funcallable-standard-class
                 standard-object structure-object col-mop::funcallable-standard-object
                 generic-function standard-generic-function
                 method standard-method col-mop::standard-accessor-method
                 col-mop::standard-reader-method col-mop::standard-writer-method
                 col-mop::slot-definition col-mop::direct-slot-definition
                 col-mop::effective-slot-definition col-mop::standard-slot-definition
                 col-mop::standard-direct-slot-definition col-mop::standard-effective-slot-definition
                 method-combination
                 ;; EQL specializers
                 col-mop::intern-eql-specializer col-mop::eql-specializer-object
                 ;; Class inspection & finalization
                 class-name col-mop::class-direct-superclasses col-mop::class-direct-subclasses
                 col-mop::class-precedence-list col-mop::class-direct-slots col-mop::class-slots
                 col-mop::class-direct-default-initargs col-mop::class-default-initargs
                 col-mop::class-finalized-p col-mop::finalize-inheritance col-mop::class-prototype
                 col-mop::compute-class-precedence-list col-mop::compute-slots
                 col-mop::compute-effective-slot-definition col-mop::compute-default-initargs
                 col-mop::direct-slot-definition-class col-mop::effective-slot-definition-class
                 col-mop::validate-superclass col-mop::add-direct-subclass col-mop::remove-direct-subclass
                 col-mop::ensure-class col-mop::ensure-class-using-class col-mop::subclassp
                 ;; Slot definitions
                 col-mop::slot-definition-name col-mop::slot-definition-initargs
                 col-mop::slot-definition-initform col-mop::slot-definition-initfunction
                 col-mop::slot-definition-allocation col-mop::slot-definition-type
                 col-mop::slot-definition-readers col-mop::slot-definition-writers
                 col-mop::slot-definition-location
                 ;; Slot access MOP
                 col-mop::slot-value-using-class col-mop::slot-boundp-using-class
                 col-mop::slot-makunbound-using-class
                 col-mop::standard-instance-access col-mop::funcallable-standard-instance-access
                 ;; Funcallable instances
                 col-mop::set-funcallable-instance-function
                 ;; Generic functions & methods
                 col-mop::generic-function-name col-mop::generic-function-lambda-list
                 col-mop::generic-function-methods col-mop::generic-function-method-class
                 col-mop::generic-function-method-combination
                 col-mop::generic-function-argument-precedence-order
                 col-mop::generic-function-declarations
                 col-mop::method-function col-mop::method-generic-function
                 col-mop::method-lambda-list col-mop::method-specializers
                 method-qualifiers col-mop::accessor-method-slot-definition
                 add-method remove-method find-method
                 compute-applicable-methods col-mop::compute-applicable-methods-using-classes
                 col-mop::compute-effective-method
                 ensure-generic-function col-mop::ensure-generic-function-using-class
                 col-mop::extract-lambda-list col-mop::extract-specializer-names
                 col-mop::specializer-direct-generic-functions col-mop::specializer-direct-methods
                 col-mop::add-direct-method col-mop::remove-direct-method
                 col-mop::make-method-lambda
                 col-mop::reader-method-class col-mop::writer-method-class))
    (export sym mop-pkg)))
