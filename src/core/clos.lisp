;;;; Come On Lisp — Complete ANSI CLOS + AMOP (COL-MOP)
;;;; DEFCLASS, DEFGENERIC, DEFMETHOD, MAKE-INSTANCE, SLOT-VALUE, WITH-SLOTS,
;;;; WITH-ACCESSORS, IN-PLACE CHANGE-CLASS, REINITIALIZE-INSTANCE,
;;;; Forward-Referenced Superclasses, Lazy Finalization, :ALLOCATION :CLASS,
;;;; Custom Metaclasses, Funcallable Standard Objects, Slot/Method/EQL Metaobjects,
;;;; DEFINE-METHOD-COMBINATION + All 10 Standard Combinations, Fast Inline Dispatch Cache!

(in-package #:cl-user)

;;; ============================================================================
;;; Class Descriptor Representation (19-slot Simple-Vector)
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
;;;   18: instantiated-p
;;; ============================================================================

(defvar *clos-classes* (make-hash-table :test 'eq))
(defvar *clos-class-id-counter* 0)
(defvar *clos-generic-functions* (make-hash-table :test 'equal))
(defvar *clos-gf-by-fn* (make-hash-table :test 'eq))
(defvar *clos-funcallable-instances* (make-hash-table :test 'eq)) ; closure -> (list backing-inst fn-cell)

(defun %make-specializer-tables ()
  (cons (make-hash-table :test 'eq) (make-hash-table :test 'eql)))

(defun %specializer-table (tables value)
  (if (or (numberp value) (characterp value)) (cdr tables) (car tables)))

(defvar *clos-vector-metaobjects* (make-hash-table :test 'eq :weakness :key))
(defvar *clos-eql-specializers* (%make-specializer-tables))
(defvar *clos-inline-methods* (make-hash-table :test 'eq))
(defvar *clos-combination-specs* (make-hash-table :test 'eq))
(defvar *clos-dependents* (make-hash-table :test 'eq))
(defvar *clos-method-combinations* (make-hash-table :test 'eq))
(defvar *clos-direct-methods* (make-hash-table :test 'eq)) ; specializer -> list of methods
(defvar *literal-slot-initializers* (make-hash-table :test 'eql))
(defvar *clos-constructor-plans* (make-hash-table :test 'eq))
(defvar *clos-dispatch-protocols* nil)
(defvar *clos-computing-effective-methods* nil)
(defvar *clos-standard-init-methods* nil)
(defvar *clos-standard-make-methods* nil)
(defvar *clos-constructor-generation* 0)
(defvar *clos-dispatch-generation* (list nil))

(defun %invalidate-call-sites ()
  (setq *clos-dispatch-generation* (list nil)))

(defun %invalidate-constructors ()
  (incf *clos-constructor-generation*)
  (clrhash *clos-constructor-plans*))

(defvar *%clos-unbound-slot* (make-symbol "%UNBOUND-SLOT"))
(defvar *%clos-custom-svuc-p* nil)
(defvar *%clos-next-methods* nil)
(defvar *%clos-protocol-ready* nil)
(defvar *%clos-finalizing* nil)
(defvar *clos-documentation* (make-hash-table :test 'eq))

(defun %allocate-metaobject-vector (length)
  (let ((object (%alloc-vec 8 length 8)))
    (setf (gethash object *clos-vector-metaobjects*) t)
    object))

(defun %clos-class-p (x)
  (and (simple-vector-p x)
       (= (length x) 19)
       (eq (svref x 0) :%clos-class)
       (%weak-eq-gethash x *clos-vector-metaobjects* nil)))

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
  (let ((c (%allocate-metaobject-vector 19))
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
    (%svset c 18 nil)
    c))

(defun find-class (name &optional (errorp t) env)
  (declare (ignore env))
  (let ((c (gethash name *clos-classes*)))
    (cond
      ((and c (not (eq (%cls-kind c) :forward-referenced-class))) c)
      (errorp (error "FIND-CLASS: no class named ~S" name))
      (t nil))))

(defun (setf find-class) (new-val name &optional errorp env)
  (declare (ignore errorp env))
  (if new-val
      (setf (gethash name *clos-classes*) new-val)
      (remhash name *clos-classes*))
  (%invalidate-constructors)
  (%invalidate-call-sites)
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
       (eq (svref x 0) :%clos-slot-def)
       (%weak-eq-gethash x *clos-vector-metaobjects* nil)))

(defun %make-slot-def (kind name initargs initform initfn allocation type readers writers location doc)
  (let ((sd (%allocate-metaobject-vector 12)))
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
  (if (%slot-def-p sd) (svref sd 2) (%raw-slot-value sd 'col-mop::%name)))
(defun col-mop::slot-definition-initargs (sd)
  (if (%slot-def-p sd) (svref sd 3) (if (%raw-slot-boundp sd 'col-mop::%initargs) (%raw-slot-value sd 'col-mop::%initargs) nil)))
(defun col-mop::slot-definition-initform (sd)
  (if (%slot-def-p sd) (svref sd 4) (if (%raw-slot-boundp sd 'col-mop::%initform) (%raw-slot-value sd 'col-mop::%initform) nil)))
(defun col-mop::slot-definition-initfunction (sd)
  (if (%slot-def-p sd) (svref sd 5) (if (%raw-slot-boundp sd 'col-mop::%initfunction) (%raw-slot-value sd 'col-mop::%initfunction) nil)))
(defun col-mop::slot-definition-allocation (sd)
  (if (%slot-def-p sd) (svref sd 6) (if (%raw-slot-boundp sd 'col-mop::%allocation) (%raw-slot-value sd 'col-mop::%allocation) :instance)))
(defun col-mop::slot-definition-type (sd)
  (if (%slot-def-p sd) (svref sd 7) (if (%raw-slot-boundp sd 'col-mop::%type) (%raw-slot-value sd 'col-mop::%type) t)))
(defun col-mop::slot-definition-readers (sd)
  (if (%slot-def-p sd) (svref sd 8) (if (%raw-slot-boundp sd 'col-mop::%readers) (%raw-slot-value sd 'col-mop::%readers) nil)))
(defun col-mop::slot-definition-writers (sd)
  (if (%slot-def-p sd) (svref sd 9) (if (%raw-slot-boundp sd 'col-mop::%writers) (%raw-slot-value sd 'col-mop::%writers) nil)))
(defun col-mop::slot-definition-location (sd)
  (if (%slot-def-p sd) (svref sd 10) (if (%raw-slot-boundp sd 'col-mop::%location) (%raw-slot-value sd 'col-mop::%location) nil)))
(defun %sd-set-location (sd loc)
  (if (%slot-def-p sd) (%svset sd 10 loc) (%raw-set-slot-value loc sd 'col-mop::%location)))
(defun %sd-doc (sd)
  (if (%slot-def-p sd) (svref sd 11) (if (%raw-slot-boundp sd 'col-mop::%documentation) (%raw-slot-value sd 'col-mop::%documentation) nil)))

;;; ============================================================================
;;; EQL Specializer Metaobject (Simple-Vector: #(:%clos-eql-spec object))
;;; ============================================================================

(defun %eql-spec-p (x)
  (and (simple-vector-p x)
       (= (length x) 2)
       (eq (svref x 0) :%clos-eql-spec)
       (%weak-eq-gethash x *clos-vector-metaobjects* nil)))

(defun col-mop::intern-eql-specializer (object)
  (or (gethash object (%specializer-table *clos-eql-specializers* object))
      (let ((sp (%allocate-metaobject-vector 2)))
        (%svset sp 0 :%clos-eql-spec)
        (%svset sp 1 object)
        (setf (gethash object (%specializer-table *clos-eql-specializers* object)) sp)
        sp)))

(defun col-mop::eql-specializer-object (sp)
  (if (%eql-spec-p sp)
      (svref sp 1)
      (error "EQL-SPECIALIZER-OBJECT: ~S is not an eql-specializer" sp)))

;;; ============================================================================
;;; Method Metaobjects
;;; ============================================================================

(defun %clos-method-p (x)
  (and (%instancep x)
       (%clos-class-p (%inst-layout x))
       (%clos-subclassp (%inst-layout x) *class-method*)))

(defun %method-keywords (method)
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
  (%make-boot-class 'col-mop::funcallable-standard-object '(standard-object function) :standard-class))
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
  (list (%make-slot-def :direct 'col-mop::%name '(:name) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'col-mop::%initargs '(:initargs) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'col-mop::%initform '(:initform) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'col-mop::%initfunction '(:initfunction :initfn) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'col-mop::%allocation '(:allocation) ':instance (lambda () :instance) :instance t nil nil nil nil)
        (%make-slot-def :direct 'col-mop::%type '(:type) 't (lambda () t) :instance t nil nil nil nil)
        (%make-slot-def :direct 'col-mop::%readers '(:readers) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'col-mop::%writers '(:writers) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'col-mop::%location '(:location) nil nil :instance t nil nil nil nil)
        (%make-slot-def :direct 'col-mop::%documentation '(:documentation) nil nil :instance t nil nil nil nil)))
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
                 *class-funcallable-standard-object*
                 *class-method* *class-standard-method* *class-standard-accessor-method*
                 *class-standard-reader-method* *class-standard-writer-method*
                 *class-slot-definition* *class-direct-slot-definition*
                 *class-effective-slot-definition* *class-standard-slot-definition*
                 *class-standard-direct-slot-definition* *class-standard-effective-slot-definition*
                 *class-method-combination*))
  (%svset c 11 *class-standard-class*))
(dolist (c (list *class-generic-function*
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

(defun %clos-vector-metaobject-p (obj)
  (and (simple-vector-p obj)
       (case (%hdr-data obj)
         (19 (%clos-class-p obj))
         (12 (%slot-def-p obj))
         (2 (%eql-spec-p obj)))))

(defun %simple-vector-class (obj)
  (case (%hdr-data obj)
    (19 (if (%clos-class-p obj) (%cls-metaclass obj) *class-vector*))
    (12 (if (%slot-def-p obj)
            (if (eq (%svref obj 1) :direct) *class-standard-direct-slot-definition*
                *class-standard-effective-slot-definition*)
            *class-vector*))
    (2 (if (%eql-spec-p obj) *class-eql-specializer* *class-vector*))
    (otherwise *class-vector*)))

(defmacro %instance-class-layout-p (layout)
  `(and (simple-vector-p ,layout) (= (%hdr-data ,layout) 19)
        (eq (%svref ,layout 0) :%clos-class)))

(defun class-of (obj)
  (cond
    ((fixnump obj) *class-fixnum*)
    ((null obj) *class-null*)
    ((consp obj) *class-cons*)
    ((symbolp obj) *class-symbol*)
    ((characterp obj) *class-character*)
    ((%instancep obj)
     (let ((layout (%inst-layout obj)))
       (if (%clos-class-p layout)
           layout
           (if (simple-vector-p layout)
               (or (gethash (svref layout 0) *clos-classes*) *class-structure-object*)
               *class-structure-object*))))
    ((functionp obj)
     (let ((fi (gethash obj *clos-funcallable-instances*)))
       (if fi
           (%inst-layout (car fi))
           (let ((gf (gethash obj *clos-gf-by-fn*)))
             (if gf (or (svref gf 12) *class-standard-generic-function*) *class-function*)))))
    ((%sfloatp obj) *class-single-float*)
    ((%otherp obj)
     (case (%widetag-of obj)
       (4 *class-double-float*)
       (5 *class-bignum*)
       (6 *class-ratio*)
       (7 *class-complex*)
       (8 (%simple-vector-class obj))
       ((9 10) *class-string*)
       (11 *class-bit-vector*)
       ((12 13 14 15 16 17 18 19 30 31 32 33) *class-vector*)
       (20 (cond ((stringp obj) *class-string*)
                 ((bit-vector-p obj) *class-bit-vector*)
                 ((vectorp obj) *class-vector*)
                 (t *class-array*)))
       (21 *class-hash-table*)
       (22 *class-package*)
       (23 (case (%obj-ref obj 0)
             (:fd *class-file-stream*)
             ((:string-in :string-out) *class-string-stream*)
             (:synonym *class-synonym-stream*)
             (:broadcast *class-broadcast-stream*)
             (:concatenated *class-concatenated-stream*)
             (:echo *class-echo-stream*)
             (:two-way *class-two-way-stream*)
             (otherwise *class-stream*)))
       (24 *class-readtable*)
       (25 (if (stringp (%obj-ref obj 0)) *class-logical-pathname* *class-pathname*))
       (26 *class-random-state*)
       (otherwise *class-t*)))
    (t *class-t*)))

(defun %ensure-finalized (cls)
  (unless (or (%cls-finalized-p cls) (member cls *%clos-finalizing*))
    (if *%clos-protocol-ready*
        (col-mop::finalize-inheritance cls)
        (%finalize-class-internal cls)))
  cls)

(defun %clos-subclassp (c1 c2)
  (when (eq c1 c2) (return-from %clos-subclassp t))
  (let ((cpl (%cls-cpl c1)))
    (when (and (null cpl) (%can-finalize-p c1))
      (%ensure-finalized c1)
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
      (when (eq (%cls-kind target) :forward-referenced-class)
        (error "Undefined class ~S" (%cls-name target)))
      (%clos-subclassp (class-of obj) target))))

;;; ============================================================================
;;; Forward-Referenced Classes, Finalization & Structure Class Integration
;;; ============================================================================

(defun %ensure-forward-referenced-class (name)
  (or (gethash name *clos-classes*)
      (let ((c (%alloc-class-vec name :forward-referenced-class *class-forward-referenced-class*)))
        (setf (gethash name *clos-classes*) c)
        c)))

(defun %standard-discriminator-p (d)
  (eq (svref d 4) (car (second (gethash (svref d 8) *clos-funcallable-instances*)))))

(defun %custom-dispatch-p (gf)
  (or (not (eq (svref gf 12) *class-standard-generic-function*))
      (some (lambda (protocol)
              (let ((d (car protocol)) (standard (cdr protocol)))
                (or (not (%standard-discriminator-p d))
                    (not (member standard (svref d 2)))
                    (some (lambda (m)
                            (and (not (eq m standard))
                                 (%spec-matches-p (car (%inst-ref m 3)) (svref gf 8) (svref gf 12))))
                          (svref d 2)))))
            *clos-dispatch-protocols*)))

(defun %clear-gf-cache (gf &optional standard-protocols)
  (%svset gf 7 (if standard-protocols
                   (not (eq (svref gf 12) *class-standard-generic-function*))
                   (%custom-dispatch-p gf)))
  (%svset gf 9 (%alloc-vec 8 16 8))
  (let ((cache (svref gf 5)))
    (unless (zerop (hash-table-count cache)) (clrhash cache)))
  (let ((tables (svref gf 6)))
    (when tables
      (dotimes (i (length tables))
        (when (svref tables i)
          (flet ((clear (object entry) (declare (ignore object)) (setf (cdr entry) nil)))
            (maphash #'clear (car (svref tables i)))
            (maphash #'clear (cdr (svref tables i))))))))
  (%invalidate-call-sites))

(defun %invalidate-all-gf-caches ()
  (%invalidate-constructors)
  (let ((standard (every (lambda (protocol)
                           (let* ((d (car protocol)) (methods (svref d 2)))
                             (and (eq (car methods) (cdr protocol)) (null (cdr methods))
                                  (%standard-discriminator-p d))))
                         *clos-dispatch-protocols*)))
    (maphash (lambda (fn gf) (declare (ignore fn)) (%clear-gf-cache gf standard))
             *clos-gf-by-fn*)))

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

(defun %default-class-initargs (cls)
  (let ((result nil))
    (dolist (sc (%cls-cpl cls) (nreverse result))
      (dolist (di (%cls-direct-def-inits sc))
        (unless (assoc (car di) result)
          (push di result))))))

(defun %finalize-class-internal (cls)
  (when (eq (%cls-kind cls) :forward-referenced-class)
    (error "Cannot finalize forward-referenced class ~S" (%cls-name cls)))
  (dolist (super (%cls-supers cls))
    (%ensure-finalized super))
  (let ((cpl (if *%clos-protocol-ready*
                 (col-mop::compute-class-precedence-list cls)
                 (%compute-cpl cls (%cls-supers cls)))))
    (let ((old (%cls-cpl cls)))
      (%svset cls 3 cpl)
      (when (and old (not (equal old cpl))) (%invalidate-all-gf-caches)))
    (let ((merged-def-inits (if *%clos-protocol-ready*
                                (col-mop::compute-default-initargs cls)
                                (%default-class-initargs cls)))
          (class-slots-ht (%cls-class-slots cls)))
      (let* ((esd-list (if *%clos-protocol-ready*
                           (col-mop::compute-slots cls)
                           (%default-compute-slots cls)))
             (nslots (length esd-list))
             (evec (%alloc-vec 8 nslots 8))
             (smap (make-hash-table :test 'eq))
             (shared (make-hash-table :test 'eq))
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
                  (setf (gethash sname shared) cell))
                (progn
                  (%sd-set-location esd inst-idx)
                  (setf (gethash sname smap) inst-idx)
                  (setq inst-idx (+ inst-idx 1))))
            (%svset evec ei esd)
            (dolist (ia (col-mop::slot-definition-initargs esd))
              (push (cons ia sname) imap))
            (setq ei (+ ei 1))))
        (%svset cls 15 shared)
        (%svset cls 5 evec)
        (%svset cls 6 smap)
        (%svset cls 7 (nreverse imap))
        (%svset cls 8 merged-def-inits)
        (%svset cls 13 t)
        (%svset cls 14 nil)
        (%invalidate-call-sites)
        (when (and (eq (%cls-metaclass cls) *class-structure-class*)
                   (%get-struct-info (%cls-name cls))
                   (not (get (%cls-name cls) '%defstruct-class)))
          (let ((*register-struct-class-hook* nil))
            (%make-struct-layout (%cls-name cls) (mapcar #'%cls-name (cdr cpl))
                                 (mapcar #'col-mop::slot-definition-name esd-list) nil nil nil
                                 (mapcar #'col-mop::slot-definition-initfunction esd-list)))))))
  ;; Re-finalize any already-finalized subclasses
  (dolist (sub (%cls-subclasses cls))
    (when (%cls-finalized-p sub)
      (col-mop::finalize-inheritance sub)))
  cls)

(defun %clos-class-slot-names (cls)
  (%ensure-finalized cls)
  (let* ((ev (%cls-eslots cls))
         (res nil))
    (dotimes (i (length ev) (nreverse res))
      (push (col-mop::slot-definition-name (svref ev i)) res))))

(defun %register-struct-clos-class (name ancestors slot-names &optional lay)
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
    (setf (get name '%defstruct-class) t)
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
        (let* ((spec (assoc sn (third (%get-struct-info name))))
               (fn (and lay (nth i (svref lay 6))))
               (initargs (mapcar #'car (remove-if-not (lambda (pair) (eq (cdr pair) sn))
                                                      (%cls-initargs super))))
               (dsd (%make-slot-def :direct sn initargs (second spec) fn :instance (third spec) nil nil nil nil))
               (esd (%make-slot-def :effective sn initargs (second spec) fn :instance (third spec) nil nil i nil)))
          (push dsd dslots)
          (%svset eslots i esd)
          (setf (gethash sn smap) i)
          (setq i (+ i 1))))
      (%svset c 4 (nreverse dslots))
      (%svset c 5 eslots)
      (%svset c 6 smap)
      (%svset c 7 (%cls-initargs super))
      (%svset c 3 (%compute-cpl c (list super)))
      (%svset c 13 t))
    (setf (gethash name *clos-classes*) c)
    (%invalidate-call-sites)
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

(defun %class-kind-for-metaclass (metaclass)
  (cond ((eq metaclass *class-structure-class*) :structure-class)
        ((%clos-subclassp metaclass *class-funcallable-standard-class*) :funcallable-standard-class)
        (t :standard-class)))

(defun %ensure-class-ct (name super-names metaclass-name)
  "Compile-time class registration so FIND-CLASS works during COMPILE-FILE."
  (unless (gethash name *clos-classes*)
    (let* ((mc (if metaclass-name
                   (or (gethash metaclass-name *clos-classes*) *class-standard-class*)
                   *class-standard-class*))
           (c (%alloc-class-vec name (%class-kind-for-metaclass mc) mc)))
      (when super-names
        (%svset c 2 (mapcar (lambda (sn)
                              (or (gethash sn *clos-classes*)
                                  (%ensure-forward-referenced-class sn)))
                            super-names)))
      (setf (gethash name *clos-classes*) c)))
  name)

(defun %class-superclasses (names)
  (mapcar (lambda (name)
            (if (%clos-class-p name) name
                (or (find-class name nil) (%ensure-forward-referenced-class name))))
          names))

(defun %slot-accessor-methods (class slot remove-p)
  (let ((name (col-mop::slot-definition-name slot)))
    (flet ((install (gf specs ll fn role)
             (if remove-p
                 (when (fboundp gf)
                   (let ((m (find-method (fdefinition gf) nil specs nil)))
                     (when (and m (eq (%inst-ref m 7) slot)) (remove-method (fdefinition gf) m))))
                 (%add-method gf nil specs fn t ll role slot))))
      (dolist (reader (col-mop::slot-definition-readers slot))
        (install reader (list class) '(object) (lambda (object) (slot-value object name)) :reader))
      (dolist (writer (col-mop::slot-definition-writers slot))
        (install writer (list *class-t* class) '(value object)
                 (lambda (value object) (setf (slot-value object name) value)) :writer)))))

(defun %class-has-instances-p (class)
  (or (svref class 18) (some #'%class-has-instances-p (%cls-subclasses class))))

(defun %initialize-class-options (class args)
  (let* ((mc (%cls-metaclass class))
         (missing *%clos-unbound-slot*)
         (supers (getf args :direct-superclasses missing))
         (slots (getf args :direct-slots missing))
         (defaults (getf args :direct-default-initargs missing))
         (name (getf args :name missing))
         (doc (getf args :documentation missing)))
    (when (and (not (eq supers missing))
               (not (every #'%can-finalize-p supers))
               (%class-has-instances-p class))
      (error "Unresolved superclass for instantiated class ~S" (%cls-name class)))
    (unless (eq name missing)
      (unless (symbolp name) (%type-error name 'symbol))
      (%svset class 1 name))
    (unless (eq doc missing) (setf (gethash class *clos-documentation*) doc))
    (unless (eq supers missing)
      (setq supers (or supers (list (cond ((eq mc *class-structure-class*) *class-structure-object*)
                                         ((%clos-subclassp mc *class-funcallable-standard-class*)
                                          *class-funcallable-standard-object*)
                                         (t *class-standard-object*)))))
      (dolist (super supers)
        (when (or (eq super class) (member class (%cls-cpl super)))
          (error "Circular class precedence for ~S" (%cls-name class)))
        (when (and *%clos-strict-gf*
                   (or (and (eq (%cls-kind super) :built-in-class) (not (eq super *class-t*)))
                       (not (col-mop::validate-superclass class super))))
          (error "Invalid superclass ~S for ~S" (%cls-name super) (%cls-name class))))
      (dolist (old (%cls-supers class))
        (unless (member old supers) (col-mop::remove-direct-subclass old class)))
      (%svset class 2 supers)
      (dolist (super supers) (col-mop::add-direct-subclass super class)))
    (unless (eq defaults missing) (%svset class 16 defaults))
    (unless (eq slots missing)
      (dolist (slot (%cls-dslots class)) (%slot-accessor-methods class slot t))
      (%svset class 4
              (mapcar (lambda (plist)
                        (let ((dsd-class (apply #'col-mop::direct-slot-definition-class class plist)))
                          (apply #'make-instance dsd-class plist)))
                      slots))
      (dolist (slot (%cls-dslots class)) (%slot-accessor-methods class slot nil)))))

(defun %literal-slot-initializer (value)
  (or (gethash value *literal-slot-initializers*)
      (setf (gethash value *literal-slot-initializers*) (lambda () value))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %class-initfunction-form (form)
    (if (or (integerp form) (characterp form) (keywordp form) (member form '(t nil)))
        `(%literal-slot-initializer ',form)
        `(lambda () ,form))))

(defmacro defclass (name superclasses slot-specs &rest options)
  (unless (and (symbolp name) (not (null name)))
    (error 'simple-program-error
           :format-control "DEFCLASS: invalid class name ~S"
           :format-arguments (list name)))
  (when (get name '%declaration-name) (error "~S names a declaration" name))
  (unless (listp superclasses)
    (error 'simple-program-error
           :format-control "DEFCLASS ~S: superclasses must be a list, got ~S"
           :format-arguments (list name superclasses)))
  (let ((parsed-slots nil)
        (seen-slots nil)
        (struct-slots nil)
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
                  (push `(list ',ik ',(cadr p) ,(%class-initfunction-form (cadr p))) default-initargs))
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
          ((member ok '(:name :direct-superclasses :direct-slots :direct-default-initargs))
           (error 'simple-program-error :format-control "Invalid DEFCLASS option ~S"
                  :format-arguments (list ok)))
          (t
           (push `',ok extra-opts)
           (push `',(cdr opt) extra-opts)))))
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
                 ((:name :readers :writers :initargs :initfunction)
                  (error 'simple-program-error :format-control "Invalid slot option ~S"
                         :format-arguments (list k)))
                 (otherwise
                  (when (member metaclass-opt '(nil standard-class))
                    (error 'simple-program-error :format-control "Unknown slot option ~S" :format-arguments (list k)))
                  (let ((cell (assoc k extra-slot-opts :test #'eq)))
                    (if cell
                        (rplacd cell (cons v (cdr cell)))
                        (push (list k v) extra-slot-opts))))))
             (setq p (cddr p))
             (go olp)
           odn))
        (when (eq metaclass-opt 'structure-class)
          (push (list sname initform stype nil (not has-initform)) struct-slots))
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
                       :initfunction ,(when has-initform
                                        (%class-initfunction-form initform))
                       :allocation ',allocation
                       :type ',stype
                       :readers ',readers
                       :writers ',writers
                       :documentation ,doc
                       ,@(nreverse extra-slot-forms))
                parsed-slots))))
    (when (eq metaclass-opt 'structure-class)
      (let* ((parent (first superclasses))
             (inherited (third (%get-struct-info parent)))
             (own (nreverse struct-slots)))
        (when (or (cdr superclasses)
                  (and parent (not (eq parent 'structure-object)) (null (%get-struct-info parent))))
          (error "Invalid structure superclasses ~S" superclasses))
        (setq struct-slots
              (append (mapcar (lambda (slot)
                                (let ((override (assoc (car slot) own)))
                                  (if (and override (not (fifth override))) override slot)))
                              inherited)
                      (remove-if (lambda (slot) (assoc (car slot) inherited)) own)))
        (%record-struct-info name parent struct-slots)))
    `(progn
       ,@(when (eq metaclass-opt 'structure-class)
           `((eval-when (:compile-toplevel :load-toplevel :execute)
               (%record-struct-info ',name ',(first superclasses) ',struct-slots))))
       (eval-when (:compile-toplevel)
         (when (fboundp '%ensure-class-ct)
           (%ensure-class-ct ',name ',superclasses ',metaclass-opt)))
       (col-mop::ensure-class ',name :direct-superclasses ',superclasses
                              :direct-slots (list ,@(nreverse parsed-slots))
                              :direct-default-initargs (list ,@(nreverse default-initargs))
                              ,@(when metaclass-opt `(:metaclass ',metaclass-opt))
                              ,@(when (assoc :documentation options)
                                  `(:documentation ,(second (assoc :documentation options))))
                              ,@(nreverse extra-opts))
       (locally (declare (notinline find-class)) (find-class ',name)))))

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

(defun %ensure-instance-up-to-date (inst object)
  (let* ((cls (%inst-layout inst))
         (slots (%cls-eslots cls))
         (previous (%inst-ref inst 1))
         (values (%inst-ref inst 0)))
    (unless (eq previous slots)
      (let* ((indices (%cls-slot-map cls))
             (new (make-array (hash-table-count indices) :initial-element *%clos-unbound-slot*))
             (added nil) (discarded nil) (plist nil))
        (maphash (lambda (name index) (declare (ignore index)) (push name added)) indices)
        (dotimes (i (length previous))
          (let* ((old (svref previous i))
                 (name (col-mop::slot-definition-name old))
                 (location (col-mop::slot-definition-location old))
                 (value (if (consp location) (car location) (svref values location)))
                 (index (gethash name indices)))
            (cond (index
                   (setq added (remove name added))
                   (%svset new index value))
                  ((integerp location)
                   (push name discarded)
                   (unless (eq value *%clos-unbound-slot*)
                     (setq plist (list* name value plist)))))))
        (%inst-set inst 0 new)
        (%inst-set inst 1 slots)
        (update-instance-for-redefined-class object added discarded plist)))
    (%inst-ref inst 0)))

(defun col-mop::standard-instance-access (inst location)
  (let* ((real (or (%unwrap-clos-instance inst) inst))
         (svec (%ensure-instance-up-to-date real inst)))
    (if (consp location)
        (car location)
        (svref svec location))))

(defun (setf col-mop::standard-instance-access) (new-val inst location)
  (let* ((real (or (%unwrap-clos-instance inst) inst))
         (svec (%ensure-instance-up-to-date real inst)))
    (if (consp location)
        (rplaca location new-val)
        (%svset svec location new-val))
    new-val))

(defun col-mop::funcallable-standard-instance-access (inst location)
  (col-mop::standard-instance-access inst location))

(defun (setf col-mop::funcallable-standard-instance-access) (new-val inst location)
  (setf (col-mop::standard-instance-access inst location) new-val))

(defmacro %current-instance-layout-p (object class slots)
  `(and (%instancep ,object) (eq (%inst-layout ,object) ,class)
        (eq (%inst-ref ,object 1) ,slots) (eq (%svref ,class 5) ,slots)))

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
                 (return-from %raw-slot-value (values (slot-unbound mc inst slot-name)))
                 (return-from %raw-slot-value v)))))
       (%ensure-finalized mc)
       (if (gethash slot-name (%cls-slot-map mc))
           (values (slot-unbound mc inst slot-name))
           (values (slot-missing mc inst slot-name 'slot-value)))))
    ;; Standard/funcallable instance or struct instance
    (t
     (let ((real (%unwrap-clos-instance inst)))
       (unless real
         (error "SLOT-VALUE: ~S is not a CLOS or structure instance" inst))
       (let ((lay (%inst-layout real)))
         (cond
           ((%clos-class-p lay)
            (%ensure-instance-up-to-date real inst)
            (let ((idx (gethash slot-name (%cls-slot-map lay))))
              (cond
                (idx
                 (let* ((svec (%inst-ref real 0))
                        (val (svref svec idx)))
                   (if (eq val *%clos-unbound-slot*)
                       (values (slot-unbound lay inst slot-name))
                       val)))
                (t
                 (let ((cell (gethash slot-name (%cls-class-slots lay))))
                   (if cell
                       (let ((val (car cell)))
                         (if (eq val *%clos-unbound-slot*)
                             (values (slot-unbound lay inst slot-name))
                             val))
                       (values (slot-missing lay inst slot-name 'slot-value))))))))
           ((simple-vector-p lay)
            ;; Struct instance
            (let ((pos (position slot-name (svref lay 2) :test #'eq)))
              (if pos
                  (let ((value (%inst-ref real pos)))
                    (if (eq value *%clos-unbound-slot*) (slot-unbound (class-of inst) inst slot-name) value))
                  (error "SLOT-VALUE: slot ~S missing from struct ~S" slot-name inst))))
           (t (error "SLOT-VALUE: invalid instance ~S" inst))))))))

(defun %raw-set-slot-value (new-val inst slot-name)
  (cond
    ((%clos-class-p inst)
     (unless (slot-exists-p inst slot-name)
       (slot-missing (class-of inst) inst slot-name 'setf new-val)
       (return-from %raw-set-slot-value new-val))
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
            (%ensure-instance-up-to-date real inst)
            (let ((idx (gethash slot-name (%cls-slot-map lay))))
              (cond
                (idx
                 (let ((svec (%inst-ref real 0)))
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
     (unless (slot-exists-p inst slot-name)
       (return-from %raw-slot-boundp (values (slot-missing (class-of inst) inst slot-name 'slot-boundp))))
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
            (%ensure-instance-up-to-date real inst)
            (let ((idx (gethash slot-name (%cls-slot-map lay))))
              (cond
                (idx (not (eq (svref (%inst-ref real 0) idx) *%clos-unbound-slot*)))
                (t
                 (let ((cell (gethash slot-name (%cls-class-slots lay))))
                   (if cell
                       (not (eq (car cell) *%clos-unbound-slot*))
                       (not (null (slot-missing lay inst slot-name 'slot-boundp)))))))))
           ((simple-vector-p lay)
            (let ((pos (position slot-name (svref lay 2) :test #'eq)))
              (and pos (not (eq (%inst-ref real pos) *%clos-unbound-slot*)))))
           (t nil)))))))

(defun %raw-slot-makunbound (inst slot-name)
  (cond
    ((%clos-class-p inst)
     (unless (slot-exists-p inst slot-name)
       (slot-missing (class-of inst) inst slot-name 'slot-makunbound)
       (return-from %raw-slot-makunbound inst))
     (let ((ms (%cls-meta-slots inst)))
       (when ms (setf (gethash slot-name ms) *%clos-unbound-slot*)))
     inst)
    (t
     (let ((real (%unwrap-clos-instance inst)))
       (unless real
         (error "SLOT-MAKUNBOUND: ~S is not a CLOS instance" inst))
       (let ((lay (%inst-layout real)))
         (if (%clos-class-p lay)
             (let ((svec (%ensure-instance-up-to-date real inst))
                   (idx (gethash slot-name (%cls-slot-map lay))))
               (cond
                 (idx
                  (%svset svec idx *%clos-unbound-slot*)
                  inst)
                 (t
                  (let ((cell (gethash slot-name (%cls-class-slots lay))))
                    (if cell
                        (progn (rplaca cell *%clos-unbound-slot*) inst)
                        (progn (slot-missing lay inst slot-name 'slot-makunbound) inst))))))
             (error "SLOT-MAKUNBOUND: ~S is not a CLOS instance" inst)))))))

(defun %missing-slot-entry (cls layout obj name operation)
  (let* ((fn #'slot-missing) (gf (%gf-desc-of fn))
         (generation *clos-dispatch-generation*)
         (args (list cls obj name operation)))
    (when (and gf (not (%svref gf 7)) (or (null (%svref gf 6)) (null (%svref (%svref gf 6) 1)))
               (%standard-discriminator-p gf) (equal (%svref gf 13) '(standard)))
      (let ((methods (%compute-applicable-methods-internal gf args (mapcar #'class-of args))))
        (when (and methods
                   (every (lambda (m) (and (null (%inst-ref m 2)) (functionp (%inst-ref m 9)))) methods))
          (let ((emf (%fast-method-chain methods nil)))
            (when (eq generation *clos-dispatch-generation*)
              ;; Missing entries always pass through the generation check on lookup.
              (vector cls :missing layout generation fn emf))))))))

(defun %refresh-slot-site (cls name site &optional inline-structure object (operation 'slot-value))
  (unless (%clos-class-p cls)
    (return-from %refresh-slot-site
      (when (and inline-structure (simple-vector-p cls)
                 (or (= (%hdr-data cls) 7)
                     (and (> (%hdr-data cls) 7) (eq (%svref cls 7) :%structure-lineage))))
        (let ((index (position name (%svref cls 2) :test #'eq)))
          (when index
            ;; Negative locations refer to inline structure storage.
            (setf (car site) (vector cls (%svref cls 5) (lognot index))))))))
  (let* ((table (cdr site)) (bucket (%fixnum-logand (%cls-id cls) 31))
         (first (car site))
         (entry (if (and first (eq (%svref first 0) cls)) first (and table (%svref table bucket))))
         (layout (%cls-eslots cls)))
    (when (and entry (eq (%svref entry 0) cls)
               (or (eq (%svref entry 1) layout)
                   (and (eq (%svref entry 1) :missing) (eq (%svref entry 2) layout)
                        (eq (%svref entry 3) *clos-dispatch-generation*) (eq (%svref entry 4) #'slot-missing))))
      (return-from %refresh-slot-site entry))
    (let ((idx (gethash name (%cls-slot-map cls))))
      (setq entry (cond (idx (vector cls layout idx))
                        ((and object (not (gethash name (%cls-class-slots cls))))
                         (%missing-slot-entry cls layout object name operation))))
      (when entry
        (if (or (null (car site)) (eq (%svref (car site) 0) cls))
            (setf (car site) entry)
            (progn
              (unless table (setq table (make-array 32 :initial-element nil)) (setf (cdr site) table))
              (%svset table bucket entry)))
        entry))))

(defmacro %cached-slot-access (instance name site operation &optional new-value)
  (let ((obj (gensym)) (entry (gensym)) (cache (gensym)) (value (gensym))
        (cls (gensym)) (layout (gensym)) (done (gensym)) (index (gensym)))
    (labels ((missing ()
               (if (eq operation :write)
                   `(progn (funcall (%svref ,entry 5) ,cls ,obj ,name 'setf ,value) ,value)
                   `(values (funcall (%svref ,entry 5) ,cls ,obj ,name 'slot-value))))
             (access (struct)
               (let* ((slots (if struct obj `(%inst-ref ,obj 0)))
                      (offset (if struct `(%fixnum-logxor ,index -1) index))
                      (read `(,(if struct '%inst-ref '%svref) ,slots ,offset))
                      (write (if struct '%inst-set '%svset)))
                 (ecase operation
                   (:write `(,write ,slots ,offset ,value))
                   (:makunbound `(progn (,write ,slots ,offset *%clos-unbound-slot*) ,obj))
                   (:exists t)
                   (:boundp `(not (eq ,read *%clos-unbound-slot*)))
                   (:read `(let ((,value ,read))
                             (if (eq ,value *%clos-unbound-slot*)
                                 (values (slot-unbound ,(if struct `(class-of ,obj) cls) ,obj ,name))
                                 ,value)))))))
      `(let* ((,obj ,instance) (,cache ,site)
              ,@(when (eq operation :write) `((,value ,new-value))))
         (block ,done
           (when (and (%instancep ,obj) (not *%clos-custom-svuc-p*))
             (let ((,cls (%inst-layout ,obj)) (,entry (car ,cache)))
               (unless (and ,entry (eq ,cls (%svref ,entry 0))
                            (eq (%svref ,cls 5) (%svref ,entry 1)))
                 ,@(when (member operation '(:read :write))
                     `((when (and ,entry (not (eq ,cls (%svref ,entry 0))) (cdr ,cache)
                                  (%instance-class-layout-p ,cls))
                         (setq ,entry (%svref (cdr ,cache) (%fixnum-logand (%cls-id ,cls) 31))))
                       (when (and ,entry (eq ,cls (%svref ,entry 0))
                                  (eq (%svref ,entry 1) :missing)
                                  (eq (%svref ,cls 5) (%svref ,entry 2))
                                  (eq (%inst-ref ,obj 1) (%svref ,entry 2))
                                  (eq (%svref ,entry 3) *clos-dispatch-generation*)
                                  (eq (%svref ,entry 4) #'slot-missing))
                         (return-from ,done ,(missing)))))
                 (setq ,entry (%refresh-slot-site ,cls ,name ,cache t
                                                  ,(when (member operation '(:read :write)) obj)
                                                  ',(if (eq operation :write) 'setf 'slot-value)))
                 ,@(when (member operation '(:read :write))
                     `((when (and ,entry (eq (%svref ,entry 1) :missing))
                         (when (eq (%inst-ref ,obj 1) (%svref ,entry 2))
                           (return-from ,done ,(missing)))
                         (setq ,entry nil)))))
               (when ,entry
                 (let ((,layout (%svref ,entry 1)) (,index (%svref ,entry 2)))
                   (cond ((minusp (the fixnum ,index))
                          ,@(unless (eq operation :makunbound) `((return-from ,done ,(access t)))))
                         ((eq (%inst-ref ,obj 1) ,layout)
                          (return-from ,done ,(access nil))))))))
           (locally (declare (notinline slot-value slot-boundp slot-exists-p slot-makunbound))
             ,(ecase operation
                (:write `(funcall #'(setf slot-value) ,value ,obj ,name))
                (:exists `(slot-exists-p ,obj ,name))
                (:boundp `(slot-boundp ,obj ,name))
                (:makunbound `(slot-makunbound ,obj ,name))
                (:read `(slot-value ,obj ,name)))))))))

(defun slot-value (inst slot-name)
  (if *%clos-custom-svuc-p*
      (let* ((cls (class-of inst))
             (slotd (%find-effective-slotd cls slot-name)))
        (if slotd
            (col-mop::slot-value-using-class cls inst slotd)
            (values (slot-missing cls inst slot-name 'slot-value))))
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
            (not (null (slot-missing cls inst slot-name 'slot-boundp)))))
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

(defun %allocate-method (class slots)
  ;; Slots 0 and 1 have the standard instance layout. The remaining
  ;; slots hold qualifiers, specializers, dispatch function, lambda list,
  ;; generic function, slot access metadata, AMOP function, fast entry factory,
  ;; a singleton list for a constant result, and a positional keyword entry.
  (let ((method (%alloc-instance class 12)))
    (%inst-set method 0 (or slots #()))
    (%inst-set method 1 (%cls-eslots class))
    method))

(defun %default-allocate-instance (class)
  (let ((cls (if (symbolp class) (find-class class) class)))
    (%ensure-finalized cls)
    (when (eq (%cls-kind cls) :structure-class)
      (let ((layout (gethash (%cls-name cls) *struct-layouts*)))
        (when layout
          (let* ((n (length (svref layout 2)))
                 (instance (%alloc-instance layout n)))
            (dotimes (i n) (%inst-set instance i *%clos-unbound-slot*))
            (return-from %default-allocate-instance instance)))))
    (let* ((nslots (hash-table-count (%cls-slot-map cls)))
           (svec (%alloc-vec 8 nslots 8))
           (inst (if (%clos-subclassp cls *class-method*)
                     (%allocate-method cls svec)
                     (%alloc-instance cls 2))))
      (dotimes (i nslots)
        (%svset svec i *%clos-unbound-slot*))
      (%inst-set inst 0 svec)
      (%inst-set inst 1 (%cls-eslots cls))
      (%svset cls 18 t)
      (when (%clos-subclassp cls *class-class*)
        (return-from %default-allocate-instance
          (%alloc-class-vec nil (%class-kind-for-metaclass cls) cls)))
      (if (eq (%cls-kind cls) :funcallable-standard-class)
          (let* ((fn-cell (cons (lambda (&rest args)
                                  (declare (ignore args))
                                  (error "Funcallable instance ~S has no function set" cls))
                                nil))
                 (closure
                   (lambda (&optional (a nil ap) (b nil bp) (c nil cp) &rest more)
                     (flet ((invoke ()
                              (cond (more (apply (car fn-cell) a b c more))
                                    (cp (funcall (car fn-cell) a b c))
                                    (bp (funcall (car fn-cell) a b))
                                    (ap (funcall (car fn-cell) a))
                                    (t (funcall (car fn-cell))))))
                       (if *%clos-next-methods*
                           (let ((*%clos-next-methods* nil)) (invoke))
                           (invoke))))))
            (setf (gethash closure *clos-funcallable-instances*) (list inst fn-cell))
            closure)
          inst))))

(defun col-mop::set-funcallable-instance-function (fso fn)
  (let ((entry (gethash fso *clos-funcallable-instances*)))
    (unless entry
      (error "SET-FUNCALLABLE-INSTANCE-FUNCTION: ~S is not a funcallable-standard-object" fso))
    (rplaca (second entry) fn)
    (when *clos-standard-init-methods*
      (let ((d (gethash fso *clos-gf-by-fn*)))
        (when d
          (let ((name (svref d 0)))
            (when (assoc d *clos-dispatch-protocols*) (%invalidate-all-gf-caches))
            (when (member name '(make-instance allocate-instance initialize-instance shared-initialize))
              (%invalidate-constructors))
            (when (member name '(col-mop::slot-value-using-class (setf col-mop::slot-value-using-class)
                                 col-mop::slot-boundp-using-class col-mop::slot-makunbound-using-class)
                          :test #'equal)
              (setq *%clos-custom-svuc-p* t))))))
    (%invalidate-call-sites)
    fso))

(defun %default-shared-initialize (inst slot-names initargs)
  (when (oddp (length initargs)) (%key-odd-error 'shared-initialize))
  (do ((p initargs (cddr p))) ((null p))
    (unless (symbolp (car p)) (%key-unknown-error 'shared-initialize (car p))))
  (let ((cls (class-of inst)))
    (%ensure-finalized cls)
    (let* ((eslots (%cls-eslots cls))
           (imap (%cls-initargs cls))
           (nslots (length eslots))
           (filled nil)
           (table (when (> nslots 16) (make-hash-table :test 'eq))))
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
                   (unless (if table (gethash sname table) (member sname filled))
                     (setf (slot-value inst sname) v)
                     (if table (setf (gethash sname table) t) (push sname filled)))))))
           (setq p (cddr p))
           (go ilp)
         idn))
      ;; 2. Apply initforms for requested still-unbound slots
      (when (null slot-names) (return-from %default-shared-initialize inst))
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

(defun %slot-initargs-valid-p (class args)
  (let ((initargs (%cls-initargs class)))
    (do ((p args (cddr p))) ((null p) t)
      (unless (and (cdr p) (assoc (car p) initargs)) (return nil)))))

(defun %check-protocol-initargs (class args protocols)
  (when (oddp (length args)) (%key-odd-error (%cls-name class)))
  (unless (getf args :allow-other-keys)
    (let ((allowed (mapcar #'car (%cls-initargs class))))
      (dolist (protocol protocols)
        (dolist (m (compute-applicable-methods (car protocol) (cdr protocol)))
          (multiple-value-bind (keys aok) (%method-keywords m)
            (when aok (return-from %check-protocol-initargs nil))
            (setq allowed (union keys allowed)))))
      (%check-keyword-arguments args allowed (%cls-name class)))))

(defmacro %check-initargs (class args protocols)
  (let ((cls (gensym)) (plist (gensym)))
    `(let ((,cls ,class) (,plist ,args))
       (when (and *%clos-protocol-ready* ,plist (not (%slot-initargs-valid-p ,cls ,plist)))
         (%check-protocol-initargs ,cls ,plist ,protocols)))))

(defun %standard-init-methods-p (protocol args classes)
  (let* ((gf (car protocol)) (d (%gf-desc-of gf)))
    (and (not (svref d 7))
         (eq (car (svref d 13)) 'standard)
         (%standard-discriminator-p d)
         (let ((methods (%compute-applicable-methods-internal d args classes)))
           (and methods (every (lambda (m) (member m (cdr protocol))) methods))))))

(defun %standard-init-protocol-p (class)
  ;; No existing object is EQL to the fresh instance returned by the
  ;; standard allocator. NIL stands in for that instance in the class walk.
  (destructuring-bind (allocate initialize shared) *clos-standard-init-methods*
    (and (%standard-init-methods-p allocate (list class) (list (%cls-metaclass class)))
         (%standard-init-methods-p initialize '(nil) (list class))
         (%standard-init-methods-p shared '(nil t) (list class (class-of t))))))

(defun %compute-constructor-plan (cls initargs &optional constant-initforms)
  ;; An unsupplied slot's initfunction can run Lisp and change the layout.
  (when (and (eq (%cls-kind cls) :standard-class) (eq (%cls-metaclass cls) *class-standard-class*)
             (not (%clos-subclassp cls *class-method*))
             (not (%clos-subclassp cls *class-class*))
             (not (%clos-subclassp cls *class-generic-function*))
             (%standard-init-protocol-p cls))
    (let* ((slots (%cls-eslots cls)) (n (length slots))
           (seen nil) (keys nil) (writes nil) (defaults nil))
      (do ((p initargs (cddr p))) ((null p))
        (unless (and (cdr p) (symbolp (car p))) (return-from %compute-constructor-plan nil))
        (let ((indices nil) (known nil))
          (dotimes (i n)
            (let ((sd (svref slots i)))
              (unless (%slot-def-p sd) (return-from %compute-constructor-plan nil))
              (when (member (car p) (svref sd 3))
                (setq known t)
                (unless (member i seen)
                  (push i seen)
                  (push i indices)))))
          (unless known (return-from %compute-constructor-plan nil))
          (push (car p) keys)
          (push indices writes)))
      (dotimes (i n)
        (let ((sd (svref slots i)))
          (unless (and (%slot-def-p sd) (eql (svref sd 10) i))
            (return-from %compute-constructor-plan nil))
          (when (and (not (member i seen)) (svref sd 5))
            (unless constant-initforms (return-from %compute-constructor-plan nil))
            (let ((value (svref sd 4)))
              (unless (eq (svref sd 5) (gethash value *literal-slot-initializers*))
                (return-from %compute-constructor-plan nil))
              (push (cons i value) defaults)))))
      (list slots (nreverse keys) (nreverse writes) defaults))))

(defun %constructor-key-match-p (keys args)
  (do ((k keys (cdr k)) (p args (cddr p)))
      ((null k) (null p))
    (unless (and (cdr p) (eq (car k) (car p))) (return nil))))

(defun %try-standard-constructor (cls initargs)
  (let ((plan (gethash cls *clos-constructor-plans*)))
    (unless (and plan (eq (car plan) (%cls-eslots cls))
                 (%constructor-key-match-p (second plan) initargs))
      (setq plan (%compute-constructor-plan cls initargs))
      (unless plan
        (setq plan (list (%cls-eslots cls) (loop for k in initargs by #'cddr collect k) :generic)))
      (setf (gethash cls *clos-constructor-plans*) plan))
    (when (eq (third plan) :generic) (return-from %try-standard-constructor nil))
    (let* ((layout (car plan)) (n (length layout))
           (slots (%alloc-vec 8 n 8))
           (inst (%alloc-instance cls 2)))
      (dotimes (i n) (%svset slots i *%clos-unbound-slot*))
      (do ((ops (third plan) (cdr ops)) (p initargs (cddr p))) ((null ops))
        (dolist (i (car ops)) (%svset slots i (cadr p))))
      (%inst-set inst 0 slots)
      (%inst-set inst 1 layout)
      (%svset cls 18 t)
      inst)))

(defun %literal-constructor (site name keys &optional conditionp)
  ;; Each supplied key writes one distinct instance slot.
  (let ((entry (car site)) (generation *clos-constructor-generation*))
    (unless (and entry (eql (%svref entry 0) generation)
                 (eq (%svref entry 2) (%cls-eslots (%svref entry 1))))
      (let ((class (find-class name nil)))
        (unless (and class (%cls-finalized-p class)) (return-from %literal-constructor nil))
        (let* ((slots (%cls-eslots class))
               (plan (and (or (not conditionp) (%clos-subclassp class (find-class 'condition)))
                          (null (%cls-def-inits class))
                          (%standard-init-methods-p *clos-standard-make-methods*
                                                    (list name) (list (class-of name)))
                          (%standard-init-methods-p *clos-standard-make-methods*
                                                    (list class) (list (%cls-metaclass class)))
                          (%compute-constructor-plan class
                            (loop for k in keys append (list k nil)) conditionp)))
               (indices (when (and plan (every (lambda (ops) (and ops (null (cdr ops)))) (third plan)))
                          (coerce (mapcar #'car (third plan)) 'simple-vector))))
          (unless (and (eq generation *clos-constructor-generation*) (eq slots (%cls-eslots class)))
            (return-from %literal-constructor nil))
          (setq entry (vector generation class slots indices (fourth plan)))
          (setf (car site) entry))))
    (when (and (not *%clos-custom-svuc-p*) (%svref entry 3)) entry)))

(defun %compile-slot-constructor (name class keys)
  (unless (and class (%cls-finalized-p class)
               (eq (%cls-metaclass class) *class-standard-class*)
               (not (%clos-subclassp class *class-method*))
               (not (%clos-subclassp class *class-class*))
               (not (%clos-subclassp class *class-generic-function*))
               (or (eq name class)
                   (%standard-init-methods-p *clos-standard-make-methods* (list name) (list (class-of name))))
               (%standard-init-methods-p *clos-standard-make-methods* (list class) (list (%cls-metaclass class)))
               (%standard-init-methods-p (first *clos-standard-init-methods*) (list class) (list (%cls-metaclass class))))
    (return-from %compile-slot-constructor nil))
  (let* ((missing (remove-if (lambda (d) (member (first d) keys)) (%cls-def-inits class)))
         (supplied (loop for k in keys collect (gensym)))
         (keys (append keys (mapcar #'first missing)))
         (protocol (second *clos-standard-init-methods*))
         (desc (%gf-desc-of (car protocol)))
         (layout (%cls-eslots class))
         (args (append supplied (loop for d in missing collect (gensym))))
         (defaults (loop for d in missing for a in (nthcdr (length supplied) args) collect `(,a ',(second d))))
         (n (hash-table-count (%cls-slot-map class)))
         (obj (gensym)) (slots (gensym)) (actual (gensym)) (originalp (gensym)) (i (gensym))
         (writes nil) (shared nil) (shared-afters nil) (afters nil) (befores nil) (arounds nil)
         (deferred nil)
         (dynamic-defaults
           (loop for i below (length layout) for sd = (svref layout i)
                 thereis (and (%slot-def-p sd) (svref sd 5)
                              (not (eq (svref sd 5) (gethash (svref sd 4) *literal-slot-initializers*))))))
         (plist (loop for k in keys for a in args append (list k a))))
    (unless (every (lambda (d) (eq (third d) (gethash (second d) *literal-slot-initializers*))) missing)
      (return-from %compile-slot-constructor nil))
    (let* ((shared-protocol (third *clos-standard-init-methods*))
           (d (%gf-desc-of (car shared-protocol))) (standard nil))
      (unless (and (not (%svref d 7)) (%standard-discriminator-p d)
                   (null (%svref d 6)) (equal (%svref d 13) '(standard)))
        (return-from %compile-slot-constructor nil))
      (dolist (m (%compute-applicable-methods-internal d '(nil t) (list class (class-of t))))
        (cond ((member m (cdr shared-protocol)) (setq standard t))
              ((equal (%inst-ref m 2) '(:before)) (push m befores))
              ((equal (%inst-ref m 2) '(:after)) (push m shared-afters))
              (t (return-from %compile-slot-constructor nil))))
      (unless standard (return-from %compile-slot-constructor nil)))
    (unless (and (not (svref desc 7)) (%standard-discriminator-p desc)
                 (null (svref desc 6)) (equal (svref desc 13) '(standard)))
      (return-from %compile-slot-constructor nil))
    (let ((primary nil))
      (dolist (m (%compute-applicable-methods-internal desc '(nil) (list class)))
        (cond ((member m (cdr protocol)) (setq primary t))
              ((equal (%inst-ref m 2) '(:after)) (push m afters))
              ((and (equal (%inst-ref m 2) '(:around)) (consp (%inst-ref m 9))) (push m arounds))
              (t (return-from %compile-slot-constructor nil))))
      (unless primary (return-from %compile-slot-constructor nil)))
    (dotimes (i (length layout))
      (let* ((sd (svref layout i)))
        (unless (%slot-def-p sd) (return-from %compile-slot-constructor nil))
        (let* ((location (svref sd 10))
               (fn (svref sd 5))
               (value (svref sd 4))
               (arg (position-if (lambda (k) (member k (svref sd 3))) keys)))
          (when (and fn (not arg) (or befores arounds dynamic-defaults))
            (push `(unless (slot-boundp ,obj ',(svref sd 2))
                     (setf (slot-value ,obj ',(svref sd 2)) (funcall ',fn))) deferred)
            (setq fn nil))
          (if (consp location)
              (cond (arg (return-from %compile-slot-constructor nil))
                    (fn (push `(when (eq (car ',location) *%clos-unbound-slot*)
                                 (rplaca ',location ',value)) shared)))
              (when (or (not (or befores arounds)) arg fn)
                (push `(%svset ,slots ,location ,(cond (arg (nth arg args)) (fn `',value)
                                                      (t '*%clos-unbound-slot*))) writes))))))
    (unless (every (lambda (k) (assoc k (%cls-initargs class))) keys)
      (return-from %compile-slot-constructor nil))
    (when arounds
      (when (or befores shared-afters afters) (return-from %compile-slot-constructor nil))
      (let* ((primary
               (eval `(lambda (,obj ,actual ,originalp)
                        (if (and (eq *clos-dispatch-generation* ',*clos-dispatch-generation*)
                                 (%instancep ,obj) (eq (%inst-layout ,obj) ',class)
                                 (eq (%inst-ref ,obj 1) ',layout) (not *%clos-custom-svuc-p*)
                                 (or ,originalp (%constructor-key-match-p ',keys ,actual)))
                            (let ((,slots (%inst-ref ,obj 0))
                                  ,@(loop for a in args for i from 1 by 2 collect `(,a (nth ,i ,actual))))
                              ,@(nreverse writes) ,@(nreverse shared) ,@(nreverse deferred) ,obj)
                            (apply #'shared-initialize ,obj t ,actual)))))
             (initialize (dolist (m arounds primary)
                           (setq primary (funcall (cdr (%inst-ref m 9)) m primary)))))
        (return-from %compile-slot-constructor
          (eval `(lambda ,supplied
                   (let (,@defaults (,slots (%alloc-vec 8 ,n 8)) (,obj (%alloc-instance ',class 2)))
                     ,@(loop for i below n collect `(%svset ,slots ,i *%clos-unbound-slot*))
                     (%inst-set ,obj 0 ,slots)
                     (%inst-set ,obj 1 ',layout)
                     (%svset ',class 18 t)
                     (funcall ',initialize ,obj (list ,@plist) t)
                     ,obj))))))
    (eval `(lambda ,supplied
             (let (,@defaults (,slots (%alloc-vec 8 ,n 8)) (,obj (%alloc-instance ',class 2)))
               ,@(when befores `((dotimes (,i ,n) (%svset ,slots ,i *%clos-unbound-slot*))))
               (%inst-set ,obj 0 ,slots)
               (%inst-set ,obj 1 ',layout)
               (%svset ',class 18 t)
               ,@(loop for m in (reverse befores)
                       collect `(funcall ',(%inst-ref m 8) (list ,obj t ,@plist) nil))
               ,(let ((initialize `(progn ,@(nreverse writes) ,@(nreverse shared) ,@(nreverse deferred))))
                  (if befores
                      `(if (and (eq (%inst-layout ,obj) ',class) (eq (%svref ',class 5) ',layout)
                                (eq (%inst-ref ,obj 0) ,slots) (not *%clos-custom-svuc-p*))
                           ,initialize
                           (%default-shared-initialize ,obj t (list ,@plist)))
                      initialize))
               ,@(loop for m in shared-afters
                       collect `(funcall ',(%inst-ref m 8) (list ,obj t ,@plist) nil))
               ,@(loop for m in afters for factory = (%inst-ref m 9)
                       collect (if (functionp factory)
                                   `(funcall ',(funcall factory m nil) ,obj ,@plist)
                                   `(funcall ',(%inst-ref m 8) (list ,obj ,@plist) nil)))
               ,obj)))))

(defun %warm-slot-constructor (entry name keys)
  (let* ((class (cond ((symbolp name) (find-class name nil)) ((%clos-class-p name) name)))
         (fn (and class (not *%clos-custom-svuc-p*) (%compile-slot-constructor name class keys))))
    (when (eq (%svref entry 0) *clos-dispatch-generation*)
      (%svset entry 2 fn)
      entry)))

(defun %fill-constructor-site (site index name keys)
  (let* ((generation *clos-dispatch-generation*) (prior (%svref site index))
         (collision (and prior (eq (%svref prior 0) generation)))
         (overflow (%svref site 32)))
    (when collision
      (unless (eq (car overflow) generation)
        (setq overflow (cons generation nil))
        (%svset site 32 overflow))
      (let ((hit (assoc name (cdr overflow))))
        (when hit
          (return-from %fill-constructor-site
            (if (eq (%svref (cdr hit) 2) :cold) (%warm-slot-constructor (cdr hit) name keys) (cdr hit)))))
      (when (>= (length (cdr overflow)) 16) (return-from %fill-constructor-site nil)))
    (let ((entry (vector generation name :cold)))
      (if collision (push (cons name entry) (cdr overflow)) (%svset site index entry))
      nil)))

(defmacro %planned-construction (class &rest plist)
  (let ((name (gensym)) (site (gensym)) (entry (gensym)) (idx (gensym))
        (keys (loop for p on plist by #'cddr collect (car p)))
        (vars (loop for p on plist by #'cddr collect (gensym))))
    `(let* ((,name ,class)
            ,@(loop for p on plist by #'cddr for v in vars collect (list v (second p)))
            (,site (load-time-value (make-array 33 :initial-element nil)))
            (,idx (%ht-eq-index ,name 31))
            (,entry (%svref ,site ,idx)))
       (if (and ,entry (eq (%svref ,entry 0) *clos-dispatch-generation*) (eq (%svref ,entry 1) ,name))
           (when (eq (%svref ,entry 2) :cold)
             (setq ,entry (%warm-slot-constructor ,entry ,name ',keys)))
           (setq ,entry (%fill-constructor-site ,site ,idx ,name ',keys)))
       (if (and ,entry (%svref ,entry 2) (not *%clos-custom-svuc-p*))
           (funcall (%svref ,entry 2) ,@vars)
           (locally (declare (notinline make-instance))
             (make-instance ,name ,@(loop for k in keys for v in vars append (list k v))))))))

(defun %expand-literal-constructor (form env &optional condition-op condition-call)
  (declare (ignore env))
  (let ((class (second form)) (plist (cddr form)))
    (if (and (eq (car form) 'make-instance) (consp class) (eq (car class) 'quote)
             (symbolp (second class)) (evenp (length plist))
             (loop for p on plist by #'cddr always (keywordp (car p))))
        (let ((vars (loop for p on plist by #'cddr collect (gensym "VALUE")))
              (keys (loop for p on plist by #'cddr collect (car p)))
              (plan (gensym "PLAN")) (site (gensym "SITE")) (slots (gensym "SLOTS"))
              (inst (gensym "INSTANCE")) (cls (gensym "CLASS")))
          `(let* (,@(loop for v in vars for p on plist by #'cddr collect (list v (second p)))
                   (,site (load-time-value (list (vector nil nil nil nil nil))))
                   (,plan (car ,site)))
             (unless (and (eq (%svref ,plan 0) *clos-constructor-generation*)
                          (eq (%svref ,plan 2) (%svref (%svref ,plan 1) 5)))
               (setq ,plan (%literal-constructor ,site ,class ',keys ,(not (null condition-call)))))
             (if (and ,plan (%svref ,plan 3) (not *%clos-custom-svuc-p*))
                 ,(let ((construct
                          `(let* ((,cls (%svref ,plan 1))
                                  (,slots (if (= (%hdr-data (%svref ,plan 2)) ,(length keys))
                                              (%alloc-vec 8 ,(length keys) 8)
                                              (%alloc-vec 8 (%hdr-data (%svref ,plan 2)) 8)))
                                  (,inst (%alloc-instance ,cls 2)))
                             (unless (= (%hdr-data ,slots) ,(length keys))
                               (dotimes (i (%hdr-data ,slots)) (%svset ,slots i *%clos-unbound-slot*)))
                             ,@(when condition-call
                                 `((dolist (default (%svref ,plan 4))
                                     (%svset ,slots (car default) (cdr default)))))
                             ,@(loop for v in vars for i from 0
                                     collect `(%svset ,slots (%svref (%svref ,plan 3) ,i) ,v))
                             (%inst-set ,inst 0 ,slots)
                             (%inst-set ,inst 1 (%svref ,plan 2))
                             (%svset ,cls 18 t)
                             ,(if condition-op `(,condition-op ,inst) inst))))
                     (if (eq condition-op '%signal-condition)
                         `(if (and (null *%handler-clusters*) (null *break-on-signals*))
                              (progn (%svset (%svref ,plan 1) 18 t) nil)
                              ,construct)
                         construct))
                 ,(if condition-call
                      `(locally (declare (notinline ,condition-call))
                         (,condition-call ,class ,@(loop for k in keys for v in vars append (list k v))))
                      `(%planned-construction ,class ,@(loop for k in keys for v in vars append (list k v)))))))
        (if (and (null condition-call) (eq (car form) 'make-instance) (cdr form) (evenp (length plist))
                 (loop for p on plist by #'cddr always (keywordp (car p))))
            `(%planned-construction ,class ,@plist)
            form))))

(defun %default-make-instance (class &rest initargs)
  (when (and (%clos-class-p class) (eq (%cls-kind class) :built-in-class))
    (error "Cannot instantiate built-in class ~S" (%cls-name class)))
  (let* ((cls (if (symbolp class) (find-class class) class))
         (full-initargs (%merge-default-initargs cls initargs))
         (fast (and *clos-standard-init-methods* (not *%clos-custom-svuc-p*)
                    (%try-standard-constructor cls full-initargs))))
    (when fast (return-from %default-make-instance fast))
    (let ((inst (apply #'allocate-instance cls full-initargs)))
      (%check-initargs cls full-initargs
                     (list (list #'allocate-instance cls) (list #'initialize-instance inst)
                           (list #'shared-initialize inst t)))
      (apply #'initialize-instance inst full-initargs)
      inst)))

(defvar *last-change-class-plan* nil)

(defun %cached-change-class-plan (old new)
  (let ((plan *last-change-class-plan*))
    (when (and plan (eq (%svref plan 0) *clos-dispatch-generation*)
               (eq old (%svref plan 1)) (eq new (%svref plan 2)))
      plan)))

(defun %compute-change-class-plan (old new)
  (let ((generation *clos-dispatch-generation*))
    (when (and (not *%clos-custom-svuc-p*)
               (eq (%cls-metaclass old) *class-standard-class*)
               (eq (%cls-metaclass new) *class-standard-class*)
               (not (%clos-subclassp old *class-method*))
               (not (%clos-subclassp new *class-method*)))
      (let ((sources (make-array (hash-table-count (%cls-slot-map new)) :initial-element nil))
            (added nil) (defaults nil) (literal t))
        (dotimes (i (length (%cls-eslots new)))
          (let ((sd (svref (%cls-eslots new) i)))
            (unless (%slot-def-p sd) (return-from %compute-change-class-plan nil))
            (let ((loc (svref sd 10)) (name (svref sd 2)))
              (when (fixnump loc)
                (let ((source (or (gethash name (%cls-slot-map old)) (gethash name (%cls-class-slots old)))))
                  (%svset sources loc source)
                  (unless source
                    (push name added)
                    (when (svref sd 5)
                      (if (eq (svref sd 5) (gethash (svref sd 4) *literal-slot-initializers*))
                          (push (cons loc (svref sd 4)) defaults)
                          (setq literal nil)))))))))
        (let* ((shared (third *clos-standard-init-methods*))
               (simple (and shared literal (null (%svref (%gf-desc-of (car shared)) 6))
                            (%standard-init-methods-p shared (list nil added) (list new (class-of added))))))
          (when (eq generation *clos-dispatch-generation*)
            (setq *last-change-class-plan* (vector generation old new sources added simple defaults))))))))

(defun %default-change-class (inst new-cls initargs)
  "Mutate INST's class IN PLACE and copy matching slots!"
  (let* ((real (if (%instancep inst) inst (or (%unwrap-clos-instance inst) inst)))
         (old-cls (%inst-layout real)))
    (unless (%cls-finalized-p new-cls) (%ensure-finalized new-cls))
    (let ((plan (and (eq real inst) (not *%clos-custom-svuc-p*)
                     (eq (%inst-ref real 1) (%cls-eslots old-cls))
                     (or (%cached-change-class-plan old-cls new-cls)
                         (%compute-change-class-plan old-cls new-cls)))))
      (when plan
        (let* ((old-copy (%alloc-instance old-cls 2))
               (old-slots (%inst-ref real 0)) (sources (%svref plan 3))
               (slots (%alloc-vec 8 (%hdr-data sources) 8)))
          (%inst-set old-copy 0 old-slots)
          (%inst-set old-copy 1 (%inst-ref real 1))
          (dotimes (i (the fixnum (%hdr-data sources)))
            (declare (fixnum i))
            (let ((source (%svref sources i)))
              (%svset slots i (cond ((fixnump source) (%svref old-slots source))
                                    (source (car source)) (t *%clos-unbound-slot*)))))
          (%inst-set real -1 new-cls)
          (%inst-set real 0 slots)
          (%inst-set real 1 (%cls-eslots new-cls))
          (%svset new-cls 18 t)
          (if initargs (apply #'update-instance-for-different-class old-copy inst initargs)
              (update-instance-for-different-class old-copy inst))
          (return-from %default-change-class inst))))
    ;; Make a shallow snapshot of old instance for update-instance-for-different-class
    (let* ((old-svec (%ensure-instance-up-to-date real inst))
           (old-copy-svec (%alloc-vec 8 (length old-svec) 8))
           (old-method-p (%clos-subclassp old-cls *class-method*))
           (old-copy (%alloc-instance old-cls (if old-method-p 12 2))))
      (when (and (%clos-subclassp new-cls *class-method*) (not old-method-p))
        (error "Cannot change ~S into a method" inst))
      (when old-method-p
        (loop for i from 2 below 12 do (%inst-set old-copy i (%inst-ref real i))))
      (dotimes (i (length old-svec))
        (%svset old-copy-svec i (svref old-svec i)))
      (%inst-set old-copy 0 old-copy-svec)
      (%inst-set old-copy 1 (%cls-eslots old-cls))
      ;; Build new slots vector with matching bound slots preserved
      (let* ((new-eslots (%cls-eslots new-cls))
             (new-inst-nslots (hash-table-count (%cls-slot-map new-cls)))
             (new-svec (%alloc-vec 8 new-inst-nslots 8)))
        (dotimes (i new-inst-nslots)
          (%svset new-svec i *%clos-unbound-slot*))
        (dotimes (i (length new-eslots))
          (let* ((esd (svref new-eslots i))
                 (sname (col-mop::slot-definition-name esd)))
            (when (and (eq (col-mop::slot-definition-allocation esd) :instance)
                       (slot-exists-p old-copy sname) (slot-boundp old-copy sname))
              (%svset new-svec (col-mop::slot-definition-location esd)
                      (slot-value old-copy sname)))))
        ;; Mutate layout (slot -1!) and slots-vector (slot 0) IN PLACE!
        (%inst-set real -1 new-cls)
        (%inst-set real 0 new-svec)
        (%inst-set real 1 new-eslots)
        (%svset new-cls 18 t)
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
  (when (gethash name *clos-method-combinations*) (%invalidate-all-gf-caches))
  (setf (gethash name *clos-method-combinations*)
        (list :short name operator identity-with-one-arg))
  name)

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

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %combination-argument-bindings (ll required optional)
    ;; Match each section to the corresponding section of the generic function.
    (let ((state :required) (index 0) (bindings nil)
          (tail `(nthcdr ,(+ required optional) *%clos-current-args*)))
      (dolist (spec ll (nreverse bindings))
        (cond
          ((member spec '(&whole &optional &rest &key &aux &allow-other-keys))
           (setq state spec index 0))
          ((eq state '&whole)
           (push (list spec '*%clos-current-args*) bindings)
           (setq state :required))
          ((eq state :required)
           (push (list spec (when (< index required) `(nth ,index *%clos-current-args*))) bindings)
           (incf index))
          ((eq state '&rest) (push (list spec tail) bindings))
          ((eq state '&aux) (push (if (consp spec) spec (list spec nil)) bindings))
          ((member state '(&key &optional))
           (let* ((parts (if (consp spec) spec (list spec)))
                  (param (first parts))
                  (var (if (consp param) (second param) param))
                  (default (second parts))
                  (supplied (third parts))
                  (key (and (eq state '&key)
                            (if (consp param) (first param) (intern (symbol-name var) :keyword))))
                  (present (if key
                               `(not (eq (getf ,tail ',key *%clos-unbound-slot*) *%clos-unbound-slot*))
                               (when (< index optional) `(consp (nthcdr ,(+ required index) *%clos-current-args*)))))
                  (value (if key `(getf ,tail ',key) `(nth ,(+ required index) *%clos-current-args*))))
             (push (list var `(if ,present ,value ,default)) bindings)
             (when supplied (push (list supplied present) bindings))
             (incf index))))))))

(defun %combination-form-with-arguments (form gf ll)
  (multiple-value-bind (required optional) (%parse-ll-shape (col-mop::generic-function-lambda-list gf))
    (let ((bindings (%combination-argument-bindings ll required optional)))
      (when bindings (setq form `(let* ,bindings ,form)))
      (if (member '&key ll)
          `(progn
             (when (oddp (length (nthcdr ,(+ required optional) *%clos-current-args*)))
               (%key-odd-error ',(col-mop::generic-function-name gf)))
             ,form)
          form))))

(defmacro define-method-combination (name &rest args)
  (if (or (null args) (keywordp (car args)))
      (let ((seen nil))
        (do ((p args (cddr p))) ((null p))
          (unless (and (cdr p) (member (car p) '(:documentation :operator :identity-with-one-argument))
                       (not (member (car p) seen))
                       (or (not (eq (car p) :documentation)) (stringp (cadr p))))
            (error "Invalid method combination options ~S" args))
          (push (car p) seen))
        `(%register-short-method-combination ',name ',(getf args :operator name)
                                            ',(getf args :identity-with-one-argument)))
      (let* ((ll (first args)) (groups (second args)) (body (cddr args))
             (gf (gensym "GF")) (methods (gensym "METHODS")) (options (gensym "OPTIONS"))
             (argument-ll nil) (clauses nil) (orders nil))
        (unless (cdr args) (error "Missing method groups for ~S" name))
        (when (and (consp (car body)) (eq (caar body) :arguments))
          (setq argument-ll (cdr (pop body)))
          (when (and (eq (car argument-ll) '&whole)
                     (not (and (second argument-ll) (symbolp (second argument-ll)))))
            (error "Missing &WHOLE variable"))
          (when (intersection (cdr (member '&aux argument-ll)) lambda-list-keywords)
            (error "Invalid :ARGUMENTS lambda list ~S" argument-ll)))
        (when (and (consp (car body)) (eq (caar body) :generic-function))
          (let ((opt (pop body)))
            (unless (and (= (length opt) 2) (symbolp (second opt)) (second opt))
              (error "Invalid :GENERIC-FUNCTION option ~S" opt))
            (setq gf (second opt))))
        (dolist (group groups)
          (let* ((var (first group)) (tail (cdr group))
                 (patterns (ldiff tail (member-if #'keywordp tail)))
                 (opts (member-if #'keywordp tail))
                 (order (getf opts :order :most-specific-first)))
            (unless (and var (symbolp var) patterns)
              (error "Invalid method group ~S" group))
            (push `((%mc-qualifiers-match-p (method-qualifiers %method) ',patterns)
                    (when (find (col-mop::method-specializers %method) ,var
                                :key #'col-mop::method-specializers :test #'equal)
                      (invalid-method-error %method "Ambiguous method order in group ~S" ',var))
                    (push %method ,var)) clauses)
            (push `(progn
                     ,@(when (getf opts :required)
                         `((unless ,var (method-combination-error "Empty required group ~S" ',var))))
                     (ecase ,order
                       (:most-specific-first (setq ,var (nreverse ,var)))
                       (:most-specific-last nil))) orders)))
        (multiple-value-bind (decls doc forms) (%split-decls body t)
          (declare (ignore doc))
          `(progn
             (when (gethash ',name *clos-method-combinations*) (%invalidate-all-gf-caches))
             (setf (gethash ',name *clos-method-combinations*)
                   (list :long ',name
                         (lambda (,gf ,methods ,options)
                           (destructuring-bind ,ll ,options
                             (let (,@(mapcar (lambda (g) (list (car g))) groups)
                                   ,@(mapcar (lambda (b) (list (car b) (list 'quote (car b))))
                                             (%combination-argument-bindings argument-ll 0 0)))
                               ,@decls
                               (dolist (%method ,methods)
                                 (cond ,@(nreverse clauses)
                                       (t (invalid-method-error %method "Unmatched qualifiers ~S"
                                                                (method-qualifiers %method)))))
                               ,@(nreverse orders)
                               (%combination-form-with-arguments
                                (block ,name ,@forms) ,gf ',argument-ll))))
                         ',ll))
             ',name)))))

(defun %mc-pattern-match-p (quals pat)
  (cond
    ((null pat) (null quals))
    ((eq pat '*) t)
    ((symbolp pat) (and (fboundp pat) (funcall pat quals)))
    ((listp pat)
     (labels ((match (q p)
                (cond
                  ((and (null q) (null p)) t)
                  ((eq p '*) t)
                  ((null p) nil)
                  ((eq (car p) '*) (and q (match (cdr q) (cdr p))))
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
                               (list 'quote nm)))
                         next-ms)))
    `(let ((*%clos-next-methods* (list ,@n-forms)))
       ,(if (and (consp m) (eq (car m) 'make-method))
            (second m)
            `(apply ',(%inst-ref m 4) *%clos-current-args*)))))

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
;;;   GF descriptor vector:
;;;     0: name
;;;     1: nreq (number of required args)
;;;     2: methods (list of method vectors)
;;;     3: single specialized argument position, or NIL
;;;     4: last standard discriminating function
;;;     5: cache-ht   (hash-table: class-key -> effective method fn)
;;;     6: per-position EQL specializer tables, or NIL
;;;     7: use the customizable applicability and effective-method protocols
;;;     8: gf-closure (the callable function object)
;;;     9: class-id-cache-vec (simple-vector indexed by class-id)
;;;     10: fixed-arity-p
;;;     11: lambda-list
;;;     12: gf-class (standard-generic-function or custom subclass)
;;;     13: method-combination-spec (list like '(standard) or '(progn :most-specific-last))
;;;     15: method class, 16: declarations, 17: method-combination metaobject
;;;     14: argument-precedence-order (list of req arg indices, or nil = 0..nreq-1)
;;; ============================================================================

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
    (apply (if (%clos-method-p next-fn) (%inst-ref next-fn 4) next-fn) args)))

(defun %invoke-next-method (next-ms orig-args gf new-args &optional (method *%clos-current-method*))
  (let ((args (if new-args new-args orig-args)))
    (when (and new-args gf
               (not (equal (compute-applicable-methods gf orig-args)
                           (compute-applicable-methods gf new-args))))
      (error "CALL-NEXT-METHOD arguments change the applicable methods for ~S" gf))
    (when (null next-ms)
      (return-from %invoke-next-method
        (apply #'no-next-method gf method args)))
    (let ((next-fn (car next-ms))
          (*%clos-next-methods* (cdr next-ms))
          (*%clos-current-args* args)
          (*%clos-current-gf* gf))
      (apply (if (%clos-method-p next-fn) (%inst-ref next-fn 4) next-fn) args))))

(defun %class-only-next-generation (method)
  (when method
    (let ((gf (%gf-desc-of (%inst-ref method 6))))
      (when (and gf (not (%svref gf 7)) (null (%svref gf 6)) (%standard-discriminator-p gf))
        *clos-dispatch-generation*))))

(defun %call-method-next (method next args new-args)
  (let ((gf (if method (%inst-ref method 6) *%clos-current-gf*)))
    (cond ((null next) (apply #'no-next-method gf method (or new-args args)))
          ((functionp next)
           (unless (equal (compute-applicable-methods gf args)
                          (compute-applicable-methods gf new-args))
             (error "CALL-NEXT-METHOD arguments change the applicable methods for ~S" gf))
           (apply next new-args))
          (t (%invoke-next-method next args gf new-args method)))))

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
     (dolist (class (%cls-cpl arg-cls) :equal)
       (cond ((eq class s1) (return :less))
             ((eq class s2) (return :greater)))))))

(defun %method-more-specific-p (m1 m2 arg-classes &optional apo)
  (let ((sp1 (%inst-ref m1 3))
        (sp2 (%inst-ref m2 3)))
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
      (let ((specs (%inst-ref m 3))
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

(defun %effective-method-form (gf spec methods)
  (unless methods
    (return-from %effective-method-form `(apply #'no-applicable-method ',gf *%clos-current-args*)))
  (let* ((name (car spec))
         (definition (gethash name *clos-method-combinations*))
         (shortp (eq (car definition) :short))
         (arounds nil) (befores nil) (primaries nil) (afters nil))
    (when (eq (car definition) :long)
      (return-from %effective-method-form (funcall (third definition) gf methods (cdr spec))))
    (dolist (m methods)
      (let ((q (method-qualifiers m)))
        (cond ((equal q '(:around)) (push m arounds))
              ((if shortp (equal q (list name)) (null q)) (push m primaries))
              ((and (not shortp) (equal q '(:before))) (push `(call-method ,m) befores))
              ((and (not shortp) (equal q '(:after))) (push `(call-method ,m) afters))
              (t (invalid-method-error m "Invalid qualifiers ~S for ~S" q name)))))
    (unless primaries (method-combination-error "No primary method for ~S" gf))
    (unless (and shortp (eq (second spec) :most-specific-last))
      (setq primaries (nreverse primaries)))
    (let ((core (cond ((not shortp) `(call-method ,(car primaries) ,(cdr primaries)))
                      ((and (fourth definition) (null (cdr primaries))) `(call-method ,(car primaries)))
                      (t `(,(third definition) ,@(mapcar (lambda (m) `(call-method ,m)) primaries))))))
      (when befores (setq core `(progn ,@(nreverse befores) ,core)))
      (when afters (setq core `(multiple-value-prog1 ,core ,@afters)))
      (if arounds
          (let ((order (nreverse arounds)))
            `(call-method ,(car order) (,@(cdr order) (make-method ,core))))
          core))))

(defun %fast-method-chain (methods next)
  (dolist (method (reverse methods) next)
    (setq next (funcall (%inst-ref method 9) method next))))

(defun %fast-effective-method (arity arounds befores primaries afters)
  (let ((fn (%fast-method-chain primaries nil)))
    (setq befores (remove-if (lambda (m) (%inst-ref m 10)) befores)
          afters (remove-if (lambda (m) (%inst-ref m 10)) afters))
    (when (or befores afters)
      (let ((args (loop repeat arity collect (gensym "ARG"))))
        (flet ((calls (methods)
                 (loop for m in methods collect
                       `(funcall ',(funcall (%inst-ref m 9) m nil) ,@args))))
          (setq fn (eval `(lambda ,args
                            ,@(calls befores)
                            ,(if afters
                                 `(multiple-value-prog1 (funcall ',fn ,@args)
                                    ,@(calls (reverse afters)))
                                 `(funcall ',fn ,@args))))))))
    (%fast-method-chain arounds fn)))

(defun %compile-direct-method-form (form methods arity short-operator)
  ;; In an expression of ordinary calls each CALL-METHOD can receive the
  ;; effective method's lexical arguments directly.
  (when (and (consp form) (eq (car form) 'call-method)
             (consp (third form)) (null (cdddr form)))
    (let* ((chain (cons (second form) (third form)))
           (leaf (car (last chain)))
           (wrappers (butlast chain)))
      (return-from %compile-direct-method-form
        (when (and (consp leaf) (eq (first leaf) 'make-method) (= (length leaf) 2)
                   (every (lambda (m) (and (member m methods) (functionp (%inst-ref m 9)))) wrappers))
          (let ((inner (%compile-direct-method-form (second leaf) methods arity short-operator)))
            (when inner (%fast-method-chain wrappers inner)))))))
  (let ((params (loop repeat arity collect (gensym "ARG"))))
    (labels ((emit (expr)
               (cond ((atom expr)
                      (if (constantp expr) expr (return-from %compile-direct-method-form nil)))
                     ((eq (car expr) 'quote) expr)
                     ((and (eq (car expr) 'call-method) (null (third expr)))
                      (let* ((m (second expr)) (factory (and (member m methods) (%inst-ref m 9))))
                        (unless (functionp factory) (return-from %compile-direct-method-form nil))
                        `(funcall ',(funcall factory m nil) ,@params)))
                     ((and (member (car expr) '(min max)) (cdddr expr))
                      (let ((args (loop for f in (cdr expr) collect (gensym))))
                        `(let ,(mapcar #'list args (mapcar #'emit (cdr expr)))
                           ,(reduce (lambda (a b) (list (car expr) a b)) args))))
                     ((or (and (eq expr form) (eq (car expr) short-operator))
                          (member (car expr) '(and or progn if multiple-value-prog1))
                          (and (symbolp (car expr)) (fboundp (car expr))
                               (not (special-operator-p (car expr))) (not (macro-function (car expr)))))
                      (cons (car expr) (mapcar #'emit (cdr expr))))
                     (t (return-from %compile-direct-method-form nil)))))
      (eval `(lambda ,params ,(emit form))))))

(defun %effective-method-function (gf-desc applicable)
  (let ((gf-fn (svref gf-desc 8)))
    (when (null applicable)
      (return-from %effective-method-function
        (lambda (&rest call-args)
          (apply #'no-applicable-method gf-fn call-args))))
    (let ((spec (or (svref gf-desc 13) '(standard))))
      (unless (eq (car spec) 'standard)
        (return-from %effective-method-function
          (let* ((form (%effective-method-form gf-fn spec applicable))
                 (definition (gethash (car spec) *clos-method-combinations*)))
            (or (and (svref gf-desc 10)
                     (%compile-direct-method-form form applicable (svref gf-desc 1)
                       (when (eq (car definition) :short) (third definition))))
                (%compile-effective-method-form form gf-fn)))))
      ;; Standard method combination (:around, :before, primary, :after)
      (let ((arounds nil) (befores nil) (primaries nil) (afters nil))
        (dolist (m applicable)
          (let ((q (%inst-ref m 2)))
            (cond
              ((null q) (push m primaries))
              ((equal q '(:around)) (push m arounds))
              ((equal q '(:before)) (push m befores))
              ((equal q '(:after)) (push m afters))
              (t (invalid-method-error m "Invalid standard method qualifiers ~S" q)))))
        (setq arounds (nreverse arounds)
              befores (nreverse befores)
              primaries (nreverse primaries)
              afters (nreverse afters))
        (when (null primaries)
          (error "No primary method for generic function ~S" (svref gf-desc 0)))
        (when (and (or (svref gf-desc 10) (not (or befores afters)))
                   (every (lambda (m) (functionp (%inst-ref m 9))) applicable))
          (return-from %effective-method-function
            (%fast-effective-method (svref gf-desc 1) arounds befores primaries afters)))
        (setq befores (mapcar (lambda (m) (%inst-ref m 4)) befores)
              afters (mapcar (lambda (m) (%inst-ref m 4)) afters))
        ;; Fast path: single primary method, no before/after/around!
        (when (and (null arounds) (null befores) (null afters) (null (cdr primaries)))
          (return-from %effective-method-function (%inst-ref (car primaries) 4)))
        (let ((core-fn
                (if (and (null befores) (null afters))
                    (let ((p0 (%inst-ref (car primaries) 4))
                          (prest (cdr primaries)))
                      (lambda (&rest call-args)
                        (let ((*%clos-next-methods* prest)
                              (*%clos-current-args* call-args)
                              (*%clos-current-gf* gf-fn))
                          (apply p0 call-args))))
                    (let ((p0 (%inst-ref (car primaries) 4))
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
              (let* ((core-method (%allocate-method *class-standard-method* nil))
                     (chain (append arounds (list core-method)))
                     (a0 (%inst-ref (car chain) 4))
                     (arest (cdr chain)))
                (%inst-set core-method 4 core-fn)
                (%inst-set core-method 8 (lambda (args next)
                                        (declare (ignore next))
                                        (apply core-fn args)))
                (lambda (&rest call-args)
                  (let ((*%clos-next-methods* arest)
                        (*%clos-current-args* call-args)
                        (*%clos-current-gf* gf-fn))
                    (apply a0 call-args))))))))))

(defun %checked-effective-method (desc methods fn)
  (let ((ll (svref desc 11)))
    (if (or (null methods)
            (member (svref desc 0) '(make-instance allocate-instance initialize-instance
                                     reinitialize-instance shared-initialize change-class
                                     update-instance-for-different-class update-instance-for-redefined-class))
            (not (or (member '&key ll)
                     (some (lambda (m) (member '&key (%inst-ref m 5))) methods))))
        fn
        (multiple-value-bind (required optional rest key allowed allow-others) (%parse-ll-shape ll)
          (declare (ignore rest key))
          (dolist (m methods)
            (multiple-value-bind (keys aok) (%method-keywords m)
              (setq allowed (union keys allowed) allow-others (or allow-others aok))))
          (if allow-others fn
              (lambda (&rest args)
                (%check-keyword-arguments (nthcdr (+ required optional) args) allowed (svref desc 0))
                (apply fn args)))))))

(defun %accessor-effective-method (method classes)
  (let ((role (%inst-ref method 9)))
    (when (member role '(:reader :writer))
      (let* ((reader (eq role :reader))
             (class (if reader (first classes) (second classes)))
             (slots (%cls-eslots class))
             (name (col-mop::slot-definition-name (%inst-ref method 7)))
             (index (gethash name (%cls-slot-map class))))
        (if index
          (if reader
              (lambda (object)
                (if (and (not *%clos-custom-svuc-p*) (%current-instance-layout-p object class slots))
                    (let ((v (%svref (%inst-ref object 0) index)))
                      (if (eq v *%clos-unbound-slot*) (values (slot-unbound class object name)) v))
                    (slot-value object name)))
              (lambda (v object)
                (if (and (not *%clos-custom-svuc-p*) (%current-instance-layout-p object class slots))
                    (%svset (%inst-ref object 0) index v)
                    (setf (slot-value object name) v))))
          (let ((cell (gethash name (%cls-class-slots class))))
            (when cell
              (if reader
                  (lambda (object)
                    (if (and (not *%clos-custom-svuc-p*) (%current-instance-layout-p object class slots))
                        (let ((v (car cell)))
                          (if (eq v *%clos-unbound-slot*) (values (slot-unbound class object name)) v))
                        (slot-value object name)))
                  (lambda (v object)
                    (if (and (not *%clos-custom-svuc-p*) (%current-instance-layout-p object class slots))
                        (progn (rplaca cell v) v)
                        (setf (slot-value object name) v)))))))))))

(defun %standard-effective-method (desc args classes)
  (let ((methods (%compute-applicable-methods-internal desc args classes)))
    (%checked-effective-method
     desc methods
     (or (and methods (null (cdr methods)) (eq (car (svref desc 13)) 'standard)
              (%accessor-effective-method (car methods) classes))
         (%effective-method-function desc methods)))))

(defun %mop-effective-method (desc args classes)
  (let ((gf (svref desc 8)))
    (multiple-value-bind (methods definitive)
        (col-mop::compute-applicable-methods-using-classes gf classes)
      (unless definitive (setq methods (compute-applicable-methods gf args)))
      (values
       (%checked-effective-method
        desc methods
        (%compile-effective-method-form
         (col-mop::compute-effective-method gf (col-mop::generic-function-method-combination gf) methods)
         gf))
       definitive))))

(defun %cache-vector-set (vector index value)
  (declare (type fixnum index))
  (let ((len (length vector)))
    (when (>= index len)
      (let ((new (%alloc-vec 8 (max (+ index 1) (* 2 len)) 8)))
        (dotimes (i len) (%svset new i (svref vector i)))
        (setq vector new)))
    (%svset vector index value)
    vector))

(defmacro %cache-vector-ref (vector index)
  `(when (< (the fixnum ,index) (the fixnum (%hdr-data ,vector))) (%svref ,vector ,index)))

(defmacro %dispatch-class (arg)
  `(if (%instancep ,arg)
       (let ((layout (%inst-layout ,arg)))
         (if (%instance-class-layout-p layout) layout (class-of ,arg)))
       (class-of ,arg)))

(defun %gf-unary-emf (gf arg)
  (let* ((position (%svref gf 3))
         (tables (%svref gf 6))
         (entry (when tables (gethash arg (%specializer-table (%svref tables position) arg))))
         (class (%dispatch-class arg))
         (id (%svref class 9))
         (cache (%svref gf 9)))
    (if entry
        (when (eq class (second entry)) (third entry))
        (%cache-vector-ref cache id))))

(declaim (inline %gf-binary-emf))
(defun %gf-binary-emf (gf a b)
  (let* ((cache (%svref gf 9))
         (i (%svref (%dispatch-class a) 9))
         (row (%cache-vector-ref cache i)))
    (when row
      (let ((j (%svref (%dispatch-class b) 9)) (entries (cdr row)))
        (declare (fixnum j))
        (if (simple-vector-p entries)
            (when (eq (logand j -16) (car row)) (%svref entries (logand j 15)))
            (gethash j entries))))))

(defun %binary-cache-row (row id emf)
  (declare (fixnum id))
  (unless row (setq row (cons (logand id -16) (make-array 16 :initial-element nil))))
  (let ((entries (cdr row)) (base (car row)))
    (when (simple-vector-p entries)
      (let ((offset (- id (the fixnum base))))
        (when (<= 0 offset 15)
          (%svset entries offset emf)
          (return-from %binary-cache-row row)))
      (let ((table (make-hash-table :test 'eql)))
        (dotimes (i 16)
          (when (%svref entries i) (setf (gethash (+ (the fixnum base) i) table) (%svref entries i))))
        (setq entries table)
        (setf (cdr row) entries)))
    (setf (gethash id entries) emf))
  row)

(defun %gf-dispatch-slow (gf args)
  (let* ((nreq (svref gf 1))
         (classes (loop for arg in args repeat nreq collect (class-of arg)))
         (cache (svref gf 9))
         (positions (svref gf 3))
         (pos (and (or (<= nreq 2) (and (= nreq 3) (svref gf 10))) (fixnump positions) positions))
         (tables (svref gf 6)))
    ;; A custom discriminating protocol may depend on any argument value.
    (when (svref gf 7)
      (let* ((key (mapcar #'%cls-id classes)) (table (svref gf 5)) (hit (gethash key table)))
        (when hit (return-from %gf-dispatch-slow (apply hit args)))
        ;; Ground recursive protocol calls while computing their own effective method.
        (when (member gf *clos-computing-effective-methods*)
          (return-from %gf-dispatch-slow (apply (%standard-effective-method gf args classes) args)))
        (multiple-value-bind (emf definitive)
            (let ((*clos-computing-effective-methods* (cons gf *clos-computing-effective-methods*)))
              (%mop-effective-method gf args classes))
          (when (and definitive (eq cache (svref gf 9))) (setf (gethash key table) emf))
          (return-from %gf-dispatch-slow (apply emf args)))))
    (let* ((binary (and (null tables) (or (consp positions) (and (= nreq 2) (null pos)))))
           (key (unless (or pos binary)
                  (loop for class in classes for arg in args for i from 0
                        for table = (and tables (svref tables i))
                        collect (%cls-id class)
                        when table collect (car (gethash arg (%specializer-table table arg))))))
           (emf (or (and (not pos) (not binary) (gethash key (svref gf 5)))
                    (%standard-effective-method gf args classes))))
      (unless (eq cache (svref gf 9)) (return-from %gf-dispatch-slow (apply emf args)))
      (cond (pos
             (let* ((class (nth pos classes))
                    (entry (and tables (let ((arg (nth pos args)))
                                         (gethash arg (%specializer-table (svref tables pos) arg))))))
               (if entry
                   (setf (cdr entry) (list class emf))
                   (%svset gf 9 (%cache-vector-set (svref gf 9) (%cls-id class) emf)))))
            (binary
             (let* ((cache (svref gf 9))
                    (id (%cls-id (nth (if positions (car positions) 0) classes)))
                    (j (%cls-id (nth (if positions (cdr positions) 1) classes)))
                    (row (%binary-cache-row (%cache-vector-ref cache id) j emf)))
               (%svset gf 9 (%cache-vector-set cache id row))))
            (t (setf (gethash key (svref gf 5)) emf)))
      (apply emf args))))

(defmacro %builtin-dispatch-index (x)
  `(cond ((%otherp ,x) (the fixnum (+ 16 (%widetag-of ,x))))
         ((null ,x) 15)
         ((= (%tag-of ,x) 1) (cond ((%charp ,x) 1) ((%sfloatp ,x) 13) (t 5)))
         (t (%tag-of ,x))))

(defun %builtin-dispatch-miss (table fn arg)
  ;; Only cache tags that determine CLASS-OF. Some simple vectors are metaobjects.
  (let* ((gf (%gf-desc-of fn))
         (index (%builtin-dispatch-index arg))
         (generation *clos-dispatch-generation*)
         (methods (when (and gf
                             (not (member index '(5 9 36 39 41))))
                    (%compute-applicable-methods-internal gf (list arg) (list (class-of arg)))))
         (entry fn))
    (when (and methods (every (lambda (m) (functionp (%inst-ref m 9))) methods))
      (let* ((emf (%effective-method-function gf methods))
             (constant (and (equal (svref gf 13) '(standard))
                            (every (lambda (m) (null (%inst-ref m 2))) methods)
                            (%inst-ref (car methods) 10))))
        (setq entry
              (cond ((= index 24)
                     (let ((layout-class (%simple-vector-class arg)))
                       (lambda (x)
                         (if (eq layout-class (%simple-vector-class x))
                             (funcall emf x) (funcall fn x)))))
                    ((and constant (car constant) (not (functionp (car constant)))) (car constant))
                    (t emf)))))
    (when (eq generation *clos-dispatch-generation*) (%svset table index entry))
    (funcall fn arg)))

(defun %method-slot-role (method)
  (let ((slot (%inst-ref method 7)))
    (if (consp slot) (car slot) (%inst-ref method 9))))

(defun %call-site-miss (site fn modes role args &optional shared)
  ;; Each site holds up to two immutable entries. Publish only after dispatch
  ;; computations that can invoke user code have finished.
  (let* ((gf (gethash fn *clos-gf-by-fn*))
         (generation *clos-dispatch-generation*))
    (when (and gf (not (svref gf 7)) (%standard-discriminator-p gf)
               (svref gf 10) (= (length args) (svref gf 1))
               (or (equal (svref gf 13) '(standard))
                   (null role))
               (loop for mode in modes for arg in args for i from 0 always
                 (case mode
                   (:builtin (null (svref gf 6)))
                   (:ignored (every (lambda (m) (eq (nth i (%inst-ref m 3)) *class-t*)) (svref gf 2)))
                   (:layout (and (%instancep arg) (or (null role) (%clos-class-p (%inst-layout arg)))
                                 (or (null (svref gf 6)) (null (svref (svref gf 6) i)))))
                   (t t))))
      (let* ((classes (mapcar #'class-of args))
             (methods (%compute-applicable-methods-internal gf args classes))
             (class (if (eq role :writer) (second classes) (first classes)))
             (slot (when (and role methods (null (cdr methods))
                              (eq role (%method-slot-role (car methods))))
                     (let ((sd (%inst-ref (car methods) 7)))
                       (if (consp sd) (cdr sd) (col-mop::slot-definition-name sd)))))
             (payload (cond ((eq (first modes) :builtin)
                             (or (gethash :builtin-table (svref gf 5))
                                 (setf (gethash :builtin-table (svref gf 5))
                                       (make-array 272 :initial-element nil))))
                            (role (when (and slot (not *%clos-custom-svuc-p*))
                                    (or (gethash slot (%cls-slot-map class))
                                        (gethash slot (%cls-class-slots class)))))
                            ((and methods (every (lambda (m) (functionp (%inst-ref m 9))) methods))
                             (%effective-method-function gf methods)))))
        (when (and payload (eql generation *clos-dispatch-generation*))
          (let ((entry (vector generation fn
                               (when (eq (first modes) :layout) (%inst-layout (first args)))
                               (when (eq (second modes) :layout) (%inst-layout (second args))) payload
                               (and role (if (eq shared (consp payload)) (%cls-eslots class) *%clos-unbound-slot*)))))
            (setf (cdr site) (car site) (car site) entry)))))
    (apply fn args)))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %literal-dispatch-argument-p (form)
    (or (keywordp form) (numberp form) (characterp form) (member form '(nil t))
        (and (consp form) (eq (car form) 'quote)
             (let ((value (second form)))
               (or (symbolp value) (numberp value) (characterp value)))))))

(defmacro %keyword-dispatch-layout (obj)
  `(if (%instancep ,obj) (%inst-layout ,obj) (class-of ,obj)))

(defun %keyword-site-entry (fn obj keys)
  (let ((gf (%gf-desc-of fn)) (generation *clos-dispatch-generation*))
    (when (and gf (not (%svref gf 7)) (null (%svref gf 6))
               (%standard-discriminator-p gf) (= (%svref gf 1) 1)
               (equal (%svref gf 13) '(standard)))
      (let* ((methods (%compute-applicable-methods-internal gf (list obj) (list (class-of obj))))
             (primaries (remove-if (lambda (m) (%inst-ref m 2)) methods))
             (arounds (remove-if-not (lambda (m) (equal (%inst-ref m 2) '(:around))) methods)))
        (when (and primaries (= (length methods) (+ (length primaries) (length arounds)))
                   (every (lambda (m) (and (functionp (%inst-ref m 9))
                                           (member '&key (%inst-ref m 5)))) methods)
                   (every (lambda (key)
                            (some (lambda (m)
                                    (multiple-value-bind (allowed aok) (%method-keywords m)
                                      (or aok (member key allowed)))) methods))
                          keys))
          (let ((emf (%fast-method-chain arounds (%fast-method-chain primaries nil))))
            (when (eq generation *clos-dispatch-generation*)
              (vector generation fn (%keyword-dispatch-layout obj) emf))))))))

(defun %expand-keyword-site (name forms)
  (let ((obj (gensym)) (entry (gensym)) (site (gensym)) (fn (gensym)) (layout (gensym))
        (keys (loop for p on (cdr forms) by #'cddr collect (car p)))
        (vars (loop for p on (cdr forms) by #'cddr collect (gensym))))
    (flet ((hit () `(and ,entry (eq ,layout (%svref ,entry 2))
                         (eq *clos-dispatch-generation* (%svref ,entry 0)) (eq ,fn (%svref ,entry 1)))))
      `(let* ((,obj ,(car forms))
              ,@(loop for p on (cdr forms) by #'cddr for v in vars collect (list v (second p)))
              (,fn (function ,name)) (,site (load-time-value (list nil)))
              (,layout (%keyword-dispatch-layout ,obj))
              (,entry (car ,site)))
         (unless ,(hit)
           (setq ,entry (cdr ,site))
           (unless ,(hit)
             (setq ,entry (or (%keyword-site-entry ,fn ,obj ',keys)
                              (vector *clos-dispatch-generation* ,fn ,layout ,fn)))
             (setf (cdr ,site) (car ,site) (car ,site) ,entry)))
         (funcall (%svref ,entry 3) ,obj
                  ,@(loop for k in keys for v in vars append (list k v)))))))

(defun %tag-site-miss (table index fn mode k1 k2 args)
  (let* ((generation *clos-dispatch-generation*)
         (d (%gf-desc-of fn))
         (payload fn))
    (when (and d (not (%svref d 7)) (%standard-discriminator-p d)
               (= (%svref d 1) (length args)) (equal (%svref d 13) '(standard))
               (if (eq mode :symbol)
                   (or (symbolp k1) (numberp k1) (characterp k1) (%otherp-wt k1 9) (%otherp-wt k1 10))
                   (and (null (%svref d 6))
                        (not (member k1 '(5 9 24 36 39 41)))
                        (not (member k2 '(5 9 24 36 39 41))))))
      (let* ((methods (%compute-applicable-methods-internal d args (mapcar #'class-of args)))
             (m (car methods)))
        (when (and m (every (lambda (m) (functionp (%inst-ref m 9))) methods))
          (cond ((%svref d 10)
                 (setq payload (if (and (%inst-ref m 10)
                                        (every (lambda (m) (null (%inst-ref m 2))) methods))
                                   (%inst-ref m 10)
                                   (%effective-method-function d methods))))
                ((and (null (cdr methods)) (null (%inst-ref m 2))
                      (member '&optional (%svref d 11)) (not (member '&key (%svref d 11))))
                 (setq payload (funcall (%inst-ref m 9) m nil)))))))
    (when (eq generation *clos-dispatch-generation*)
      (%svset table index (vector generation fn k1 k2 payload)))
    (apply fn args)))

(defun %expand-tag-site (name forms mode)
  (let* ((args (loop repeat (length forms) collect (gensym "ARG")))
         (a (car args)) (b (second args))
         (table (gensym)) (index (gensym)) (entry (gensym)) (fn (gensym))
         (k1 (gensym)) (k2 (gensym)) (payload (gensym)))
    `(let* (,@(mapcar #'list args forms)
            (,fn (function ,name))
            (,k1 ,(if (eq mode :symbol) a `(%builtin-dispatch-index ,a)))
            (,k2 ,(when b `(%builtin-dispatch-index ,b)))
            (,table (load-time-value (make-array 256 :initial-element nil)))
            (,index ,(cond ((eq mode :symbol) `(%ht-eq-index ,a 255))
                           (b `(%fixnum-logand (+ (the fixnum (* (the fixnum ,k1) 17)) (the fixnum ,k2)) 255))
                           (t `(%fixnum-logand ,k1 255))))
            (,entry (%svref ,table ,index)))
       ,@(when (eq mode :symbol)
           `((when (and ,entry (not (eq (%svref ,entry 2) ,k1)))
               (dotimes (probe 8)
                 (setq ,index (%fixnum-logand (1+ (the fixnum ,index)) 255)
                       ,entry (%svref ,table ,index))
                 (when (or (null ,entry) (eq (%svref ,entry 2) ,k1)
                           (not (eq (%svref ,entry 0) *clos-dispatch-generation*)))
                   (return))))))
       (if (and ,entry (eq (%svref ,entry 0) *clos-dispatch-generation*)
                (eq (%svref ,entry 1) ,fn) (eq (%svref ,entry 2) ,k1)
                ,(if b `(eq (%svref ,entry 3) ,k2) t))
           (let ((,payload (%svref ,entry 4)))
             (if (consp ,payload) (car ,payload) (funcall ,payload ,@args)))
           (%tag-site-miss ,table ,index ,fn ',mode ,k1 ,k2 (list ,@args))))))

(defun %class-site-entry (fn class)
  (let ((gf (%gf-desc-of fn)) (generation *clos-dispatch-generation*))
    (when (and gf (%clos-class-p class) (%svref gf 10) (= (%svref gf 1) 1)
               (null (%svref gf 7)) (%standard-discriminator-p gf))
      (let ((emf (%standard-effective-method gf (list class) (list (%cls-metaclass class)))))
        (when (eq generation *clos-dispatch-generation*)
          (vector generation fn class emf))))))

(defun %expand-class-site (name form)
  (let ((cls (gensym)) (site (gensym)) (fn (gensym)) (entry (gensym)))
    `(let* ((,cls ,form) (,fn (function ,name))
            (,site (load-time-value (list nil))) (,entry (car ,site)))
       (unless (and ,entry (eq ,cls (%svref ,entry 2))
                    (eq (%svref ,entry 0) *clos-dispatch-generation*) (eq (%svref ,entry 1) ,fn))
         (setq ,entry (%class-site-entry ,fn ,cls))
         (setf (car ,site) ,entry))
       (funcall (if ,entry (%svref ,entry 3) ,fn) ,cls))))

(defun %layout-tuple-entry (fn args)
  (let ((gf (%gf-desc-of fn)) (generation *clos-dispatch-generation*))
    (when (and gf (%svref gf 10) (= (length args) (%svref gf 1))
               (null (%svref gf 7)) (null (%svref gf 6)) (%standard-discriminator-p gf)
               (equal (%svref gf 13) '(standard)))
      (let* ((methods (%compute-applicable-methods-internal gf args (mapcar #'class-of args)))
             (payload (when (and methods (every (lambda (m) (functionp (%inst-ref m 9))) methods))
                        (or (and (every (lambda (m) (null (%inst-ref m 2))) methods)
                                 (%inst-ref (car methods) 10))
                            (%effective-method-function gf methods)))))
        (when (and payload (eq generation *clos-dispatch-generation*))
          (coerce (list* generation fn payload (mapcar (lambda (x) (%inst-layout x)) args)) 'vector))))))

(defun %expand-layout-tuple-site (name forms)
  (let* ((args (loop for f in forms collect (gensym))) (fn (gensym)) (site (gensym))
         (layouts (loop for a in args collect (gensym))) (index (gensym)) (entry (gensym)) (payload (gensym)))
    `(let* (,@(mapcar #'list args forms) (,fn (function ,name)))
       (if (and ,@(loop for a in args collect `(%instancep ,a)))
           (let* (,@(loop for l in layouts for a in args collect `(,l (%inst-layout ,a)))
                  (,site (load-time-value (make-array 64 :initial-element nil)))
                  (,index (%fixnum-logand
                           ,(reduce (lambda (hash layout)
                                      `(%fixnum-logxor (%fixnum-mul ,hash 17)
                                           (if (and (simple-vector-p ,layout) (= (%hdr-data ,layout) 19)
                                                    (eq (%svref ,layout 0) :%clos-class))
                                               (%svref ,layout 9) (%ht-eq-index ,layout 63))))
                                    layouts :initial-value 0) 63))
                  (,entry (%svref ,site ,index)))
             (unless (and ,entry (eq (%svref ,entry 0) *clos-dispatch-generation*)
                          (eq (%svref ,entry 1) ,fn)
                          ,@(loop for l in layouts for i from 3 collect `(eq ,l (%svref ,entry ,i))))
               (setq ,entry (%layout-tuple-entry ,fn (list ,@args)))
               (%svset ,site ,index ,entry))
             (let ((,payload (if ,entry (%svref ,entry 2) ,fn)))
               (if (consp ,payload) (car ,payload) (funcall ,payload ,@args))))
           (funcall ,fn ,@args)))))

(defun %site-dispatch-modes (gf)
  (loop for i below (%svref gf 1) collect
    (cond ((and (%svref gf 6) (%svref (%svref gf 6) i)) :identity)
          ((every (lambda (m) (eq (nth i (%inst-ref m 3)) *class-t*)) (%svref gf 2)) :ignored)
          (t :class))))

(defun %positional-keyword-chain (methods arity keys)
  (let ((params (loop repeat arity collect (gensym))) (values (loop for k in keys collect (gensym)))
        (keyword-params (loop for k in keys collect (gensym)))
        (next nil) (full-next nil))
    (unless (and (every (lambda (m) (and (%inst-ref m 11)
                                          (or (null (%inst-ref m 2))
                                              (equal (%inst-ref m 2) '(:around))))) methods)
                 (some (lambda (m) (null (%inst-ref m 2))) methods))
      (return-from %positional-keyword-chain nil))
    (let ((ll (append params (loop for k in keyword-params for v in values append (list k v)))))
      (dolist (m (reverse (append (remove-if-not (lambda (m) (%inst-ref m 2)) methods)
                                  (remove-if (lambda (m) (%inst-ref m 2)) methods))) next)
        (let ((bindings nil))
          (loop for p in (cdr (member '&key (%inst-ref m 5))) until (eq p '&allow-other-keys) do
            (let* ((var (if (consp p) (first p) p))
                   (key (if (consp var) (car var) (intern (symbol-name var) *keyword-package*)))
                   (index (position key keys)))
              (push (if index (nth index values) (and (consp p) (second p))) bindings)
              (when (and (consp p) (third p)) (push (not (null index)) bindings))))
          (setq next
                (eval `(lambda ,ll
                         (funcall ',(%inst-ref m 11)
                           (lambda (&rest more)
                             ,(let ((fallback `(%call-method-next ',m ',full-next (list ,@ll) more)))
                                (if next `(if more ,fallback (funcall ',next ,@ll))
                                    fallback)))
                           ,(not (null next)) ,@params ,@(nreverse bindings)))))
          (setq full-next (funcall (%inst-ref m 9) m full-next)))))))

(defun %fill-method-site (fn args modes keys dispatch-keys)
  (let ((gf (%gf-desc-of fn)) (generation *clos-dispatch-generation*) (emf fn))
    (when (and gf (not (%svref gf 7)) (%standard-discriminator-p gf)
               (equal modes (%site-dispatch-modes gf))
               (or (not (%svref gf 10)) (= (length args) (%svref gf 1))))
      (let* ((classes (loop for a in args repeat (%svref gf 1) collect (class-of a)))
             (methods (%compute-applicable-methods-internal gf args classes)))
        (when (and methods (every (lambda (m) (functionp (%inst-ref m 9))) methods))
          (let ((known-keys
                  (and (listp keys) (member '&key (%svref gf 11))
                       (null (member '&optional (%svref gf 11)))
                       (every (lambda (key)
                                (some (lambda (m)
                                        (multiple-value-bind (allowed aok) (%method-keywords m)
                                          (or aok (member key allowed)))) methods)) keys))))
            (setq emf (or (and known-keys (equal (%svref gf 13) '(standard))
                               (%positional-keyword-chain methods (%svref gf 1) keys))
                          (%effective-method-function gf methods)))
            (unless (or (%svref gf 10) known-keys)
              (setq emf (%checked-effective-method gf methods emf)))))))
    (when (eq generation *clos-dispatch-generation*)
      (coerce (list* generation fn emf dispatch-keys) 'simple-vector))))

(defmacro %dispatch-key-hash (key mask)
  `(if (and (%instance-class-layout-p ,key) (%fixnump (%svref ,key 9)))
       (%fixnum-logand (%svref ,key 9) ,mask)
       (%ht-eq-index ,key ,mask)))

(defun %expand-method-site (name forms modes keys captured)
  (let* ((args (loop for f in forms collect (gensym "ARG")))
         (fn (gensym)) (table (gensym)) (entry (gensym)) (index (gensym))
         (active-modes (remove :ignored modes))
         (dispatch-vars (loop for mode in modes unless (eq mode :ignored) collect (gensym "KEY")))
         (bindings
           (loop for a in args for mode in modes unless (eq mode :ignored) collect
             (if (eq mode :identity) a
                 `(cond ((%instancep ,a) (%inst-layout ,a))
                        ((%fixnump ,a) *class-fixnum*)
                        (t (class-of ,a))))))
         (identity-checks (loop for a in args for mode in modes when (eq mode :identity)
                                collect `(or (symbolp ,a) (numberp ,a) (characterp ,a)))))
    `(let* (,@(when captured `((,fn ,captured)))
            ,@(mapcar #'list args forms)
            ,@(unless captured `((,fn (function ,name))))
            ,@(mapcar #'list dispatch-vars bindings)
            (,index ,(let ((hash 0))
                       (loop for key in dispatch-vars for mode in active-modes do
                         (let ((part (if (eq mode :class)
                                         `(%dispatch-key-hash ,key 127)
                                         `(%ht-eq-index ,key 127))))
                           (setq hash (if (eql hash 0) part `(+ (%fixnum-mul ,hash 17) (the fixnum ,part))))))
                       `(%fixnum-logand ,hash 127)))
            (,table (load-time-value (make-array 128 :initial-element nil)))
            (,entry (%svref ,table ,index)))
       (unless (and ,entry (eq (%svref ,entry 0) *clos-dispatch-generation*)
                    (eq (%svref ,entry 1) ,fn)
                    ,@(loop for k in dispatch-vars for i from 3 collect `(eq (%svref ,entry ,i) ,k)))
         (cond ((and ,entry (eq (%svref ,entry 0) *clos-dispatch-generation*) (eq (%svref ,entry 1) ,fn))
                (setq ,entry nil))
               ((and ,@identity-checks)
                (setq ,entry (%fill-method-site ,fn (list ,@args) ',modes ',keys (list ,@dispatch-vars)))
                (%svset ,table ,index ,entry))
               (t (setq ,entry nil))))
       (funcall (if ,entry (%svref ,entry 2) ,fn) ,@args))))

(defun %expand-gf-call (form env &optional captured-function)
  (declare (ignore env))
  (let* ((indirect (eq (car form) 'funcall))
         (name (if indirect (second (second form)) (car form)))
         (forms (if indirect (cddr form) (cdr form)))
         (gf (gethash name *clos-generic-functions*))
         (methods (and gf (svref gf 2))))
    (when (and methods (not indirect) (not captured-function) (not (svref gf 7))
               (= (length forms) (svref gf 1))
               (every (lambda (m) (functionp (%inst-ref m 9))) methods))
      (cond ((and (= (length forms) 1) (svref gf 10) (null (svref gf 6))
                  (every (lambda (m) (member *class-class* (%cls-cpl (first (%inst-ref m 3))))) methods))
             (return-from %expand-gf-call (%expand-class-site name (first forms))))
            ((and (> (length forms) 2) (svref gf 10) (null (svref gf 6))
                  (every (lambda (m) (every (lambda (sp) (eq (%cls-kind sp) :standard-class))
                                            (%inst-ref m 3))) methods))
             (return-from %expand-gf-call (%expand-layout-tuple-site name forms)))
            ((and (= (length forms) 1) (svref gf 6)
                  (not (%literal-dispatch-argument-p (car forms))))
             (return-from %expand-gf-call (%expand-tag-site name forms :symbol)))
            ((and (null (svref gf 6))
                  (or (= (length forms) 2)
                      (and (= (length forms) 1) (member '&optional (svref gf 11))))
                  (every (lambda (m) (every (lambda (sp) (eq (%cls-kind sp) :built-in-class))
                                            (%inst-ref m 3))) methods))
             (return-from %expand-gf-call (%expand-tag-site name forms :builtin)))))
    (when (and methods (not indirect) (= (svref gf 1) 1)
               (member '&key (svref gf 11)) forms (evenp (length (cdr forms)))
               (some (lambda (m) (not (%inst-ref m 11))) methods)
               (loop for p on (cdr forms) by #'cddr always (keywordp (car p))))
      (return-from %expand-gf-call (%expand-keyword-site name forms)))
    (when (and methods (not (svref gf 7)) (>= (length forms) (svref gf 1))
               (or (null (svref gf 10)) (= (length forms) (svref gf 1)))
               (every (lambda (m) (functionp (%inst-ref m 9))) methods)
               (not (member (%method-slot-role (car methods)) '(:reader :writer)))
               (or (> (svref gf 1) 2) (null (svref gf 10)) captured-function))
      (let* ((tail (nthcdr (svref gf 1) forms))
             (keys (if (and (evenp (length tail))
                            (loop for p on tail by #'cddr always (keywordp (car p))))
                       (loop for p on tail by #'cddr collect (car p)) :dynamic)))
        (return-from %expand-gf-call
          (%expand-method-site name forms (%site-dispatch-modes gf) keys
                               (when indirect (or captured-function `(function ,name)))))))
    (unless (and methods (svref gf 10) (= (length forms) (svref gf 1))
                 (member (length forms) '(1 2)) (not (svref gf 7)))
      (return-from %expand-gf-call form))
    (let* ((role (let ((r (%method-slot-role (car methods))))
                   (when (and (member r '(:reader :writer))
                              (every (lambda (m) (eq r (%method-slot-role m))) methods)) r)))
           (shared (and role
                        (every (lambda (m)
                                 (let ((sd (%inst-ref m 7)))
                                   (and (%slot-def-p sd) (eq (svref sd 6) :class))))
                               methods)))
           (args (loop for f in forms collect (gensym "ARG")))
           (modes (loop for f in forms for i from 0 collect
                    (cond ((and role (= i (if (eq role :reader) 0 1))) :layout)
                          ((%literal-dispatch-argument-p f) :literal)
                          ((and (not role) (null (cdr forms)) (null (svref gf 6))
                                (every (lambda (m) (eq (%cls-kind (first (%inst-ref m 3))) :built-in-class))
                                       methods)) :builtin)
                          ((every (lambda (m) (eq (nth i (%inst-ref m 3)) *class-t*)) methods) :ignored)
                          (t :layout))))
           (object (if (eq role :writer) (second args) (first args)))
           (site (gensym "SITE")) (entry (gensym "ENTRY"))
           (fn (gensym "FN")) (exit (gensym "CALL"))
           (value (gensym "VALUE")) (table (gensym "TABLE"))
           (checks (loop for a in args for mode in modes for i from 2
                         when (eq mode :layout) append
                         (list `(%instancep ,a) `(eq (%inst-layout ,a) (%svref ,entry ,i)))))
           (current `(and (eq (%svref ,entry 0) *clos-dispatch-generation*) (eq (%svref ,entry 1) ,fn)))
           (tests (append checks (cdr current)))
           (match `(and ,@tests))
           (first-miss (gensym)) (matched (gensym))
           (miss `(if (and ,@(loop for a in args for mode in modes when (eq mode :layout)
                                    collect `(%instancep ,a)))
                      (%call-site-miss ,site ,fn ',modes ',role (list ,@args) ,shared)
                      (funcall ,fn ,@args)))
           (hit (case role
                  (:reader `(let ((,value ,(if shared `(car (%svref ,entry 4))
                                               `(%svref (%inst-ref ,object 0) (%svref ,entry 4)))))
                              (if (eq ,value *%clos-unbound-slot*) (funcall ,fn ,@args) ,value)))
                  (:writer (if shared
                               `(progn (rplaca (%svref ,entry 4) ,(first args)) ,(first args))
                               `(%svset (%inst-ref ,object 0) (%svref ,entry 4) ,(first args))))
                  (t (if (eq (first modes) :builtin)
                         `(let* ((,table (%svref ,entry 4))
                                 (,value (%svref ,table (%builtin-dispatch-index ,object))))
                            (cond ((null ,value) (%builtin-dispatch-miss ,table ,fn ,object))
                                  ((functionp ,value) (funcall ,value ,object))
                                  (t ,value)))
                         `(funcall (the function (%svref ,entry 4)) ,@args))))))
      (when (and captured-function (null role)) (return-from %expand-gf-call form))
      (when (and (null role) (not (every (lambda (m) (functionp (%inst-ref m 9))) methods)))
        (return-from %expand-gf-call form))
      `(let* (,@(when indirect `((,fn ,(or captured-function `(function ,name)))))
               ,@(mapcar #'list args forms)
               ,@(unless indirect `((,fn (function ,name))))
               (,site (load-time-value (let ((empty (vector nil nil nil nil nil nil))) (cons empty empty))))
               (,entry (car ,site)))
         (block ,exit
           (tagbody
             ,@(loop for test in tests collect `(unless ,test (go ,first-miss)))
             (go ,matched)
             ,first-miss
             ,@(when checks `((setq ,entry (cdr ,site))))
             ,(if checks
                  `(unless ,match
                     ,(if role
                          `(if (and ,current (%instancep ,object))
                               (let* ((buckets (load-time-value
                                                 (let ((v (make-array 32))
                                                       (empty (vector nil nil nil nil nil nil)))
                                                   (dotimes (i 32 v) (%svset v i (cons empty empty))))))
                                      (,site (%svref buckets (%dispatch-key-hash (%inst-layout ,object) 31))))
                                 (setq ,entry (car ,site))
                                 (unless ,match (return-from ,exit (if ,current (funcall ,fn ,@args) ,miss))))
                               (return-from ,exit ,miss))
                          `(return-from ,exit
                             (if ,current
                                 ,(%expand-method-site name args (%site-dispatch-modes gf) nil fn)
                                 ,miss))))
                  `(return-from ,exit ,miss))
             ,matched)
           ,(if role
                `(if (eq (%inst-ref ,object 1) (%svref ,entry 5))
                     ,hit (funcall ,fn ,@args))
                hit))))))

(defun %install-gf-function (name fn)
  (when name
    (when (and *%clos-protocol-ready* (null (compiler-macro-function name)))
      (setf (compiler-macro-function name) #'%expand-gf-call))
    (if (and (consp name) (eq (car name) 'setf))
        (%sym-set-setf-fn (second name) fn)
        (%sym-set-fn name fn)))
  fn)

(defmacro %gf-trampoline-body (gf required rest)
  (let* ((a (first required)) (b (second required))
         (args (if rest `(list* ,@required ,rest) `(list ,@required))))
    `(let ((emf (unless (%svref ,gf 7)
                  ,(if b
                       `(cond ((%svref ,gf 3)
                               (%gf-unary-emf ,gf (if (zerop (%svref ,gf 3)) ,a ,b)))
                              ((null (%svref ,gf 6)) (%gf-binary-emf ,gf ,a ,b)))
                       `(%gf-unary-emf ,gf ,a)))))
       (if emf
           ,(if rest `(apply emf ,@required ,rest) `(funcall emf ,@required))
           (%gf-dispatch-slow ,gf ,args)))))

(defun %make-gf-trampoline (gf nreq fixed-arity-p)
  (%svset gf 4
   (case nreq
    (1 (if fixed-arity-p
           (lambda (a) (%gf-trampoline-body gf (a) nil))
           (lambda (a &rest more) (%gf-trampoline-body gf (a) more))))
    (2 (if fixed-arity-p
           (lambda (a b) (%gf-trampoline-body gf (a b) nil))
           (lambda (a b &rest more) (%gf-trampoline-body gf (a b) more))))
    (3 (if fixed-arity-p
           (lambda (a b c)
             (let* ((positions (%svref gf 3))
                    (emf (unless (%svref gf 7)
                           (cond ((fixnump positions)
                                  (%gf-unary-emf gf (case positions (0 a) (1 b) (t c))))
                                 ((and (consp positions) (null (%svref gf 6)))
                                  (%gf-binary-emf gf (if (zerop (car positions)) a b)
                                                  (if (= 1 (cdr positions)) b c)))))))
               (if emf (funcall (the function emf) a b c) (%gf-dispatch-slow gf (list a b c)))))
           (lambda (a b c &rest more) (%gf-dispatch-slow gf (list* a b c more)))))
    (otherwise
     (lambda (&rest args)
       (when (or (< (length args) nreq) (and fixed-arity-p (> (length args) nreq)))
         (error 'simple-program-error :format-control "Invalid argument count for generic function ~S"
                :format-arguments (list (svref gf 0))))
       (%gf-dispatch-slow gf args))))))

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
        (col-mop::set-funcallable-instance-function
         (svref existing 8) (%make-gf-trampoline existing (svref existing 1) nil)))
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
           (gf (%alloc-vec 8 18 8)))
      (%svset gf 0 name)
      (%svset gf 1 nreq)
      (%svset gf 2 nil)
      (%svset gf 3 (and (plusp nreq) 0))
      (%svset gf 5 (make-hash-table :test 'equal))
      (%svset gf 6 nil)
      (%svset gf 7 (not (eq gfc *class-standard-generic-function*)))
      (%svset gf 9 (%alloc-vec 8 64 8))
      (%svset gf 10 fixed-arity-p)
      (%svset gf 11 lambda-list)
      (%svset gf 12 gfc)
      (%svset gf 13 (or method-combination '(standard)))
      (%svset gf 14 apo)
      (%svset gf 15 *class-standard-method*)
      (let ((closure (%default-allocate-instance gfc)))
        (col-mop::set-funcallable-instance-function closure (%make-gf-trampoline gf nreq fixed-arity-p))
        (%svset gf 8 closure)
        (setf (gethash closure *clos-gf-by-fn*) gf)
        (when name
          (setf (gethash name *clos-generic-functions*) gf)
          (%install-gf-function name closure))
        gf))))

(defun %gf-desc-of (gf)
  (cond
    ((functionp gf) (gethash gf *clos-gf-by-fn*))
    ((and (simple-vector-p gf) (= (length gf) 18) (not (%clos-class-p gf))) gf)
    ((or (symbolp gf) (and (consp gf) (eq (car gf) 'setf)))
     (gethash gf *clos-generic-functions*))
    (t nil)))

(defun %resolve-specializer (spec)
  (cond
    ((or (null spec) (eq spec t)) *class-t*)
    ((%eql-spec-p spec) spec)
    ((and (consp spec) (eq (car spec) 'eql))
     (col-mop::intern-eql-specializer (second spec)))
    ((symbolp spec) (find-class spec))
    ((%clos-class-p spec) spec)
    (t (error "DEFMETHOD: invalid specializer ~S" spec))))

(defun %gf-recompute-flags (gf)
  ;; A single specialized position needs just one class-indexed vector.
  ;; EQL entries keep the object's class too, since CHANGE-CLASS preserves EQ.
  (let ((positions nil) (tables nil) (serial 0) (nreq (svref gf 1)))
    (dolist (m (svref gf 2))
      (loop for sp in (%inst-ref m 3) for i from 0 do
        (unless (eq sp *class-t*) (pushnew i positions))
        (when (%eql-spec-p sp)
          (unless tables (setq tables (make-array nreq :initial-element nil)))
          (unless (svref tables i) (%svset tables i (%make-specializer-tables)))
          (setf (gethash (svref sp 1) (%specializer-table (svref tables i) (svref sp 1))) (list (incf serial))))))
    (%svset gf 3 (cond ((and (plusp nreq) (null (cdr positions))) (or (car positions) 0))
                       ((and (= nreq 3) (%svref gf 10) (null tables) (= (length positions) 2))
                        (cons (min (first positions) (second positions))
                              (max (first positions) (second positions))))))
    (%svset gf 6 tables)
    (if (assoc gf *clos-dispatch-protocols*)
        (%invalidate-all-gf-caches)
        (%clear-gf-cache gf))))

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
  (when *%clos-strict-gf*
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

(defun %implicit-generic-lambda-list (method-ll)
  (let ((result nil))
    (dolist (arg method-ll (nreverse result))
      (when (eq arg '&aux) (return (nreverse result)))
      (push (if (consp arg) (first arg) arg) result)
      (when (eq arg '&key) (return (nreverse result))))))

(defun %add-method (name qualifiers raw-specs fn &optional (fixed-arity-p t) lambda-list
                                                       role slot doc processed-p extra-initargs fast-entry factory-p constant direct-slot keyword-entry)
  (let* ((nreq (length raw-specs))
         (ll (if *%clos-protocol-ready* (col-mop::extract-lambda-list lambda-list) lambda-list))
         (gf (or (gethash name *clos-generic-functions*)
                 (if *%clos-protocol-ready*
                     (%gf-desc-of (ensure-generic-function name :lambda-list (%implicit-generic-lambda-list ll)))
                     (%ensure-generic-function name nreq fixed-arity-p ll))))
         (function (svref gf 8))
         (specs (mapcar #'%resolve-specializer raw-specs))
         (method nil)
         (processed (if processed-p fn
                        (lambda (args next)
                          (let ((*%clos-next-methods* next)
                                (*%clos-current-args* args)
                                (*%clos-current-gf* function)
                                (*%clos-current-method* method))
                            (apply fn args)))))
         (initargs (list* :lambda-list ll :specializers specs :function processed
                          (append (when (or qualifiers (not role)) (list :qualifiers qualifiers))
                                  (when doc (list :documentation doc))
                                  (when role (list :slot-definition slot))
                                  extra-initargs))))
    (when (and fast-entry (not factory-p))
      (let ((entry fast-entry))
        (setq fast-entry (if (= nreq 1)
                             (lambda (m next) (lambda (a) (funcall entry m next a)))
                             (lambda (m next) (lambda (a b) (funcall entry m next a b)))))))
    (if *%clos-protocol-ready*
        (let* ((class (case role
                        (:reader (apply #'col-mop::reader-method-class (car (last specs)) slot initargs))
                        (:writer (apply #'col-mop::writer-method-class (car (last specs)) slot initargs))
                        (otherwise (col-mop::generic-function-method-class function)))))
          (setq method (apply #'make-instance class initargs))
          (when (and (eq processed (%inst-ref method 8))
                     (member class (list *class-standard-method* *class-standard-reader-method*
                                         *class-standard-writer-method*)))
            (when direct-slot (%inst-set method 7 direct-slot))
            (%inst-set method 9 (or role fast-entry))
            (%inst-set method 10 constant)
            (%inst-set method 11 keyword-entry))
          (add-method function method)
          method)
        (progn
          (setq method (%allocate-method *class-standard-method* nil))
          (%inst-set method 2 qualifiers)
          (%inst-set method 3 specs)
          (%inst-set method 4 fn)
          (%inst-set method 5 ll)
          (%inst-set method 6 function)
          (%inst-set method 8 processed)
          (%inst-set method 9 fast-entry)
          (%inst-set method 10 constant)
          (%inst-set method 11 keyword-entry)
          (%svset gf 2 (cons method (svref gf 2)))
          (dolist (sp specs) (pushnew method (gethash sp *clos-direct-methods*)))
          (%gf-recompute-flags gf)
          method))))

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
        (declarations nil)
        (method-class nil)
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
          (declare (setq declarations (append declarations (cdr opt))))
          (:documentation
           (unless (and (consp (cdr opt)) (null (cddr opt)) (stringp (cadr opt)))
             (error 'simple-program-error
                    :format-control "DEFGENERIC ~S: invalid :DOCUMENTATION option ~S"
                    :format-arguments (list name opt))))
          (:method-combination (setq mc-spec (cdr opt)))
          (:generic-function-class (setq gf-class (second opt)))
          (:method-class (setq method-class (second opt)))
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
       (when *%clos-protocol-ready*
         (let ((old (and (fboundp ',name) (fdefinition ',name))))
           (dolist (method (gethash old *clos-inline-methods*))
             (when (eq (%inst-ref method 6) old) (remove-method old method)))
           (remhash old *clos-inline-methods*)))
       (if *%clos-protocol-ready*
           (ensure-generic-function ',name :lambda-list ',lambda-list
             ,@(when apo `(:argument-precedence-order ',(cdr (assoc :argument-precedence-order options))))
             ,@(when declarations `(:declarations ',declarations))
             ,@(when (assoc :documentation options) `(:documentation ,(second (assoc :documentation options))))
             ,@(when mc-spec `(:method-combination ',mc-spec))
             ,@(when gf-class `(:generic-function-class ',gf-class))
             ,@(when method-class `(:method-class ',method-class)))
           (%ensure-generic-function ',name ,nreq ,fixed-p ',lambda-list ',mc-spec ',apo ',gf-class))
       ,@(mapcar (lambda (form)
                   `(push ,form (gethash (fdefinition ',name) *clos-inline-methods*)))
                 (nreverse method-forms))
       (fdefinition ',name))))

(defmacro %define-method-function (name qualifiers specs raw-lambda fixed-p sll doc
                                  &optional entry entry-form constant direct-slot keyword-entry &environment env)
  (let* ((cold-p (let ((pkg (find-package "COL-COMP")))
                   (and pkg
                        (let ((sym (find-symbol "*COLD-COMPILING*" pkg)))
                          (and sym (boundp sym) (symbol-value sym))))))
         (gf (and (not cold-p)
                  (boundp '*%clos-protocol-ready*) *%clos-protocol-ready*
                  (gethash (second name) *clos-generic-functions*)))
         (method-lambda (if (and gf entry) (subst entry-form entry raw-lambda) raw-lambda)))
    (multiple-value-bind (form initargs)
        (when gf
          (col-mop::make-method-lambda (svref gf 8)
                                       (col-mop::class-prototype
                                        (col-mop::generic-function-method-class (svref gf 8)))
                                       method-lambda env))
      (let ((standard (or (null gf)
                          (equal form `(lambda (args next) (%standard-method-function ,method-lambda args next))))))
        `(let (,@(when (and standard entry) `((,entry ,entry-form))))
           (%add-method ,name ,qualifiers ,specs ,(if standard raw-lambda form)
                        ,fixed-p ,sll nil nil ,doc ,(not standard) (list ,@initargs)
                        ,(when standard entry) t ,(when standard constant) ,(when standard direct-slot)
                        ,(when standard keyword-entry)))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %method-slot-access (args form)
    (let* ((writer (and (consp form) (eq (first form) 'setf) (= (length form) 3)
                        (= (length args) 2) (eq (third form) (first args))))
           (place (if writer (second form) form)))
      (when (and (or writer (= (length args) 1)) (consp place)
                 (eq (first place) 'slot-value) (= (length place) 3)
                 (eq (second place) (if writer (second args) (first args)))
                 (consp (third place)) (eq (first (third place)) 'quote)
                 (symbolp (second (third place))))
        (cons (if writer :writer :reader) (second (third place)))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %replacement-method-call-p (form)
    (when (and (consp form) (not (eq (car form) 'quote)))
      (or (and (eq (car form) 'call-next-method) (cdr form))
          (%replacement-method-call-p (car form)) (%replacement-method-call-p (cdr form))))))

(defmacro %fixed-method-entry (method next vars args decls body)
  (let* ((unary (and (= (length args) 1) (%replacement-method-call-p body)))
           (generation (gensym))
           (entry
             `(lambda ,args
                (let ,(mapcar #'list vars args)
                  ,@decls
                  (flet ((next-method-p () (not (null ,next)))
                         (call-next-method (&rest more)
                           (if (and (functionp ,next) (null more))
                               (funcall ,next ,@args)
                               ,(let ((fallback `(%call-method-next ,method ,next (list ,@args) more)))
                                  (if unary
                                      `(if (and (eq ,generation *clos-dispatch-generation*) (null (cdr more))
                                                (or (and (%fixnump ,(car args)) (%fixnump (car more)))
                                                    (eq (class-of ,(car args)) (class-of (car more)))))
                                           (funcall ,next (car more)) ,fallback)
                                      fallback)))))
                    ,body)))))
      `(lambda (,method ,next)
         ,(if unary
              `(let ((,generation (when (functionp ,next) (%class-only-next-generation ,method)))) ,entry)
              entry))))

(defmacro %variable-method-entry (method next params suffix method-suffix decls body)
  (let* ((required (loop for p in params collect (gensym)))
         (optional (eq (car suffix) '&optional))
         (rest (gensym)) (generation (gensym))
         (opts (when optional
                 (loop for p in (cdr suffix) collect (list (gensym) (when (consp p) (second p)) (gensym)))))
         (ll (if optional `(,@required &optional ,@opts) `(,@required &rest ,rest ,@method-suffix)))
         (args `(list* ,@required
                       ,(if optional
                            `(append ,@(loop for p in opts collect `(when ,(third p) (list ,(first p)))))
                            rest)))
         (slow `(%call-method-next ,method ,next ,args more)))
    (labels ((forward (tail supplied)
               (if tail
                   `(if ,(third (car tail))
                        ,(forward (cdr tail) (append supplied (list (caar tail))))
                        (funcall ,next ,@required ,@supplied))
                   `(funcall ,next ,@required ,@supplied))))
      `(lambda (,method ,next)
         (let (,@(unless optional `((,generation (when (functionp ,next) (%class-only-next-generation ,method))))))
           (lambda ,ll
             (let (,@(mapcar #'list params required)
                   ,@(loop for p in (cdr suffix) for v in opts append
                           (cons (list (if (consp p) (first p) p) (first v))
                                 (when (and (consp p) (third p)) (list (list (third p) (third v)))))))
               ,@decls
               (flet ((next-method-p () (not (null ,next)))
                      (call-next-method (&rest more)
                        (cond ((and (null more) (functionp ,next))
                               ,(cond ((not optional) `(apply ,next ,@required ,rest))
                                      ((> (length opts) 8) `(apply ,next ,args))
                                      (t (forward opts nil))))
                              ,@(unless optional
                                  `(((and (eq ,generation *clos-dispatch-generation*)
                                          ,@(when (cdr required) `((nthcdr ,(1- (length required)) more)))
                                          ,@(loop for v in required for i from 0 collect
                                                  `(eq ,(if (zerop i) '(car more) `(nth ,i more)) ,v)))
                                     (apply ,next more))))
                              (t ,slow))))
                 ,body))))))))

(defmacro %positional-keyword-entry (params keys decls body)
  (let ((call (gensym)) (has-next (gensym)))
    `(lambda (,call ,has-next ,@params
              ,@(loop for p in keys until (eq p '&allow-other-keys)
                      append (if (consp p)
                                 (cons (if (consp (first p)) (second (first p)) (first p)) (cddr p))
                                 (list p))))
       ,@decls
       (flet ((next-method-p () ,has-next)
              (call-next-method (&rest more) (apply ,call more)))
         ,body))))

(defmacro %rest-around-entry (vars decls body)
  (let ((obj (gensym)) (args (gensym)) (method (gensym)) (next (gensym)) (originalp (gensym)))
    `(cons :rest
       (lambda (,method ,next)
         (lambda (,obj ,args ,originalp)
           (let ((,(first vars) ,obj) (,(third vars) ,args))
             ,@decls
             (flet ((next-method-p () (not (null ,next)))
                    (call-next-method (&rest more)
                      (if (null more)
                          (funcall ,next ,obj ,args ,originalp)
                          (%call-method-next ,method
                            (lambda (instance &rest args) (funcall ,next instance args nil))
                            (cons ,obj ,args) more))))
               ,body)))))))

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
             (method-ll (if (and (member '&key rev-ll) (not (member '&allow-other-keys rev-ll)))
                            (let ((aux (member '&aux rev-ll)))
                              (append (ldiff rev-ll aux) '(&allow-other-keys) aux))
                            rev-ll))
             (has-init-ll (or (member '&optional rev-ll)
                              (member '&key rev-ll)
                              (member '&aux rev-ll))))
        (multiple-value-bind (decls doc forms) (%split-decls body t)
          (let ((cnm-next (gensym "CNM-NEXT-"))
                (cnm-args (gensym "CNM-ARGS-"))
                (cnm-method (gensym))
                (cnm-gf (gensym "CNM-GF-")))
            (if has-init-ll
                (let* ((meth-args (gensym "METH-ARGS-"))
                       (method (gensym)) (next (gensym))
                       (params (subseq rev-ll 0 (%count-req-params rev-ll)))
                       (suffix (nthcdr (length params) rev-ll))
                       (optional (eq (first suffix) '&optional))
                       (factory (and (or optional (eq (car suffix) '&key))
                                     (every (lambda (p)
                                              (or (and (not optional) (eq p '&allow-other-keys))
                                                  (and (symbolp p) (not (member p lambda-list-keywords)))
                                                  (and (consp p) (%literal-dispatch-argument-p (second p)))))
                                            (cdr suffix))
                                     (gensym))))
                  `(%define-method-function ',name ',qualifiers (list ,@(nreverse spec-exprs))
                                (lambda (&rest ,meth-args)
                                  (let ((,cnm-next *%clos-next-methods*)
                                        (,cnm-args *%clos-current-args*)
                                        (,cnm-method *%clos-current-method*)
                                        (,cnm-gf *%clos-current-gf*))
                                    (setq *%clos-next-methods* nil)
                                    (flet ((next-method-p ()
                                             (not (null ,cnm-next)))
                                           (call-next-method (&rest %cnm-new-args)
                                             (%invoke-next-method ,cnm-next ,cnm-args ,cnm-gf %cnm-new-args ,cnm-method)))
                                      (apply (lambda ,method-ll
                                               ,@decls
                                               (block ,bname ,@forms))
                                             ,meth-args))))
                                ,fixed-p ',sll ,doc
                                ,factory
                                ,(when factory
                                   `(%variable-method-entry ,method ,next ,params ,suffix
                                      ,(nthcdr (length params) method-ll) ,decls (block ,bname ,@forms)))
                                nil nil
                                ,(when (and factory (not optional) (not (%replacement-method-call-p forms)))
                                   `(%positional-keyword-entry ,params ,(cdr suffix) ,decls (block ,bname ,@forms)))))
                (if fixed-p
                    (let ((entry (gensym "METHOD-ENTRY")) (method (gensym "METHOD"))
                          (args (mapcar (lambda (v) (declare (ignore v)) (gensym "ARG")) rev-ll)))
                      `(%define-method-function ',name ',qualifiers (list ,@(nreverse spec-exprs))
                         (lambda ,rev-ll
                           (funcall (funcall ,entry *%clos-current-method* *%clos-next-methods*) ,@rev-ll))
                         t ',sll ,doc ,entry
                         (%fixed-method-entry ,method ,cnm-next ,rev-ll ,args ,decls
                           (block ,bname ,@forms))
                         ,(when (and (or (null qualifiers) (and (null decls) (member qualifiers '((:before) (:after)) :test #'equal)))
                                     (null (cdr forms))
                                     (%literal-dispatch-argument-p (car forms)))
                            `(list ,(car forms)))
                         ,(when (and (null decls) (null qualifiers) (null (cdr forms)))
                            `',(%method-slot-access rev-ll (car forms)))))
                    `(%define-method-function ',name ',qualifiers (list ,@(nreverse spec-exprs))
                              (lambda ,rev-ll
                                ,@decls
                                (let ((,cnm-next *%clos-next-methods*)
                                      (,cnm-args *%clos-current-args*)
                                      (,cnm-method *%clos-current-method*)
                                      (,cnm-gf *%clos-current-gf*))
                                  (setq *%clos-next-methods* nil)
                                  (flet ((next-method-p () (not (null ,cnm-next)))
                                         (call-next-method (&rest %cnm-new-args)
                                           (%invoke-next-method ,cnm-next ,cnm-args ,cnm-gf %cnm-new-args ,cnm-method)))
                                    (block ,bname ,@forms))))
                              ,fixed-p ',sll ,doc
                              ,@(when (and (equal qualifiers '(:around)) (eq (second rev-ll) '&rest) (= (length rev-ll) 3))
                                  `(,(gensym "METHOD-ENTRY")
                                    (%rest-around-entry ,rev-ll ,decls (block ,bname ,@forms)))))))))))))

;;; ============================================================================
;;; Standard CLOS Generic Functions
;;; ============================================================================

(defgeneric method-qualifiers (method))
(defgeneric function-keywords (method))
(defmethod function-keywords ((method standard-method)) (%method-keywords method))

(defmethod method-qualifiers ((method standard-method)) (%inst-ref method 2))

(defgeneric col-mop::method-specializers (method))
(defmethod col-mop::method-specializers ((method standard-method)) (%inst-ref method 3))

(defgeneric col-mop::method-function (method))
(defmethod col-mop::method-function ((method standard-method)) (%inst-ref method 8))

(defgeneric col-mop::method-lambda-list (method))
(defmethod col-mop::method-lambda-list ((method standard-method)) (%inst-ref method 5))

(defgeneric col-mop::method-generic-function (method))
(defmethod col-mop::method-generic-function ((method standard-method)) (%inst-ref method 6))

(defgeneric col-mop::accessor-method-slot-definition (method))
(defmethod col-mop::accessor-method-slot-definition ((method col-mop::standard-accessor-method)) (%inst-ref method 7))

(defgeneric class-name (class))
(defmethod class-name ((class class)) (%cls-name class))
(defgeneric (setf class-name) (new-name class))
(defmethod (setf class-name) (new-name (class class))
  (reinitialize-instance class :name new-name)
  new-name)

(defgeneric allocate-instance (class &rest initargs))
(defmethod allocate-instance ((class class) &rest initargs)
  (declare (ignore initargs))
  (if (%clos-subclassp class *class-generic-function*)
      (svref (%ensure-generic-function nil 0 nil nil nil nil class) 8)
      (%default-allocate-instance class)))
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
  (%check-initargs (class-of instance) initargs
                   (list (list #'reinitialize-instance instance) (list #'shared-initialize instance nil)))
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
  (when (and (null initargs) (not *%clos-custom-svuc-p*) (%instancep previous) (%instancep current))
    (let* ((old (%inst-layout previous)) (new (%inst-layout current))
           (cached (%cached-change-class-plan old new)))
      (when (and (or cached (and (%clos-class-p old) (%clos-class-p new)))
                 (eq (%inst-ref previous 1) (%cls-eslots old))
                 (eq (%inst-ref current 1) (%cls-eslots new)))
        (let ((plan (or cached (%compute-change-class-plan old new))))
          (when (and plan (%svref plan 5))
            (let ((slots (%inst-ref current 0)))
              (dolist (pair (%svref plan 6))
                (when (eq (%svref slots (car pair)) *%clos-unbound-slot*)
                  (%svset slots (car pair) (cdr pair)))))
            (return-from update-instance-for-different-class current))))))
  (let ((added nil) (class (class-of current)))
    (dolist (slot (col-mop::class-slots class))
      (let ((name (col-mop::slot-definition-name slot)))
        (when (and (eq (col-mop::slot-definition-allocation slot) :instance)
                   (not (slot-exists-p previous name)))
          (push name added))))
    (%check-initargs class initargs
                     (list (list #'update-instance-for-different-class previous current)
                           (list #'shared-initialize current added)))
    (apply #'shared-initialize current added initargs)))

(defgeneric update-instance-for-redefined-class (instance added-slots discarded-slots property-list &rest initargs))
(defmethod update-instance-for-redefined-class ((instance standard-object) added-slots discarded-slots property-list &rest initargs)
  (declare (ignore discarded-slots property-list))
  (apply #'shared-initialize instance added-slots initargs))

(defgeneric change-class (instance new-class &rest initargs))
(defmethod change-class ((instance standard-object) (new-class class) &rest initargs)
  (%default-change-class instance new-class initargs))
(defmethod change-class ((instance standard-object) (new-class symbol) &rest initargs)
  (apply #'change-class instance (find-class new-class) initargs))

(defgeneric make-instances-obsolete (class))
(defmethod make-instances-obsolete ((class class))
  (when (%cls-finalized-p class)
    (%svset class 5 (copy-seq (%cls-eslots class)))
    (%invalidate-call-sites))
  (dolist (sub (%cls-subclasses class)) (make-instances-obsolete sub))
  class)
(defmethod make-instances-obsolete ((class symbol))
  (make-instances-obsolete (find-class class))
  class)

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
  (declare (ignore env))
  (error "No MAKE-LOAD-FORM method defined for ~S" object))
(defmethod make-load-form ((object t) &optional env)
  (declare (ignore env))
  (error "No MAKE-LOAD-FORM method defined for ~S" object))

(defgeneric print-object (object stream))
(defmethod print-object ((object standard-object) stream)
  (print-unreadable-object (object stream)
    (write-string (symbol-name (class-name (class-of object))) stream))
  object)
(defmethod print-object ((object structure-object) stream)
  (%write-struct-default object stream)
  object)
(defmethod print-object ((object class) stream)
  (print-unreadable-object (object stream)
    (write-string (symbol-name (class-name (class-of object))) stream)
    (write-char #\Space stream)
    (prin1 (class-name object) stream))
  object)
(defmethod print-object ((object method) stream)
  (print-unreadable-object (object stream)
    (write-string "STANDARD-METHOD " stream)
    (let ((gf (col-mop::method-generic-function object)))
      (when gf (prin1 (col-mop::generic-function-name gf) stream))))
  object)
(defmethod print-object ((object col-mop::slot-definition) stream)
  (print-unreadable-object (object stream)
    (write-string (symbol-name (class-name (class-of object))) stream)
    (write-char #\Space stream)
    (prin1 (col-mop::slot-definition-name object) stream))
  object)
(defmethod print-object ((object col-mop::eql-specializer) stream)
  (print-unreadable-object (object stream)
    (write-string "EQL-SPECIALIZER " stream)
    (prin1 (col-mop::eql-specializer-object object) stream))
  object)
(defmethod print-object ((object standard-generic-function) stream)
  (print-unreadable-object (object stream)
    (write-string "STANDARD-GENERIC-FUNCTION " stream)
    (prin1 (col-mop::generic-function-name object) stream))
  object)
(defmethod print-object ((object t) stream)
  (%write-object object stream 0)
  object)

(setq *print-object-hook* (lambda (obj stream) (print-object obj stream)))

;;; ============================================================================
;;; Standard CL & AMOP Introspection Functions (COL-MOP)
;;; ============================================================================

(defmethod shared-initialize :after ((method standard-method) slot-names &rest args
                                     &key qualifiers specializers lambda-list function slot-definition documentation)
  (declare (ignore slot-names args))
  (%inst-set method 2 qualifiers)
  (%inst-set method 3 specializers)
  (%inst-set method 5 lambda-list)
  (%inst-set method 7 slot-definition)
  (%inst-set method 8 function)
  (%inst-set method 9 nil)
  (%inst-set method 10 nil)
  (%inst-set method 11 nil)
  (when documentation (setf (gethash method *clos-documentation*) documentation))
  (%inst-set method 4 (lambda (&rest arguments)
                     (let ((*%clos-current-gf* (%inst-ref method 6))
                           (*%clos-current-method* method))
                       (funcall function arguments *%clos-next-methods*)))))

(defgeneric add-method (gf method))
(defmethod add-method ((gf generic-function) (method standard-method))
  (let* ((d (%gf-desc-of gf))
         (specs (%inst-ref method 3)))
    (when (and (%inst-ref method 6) (not (eq gf (%inst-ref method 6))))
      (error "Method already belongs to another generic function"))
    ;; A newly allocated GF without a lambda list adopts its first method's arity.
    (unless (or (svref d 10) (svref d 11))
      (let ((ll (%implicit-generic-lambda-list (%inst-ref method 5))))
        (%svset d 1 (%count-req-params ll))
        (%svset d 10 (%ll-fixed-arity-p ll))
        (%svset d 11 ll)))
    (unless (= (length specs) (svref d 1))
      (error "Method specializers do not match ~S" (svref d 0)))
    (%check-method-congruence (svref d 11) (%inst-ref method 5) (svref d 0))
    (let ((old (find-method gf (%inst-ref method 2) specs nil)))
      (when old (remove-method gf old)))
    (%inst-set method 6 gf)
    (%svset d 2 (cons method (svref d 2)))
    (dolist (sp specs) (col-mop::add-direct-method sp method))
    (%gf-recompute-flags d)
    (%update-discriminator gf)
    (%notify-dependents gf (list 'add-method method))
    gf))

(defgeneric remove-method (gf method))
(defmethod remove-method ((gf generic-function) (method standard-method))
  (when (eq gf (%inst-ref method 6))
    (let ((d (%gf-desc-of gf)))
      (%svset d 2 (remove method (svref d 2)))
      (%inst-set method 6 nil)
      (dolist (sp (%inst-ref method 3)) (col-mop::remove-direct-method sp method))
      (%gf-recompute-flags d)
      (%update-discriminator gf)
      (%notify-dependents gf (list 'remove-method method))))
  gf)

(defgeneric find-method (gf qualifiers specializers &optional errorp))
(defmethod find-method ((gf generic-function) qualifiers specializers &optional (errorp t))
  (let ((d (%gf-desc-of gf)))
    (unless d (error "FIND-METHOD: ~S is not a generic function" gf))
    (unless (= (length specializers) (svref d 1))
      (error 'simple-error
             :format-control "FIND-METHOD: expected ~D specializers for ~S, got ~D"
             :format-arguments (list (svref d 1) (svref d 0) (length specializers))))
    (let* ((specs (mapcar #'%resolve-specializer specializers))
           (hit (find-if (lambda (m)
                           (and (equal (%inst-ref m 2) qualifiers)
                                (equal (%inst-ref m 3) specs)))
                         (svref d 2))))
      (cond
        (hit hit)
        (errorp (error "FIND-METHOD: no method on ~S with qualifiers ~S and specializers ~S"
                       (svref d 0) qualifiers specializers))
        (t nil)))))

(defgeneric compute-applicable-methods (gf args))
(defmethod compute-applicable-methods ((gf generic-function) args)
  (let ((d (%gf-desc-of gf)))
    (unless d (error "COMPUTE-APPLICABLE-METHODS: ~S is not a generic function" gf))
    (let ((arg-classes (mapcar #'class-of args)))
      (%compute-applicable-methods-internal d args arg-classes))))

(defgeneric col-mop::compute-applicable-methods-using-classes (gf classes))
(defmethod col-mop::compute-applicable-methods-using-classes ((gf generic-function) classes)
  (let ((d (%gf-desc-of gf)))
    (unless d (error "COMPUTE-APPLICABLE-METHODS-USING-CLASSES: ~S is not a generic function" gf))
    (if (svref d 6)
        (values nil nil)
        (let ((applicable nil))
          (dolist (m (svref d 2))
            (let ((specs (%inst-ref m 3)) (ok t))
              (do ((s specs (cdr s)) (c classes (cdr c)))
                  ((or (null s) (null c)))
                (unless (and (%clos-class-p (car s)) (%clos-subclassp (car c) (car s)))
                  (setq ok nil) (return)))
              (when ok (push m applicable))))
          (values (sort applicable (lambda (m1 m2) (%method-more-specific-p m1 m2 classes (svref d 14))))
                  t)))))

(defun ensure-generic-function (name &rest keys)
  (apply #'col-mop::ensure-generic-function-using-class
         (let ((d (gethash name *clos-generic-functions*))) (when d (svref d 8))) name keys))

(defgeneric col-mop::ensure-generic-function-using-class (gf name &rest keys))

(defmethod col-mop::ensure-generic-function-using-class (gf name &rest keys &key generic-function-class &allow-other-keys)
  (let* ((class (cond ((%clos-class-p generic-function-class) generic-function-class)
                      (generic-function-class (find-class generic-function-class))
                      (t *class-standard-generic-function*)))
         (args (copy-list keys)))
    (when (and gf generic-function-class (not (eq class (class-of gf))))
      (error "Cannot change the generic function class of ~S to ~S" name class))
    (remf args :generic-function-class)
    (remf args :environment)
    (when (member :declare args)
      (setf (getf args :declarations) (getf args :declare))
      (remf args :declare))
    (when (and (null gf) *%clos-strict-gf* (fboundp name))
      (error 'simple-program-error :format-control "~S already names a function" :format-arguments (list name)))
    (let ((function (if gf
                        (apply #'reinitialize-instance gf :name name args)
                        (apply #'make-instance class :name name args))))
      (setf (gethash name *clos-generic-functions*) (%gf-desc-of function))
      (%install-gf-function name function)
      function)))

(defgeneric col-mop::find-method-combination (gf name options))
(defmethod col-mop::find-method-combination ((gf generic-function) name options)
  (let ((definition (gethash name *clos-method-combinations*)))
    (case (car definition)
      (:standard (when options (error "STANDARD takes no options")))
      (:short (unless (or (null options)
                          (and (null (cdr options))
                               (member (car options) '(:most-specific-first :most-specific-last))))
                (error "Invalid method combination order ~S" options)))
      (:long
       (multiple-value-bind (req opt rest key) (%parse-ll-shape (fourth definition))
         (unless (and (>= (length options) req) (or rest key (<= (length options) (+ req opt))))
           (error "Invalid options ~S for method combination ~S" options name))))
      (otherwise (error "Unknown method combination ~S" name))))
  (let ((object (%default-allocate-instance *class-method-combination*)))
    (setf (gethash object *clos-combination-specs*) (cons name options))
    object))

(defgeneric col-mop::compute-discriminating-function (gf))
(defmethod col-mop::compute-discriminating-function ((gf generic-function))
  (let ((d (%gf-desc-of gf)))
    (or (svref d 4) (%make-gf-trampoline d (svref d 1) (svref d 10)))))

(defun %update-discriminator (gf)
  (%svset (%gf-desc-of gf) 4 nil)
  (col-mop::set-funcallable-instance-function gf (col-mop::compute-discriminating-function gf)))

(defmethod shared-initialize :after ((gf generic-function) slot-names &rest args
                                     &key (name nil name-p) (lambda-list nil ll-p)
                                       argument-precedence-order method-class (declarations nil decl-p)
                                       (documentation nil doc-p) method-combination)
  (declare (ignore slot-names args))
  (let ((d (%gf-desc-of gf)))
    (when ll-p
      (dolist (method (svref d 2))
        (%check-method-congruence lambda-list (%inst-ref method 5) name)
        (unless (= (%count-req-params lambda-list) (length (%inst-ref method 3)))
          (error "New lambda list for ~S is incompatible with existing methods" name))))
    (when name-p (%svset d 0 name))
    (when ll-p
      (%svset d 1 (%count-req-params lambda-list))
      (%svset d 10 (%ll-fixed-arity-p lambda-list))
      (%svset d 11 lambda-list))
    (when (or ll-p argument-precedence-order)
      (let ((names (%req-param-names (svref d 11))))
        (%svset d 14 (mapcar (lambda (x) (or (position x names) (error "Invalid precedence argument ~S" x)))
                             argument-precedence-order))))
    (when method-class
      (%svset d 15 (if (%clos-class-p method-class) method-class (find-class method-class))))
    (when decl-p (%svset d 16 declarations))
    (when doc-p (setf (gethash gf *clos-documentation*) documentation))
    (when (or method-combination (null (svref d 17)))
      (let* ((spec (or method-combination '(standard)))
             (mc (if (%instancep spec) spec
                     (col-mop::find-method-combination gf (car spec) (cdr spec)))))
        (%svset d 17 mc)
        (%svset d 13 (gethash mc *clos-combination-specs*))))
    (%gf-recompute-flags d)
    (%update-discriminator gf)))

(defgeneric col-mop::add-dependent (object dependent))
(defmethod col-mop::add-dependent (object dependent)
  (pushnew dependent (gethash object *clos-dependents*)))

(defgeneric col-mop::remove-dependent (object dependent))
(defmethod col-mop::remove-dependent (object dependent)
  (setf (gethash object *clos-dependents*) (remove dependent (gethash object *clos-dependents*))))

(defgeneric col-mop::map-dependents (object function))
(defmethod col-mop::map-dependents (object function)
  (mapc function (gethash object *clos-dependents*)))

(defgeneric col-mop::update-dependent (object dependent &rest args))

(defun %notify-dependents (object args)
  (col-mop::map-dependents
   object (lambda (dep) (apply #'col-mop::update-dependent object dep args))))

(defmethod reinitialize-instance :after ((gf generic-function) &rest args)
  (%notify-dependents gf args))

;; Class introspection (AMOP)
(defun col-mop::class-direct-superclasses (c) (%cls-supers c))
(defun col-mop::class-direct-subclasses (c)   (%cls-subclasses c))
(defun col-mop::class-direct-slots (c)        (%cls-dslots c))
(defun col-mop::class-finalized-p (c)         (%cls-finalized-p c))
(defun col-mop::class-direct-default-initargs (c) (%cls-direct-def-inits c))

(defgeneric col-mop::finalize-inheritance (class))
(defmethod col-mop::finalize-inheritance ((c class))
  (let ((*%clos-finalizing* (cons c *%clos-finalizing*)))
    (%finalize-class-internal c))
  nil)

(defun col-mop::class-precedence-list (c)
  (%ensure-finalized c)
  (%cls-cpl c))

(defun col-mop::class-slots (c)
  (%ensure-finalized c)
  (let* ((ev (%cls-eslots c))
         (res nil))
    (do ((i (length ev) (1- i))) ((zerop i) res)
      (declare (fixnum i))
      (push (svref ev (1- i)) res))))

(defun col-mop::class-default-initargs (c)
  (%ensure-finalized c)
  (%cls-def-inits c))

(defun col-mop::class-prototype (c)
  (%ensure-finalized c)
  (or (%cls-prototype c)
      (let ((p (allocate-instance c)))
        (%svset c 14 p)
        p)))

(defgeneric col-mop::add-direct-subclass (super sub))
(defmethod col-mop::add-direct-subclass ((super class) (sub class))
  (%register-direct-subclass super sub)
  sub)

(defgeneric col-mop::remove-direct-subclass (super sub))
(defmethod col-mop::remove-direct-subclass ((super class) (sub class))
  (%unregister-direct-subclass super sub)
  sub)

;; Generic Function introspection (AMOP)
(defun col-mop::generic-function-name (gf)
  (let ((d (%gf-desc-of gf))) (when d (svref d 0))))

(defun col-mop::generic-function-lambda-list (gf)
  (let ((d (%gf-desc-of gf))) (when d (svref d 11))))

(defun col-mop::generic-function-methods (gf)
  (let ((d (%gf-desc-of gf))) (when d (svref d 2))))

(define-compiler-macro col-mop::generic-function-methods (&whole form gf)
  (if (and (consp gf) (eq (car gf) 'function) (symbolp (second gf)))
      (let ((fn (gensym)) (site (gensym)) (entry (gensym)))
        `(let* ((,fn ,gf) (,site (load-time-value (list nil))) (,entry (car ,site)))
           (unless (and ,entry (eq ,fn (car ,entry)))
             (setf ,entry (cons ,fn (%gf-desc-of ,fn)) (car ,site) ,entry))
           (when (cdr ,entry) (%svref (cdr ,entry) 2))))
      form))

(defgeneric col-mop::generic-function-method-class (gf))
(defmethod col-mop::generic-function-method-class ((gf generic-function))
  (svref (%gf-desc-of gf) 15))

(defgeneric col-mop::generic-function-method-combination (gf))
(defmethod col-mop::generic-function-method-combination ((gf generic-function))
  (let ((d (%gf-desc-of gf)))
    (or (svref d 17)
        (let ((spec (svref d 13)))
          (%svset d 17 (col-mop::find-method-combination gf (car spec) (cdr spec)))
          (svref d 17)))))

(defgeneric (setf col-mop::generic-function-name) (value gf))
(defmethod (setf col-mop::generic-function-name) (value (gf generic-function))
  (reinitialize-instance gf :name value)
  value)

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
  (svref (%gf-desc-of gf) 16))

(defun col-mop::specializer-direct-methods (sp)
  (gethash sp *clos-direct-methods*))

(defun col-mop::specializer-direct-generic-functions (sp)
  (let ((gfs nil))
    (dolist (m (gethash sp *clos-direct-methods*) gfs)
      (let ((gf (%inst-ref m 6)))
        (when gf (pushnew gf gfs :test #'eq))))))

(defgeneric col-mop::add-direct-method (sp m))
(defmethod col-mop::add-direct-method ((sp col-mop::specializer) (m method))
  (pushnew m (gethash sp *clos-direct-methods*) :test #'eq)
  m)

(defgeneric col-mop::remove-direct-method (sp m))
(defmethod col-mop::remove-direct-method ((sp col-mop::specializer) (m method))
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
  (%default-class-initargs class))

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

(defun col-mop::ensure-class (name &rest keys)
  (when (get name '%declaration-name) (error "~S names a declaration" name))
  (let ((class (gethash name *clos-classes*)))
    (apply #'col-mop::ensure-class-using-class (and class (eq (%cls-name class) name) class) name keys)))

(defun %ensure-class (name supers slots defaults &key metaclass extra-options initargs)
  ;; Entry point used by previously compiled DEFCLASS forms.
  (apply #'col-mop::ensure-class name :direct-superclasses supers
         :direct-slots slots :direct-default-initargs defaults :metaclass metaclass
         (append initargs (mapcan (lambda (opt) (list (car opt) (cdr opt))) extra-options))))

(defgeneric col-mop::ensure-class-using-class (class name &rest keys))

(defmethod col-mop::ensure-class-using-class (class name &rest keys
                                               &key metaclass (direct-superclasses nil supers-p) &allow-other-keys)
  (let* ((mc (cond ((%clos-class-p metaclass) metaclass)
                   (metaclass (find-class metaclass))
                   ((and class (not (eq (%cls-kind class) :forward-referenced-class)))
                    (%cls-metaclass class))
                   (t *class-standard-class*)))
         (args (copy-list keys)))
    (when (and class (or (eq (%cls-kind class) :built-in-class)
                         (and (eq (%cls-kind class) :structure-class)
                              (or (not (eq mc *class-structure-class*))
                                  (get name '%defstruct-class)))))
      (error "Cannot redefine ~S with DEFCLASS" name))
    (remf args :metaclass)
    (when (or supers-p (null class))
      (setf (getf args :direct-superclasses) (%class-superclasses direct-superclasses)))
    (setq args (list* :name name args))
    (let ((instance
            (cond ((null class) (apply #'make-instance mc args))
                  ((eq (%cls-metaclass class) mc) (apply #'reinitialize-instance class args))
                  (t (apply #'change-class class mc args)))))
      (setf (find-class name) instance))))

(defmethod shared-initialize :after ((class class) slot-names &rest initargs
                                     &key name direct-superclasses direct-slots direct-default-initargs documentation)
  (declare (ignore name direct-superclasses direct-slots direct-default-initargs documentation))
  (when (and (eq slot-names t) (not (member :direct-superclasses initargs)))
    (setq initargs (list* :direct-superclasses nil initargs)))
  (%initialize-class-options class initargs)
  (when (%can-finalize-p class)
    (col-mop::finalize-inheritance class)))

(defmethod reinitialize-instance :after ((class class) &rest args)
  (%invalidate-all-gf-caches)
  (%notify-dependents class args))

(defmethod change-class ((class class) (metaclass class) &rest args)
  (%svset class 11 metaclass)
  (%svset class 10 (%class-kind-for-metaclass metaclass))
  (apply #'reinitialize-instance class args))

(defgeneric col-mop::compute-effective-method (gf mc methods))
(defmethod col-mop::compute-effective-method ((gf generic-function) mc methods)
  (%effective-method-form gf (gethash mc *clos-combination-specs*) methods))

(defmacro %standard-method-function (function args next)
  `(let ((*%clos-current-args* ,args) (*%clos-next-methods* ,next))
     (apply ,function ,args)))

(defgeneric col-mop::make-method-lambda (gf method lambda-expr env))
(defmethod col-mop::make-method-lambda ((gf generic-function) (method standard-method) lambda-expr env)
  (declare (ignore gf method env))
  (values `(lambda (args next) (%standard-method-function ,lambda-expr args next)) nil))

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
                 col-mop::add-dependent col-mop::remove-dependent col-mop::map-dependents
                 col-mop::update-dependent col-mop::compute-discriminating-function
                 col-mop::find-method-combination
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

(setq *clos-standard-init-methods*
      (list (list #'allocate-instance (find-method #'allocate-instance nil (list *class-class*)))
            (cons #'initialize-instance (copy-list (svref (%gf-desc-of #'initialize-instance) 2)))
            (list #'shared-initialize
                  (find-method #'shared-initialize nil (list *class-standard-object* *class-t*))
                  (find-method #'shared-initialize nil (list *class-t* *class-t*)))))
(setq *clos-dispatch-protocols*
      (mapcar (lambda (gf)
                (let ((d (%gf-desc-of gf))) (cons d (first (svref d 2)))))
              (list #'col-mop::compute-applicable-methods-using-classes #'compute-applicable-methods
                    #'col-mop::compute-effective-method #'col-mop::generic-function-method-combination)))
(setq *clos-standard-make-methods*
      (list #'make-instance
            (find-method #'make-instance nil (list *class-class*))
            (find-method #'make-instance nil (list *class-symbol*))))
(setq *%clos-protocol-ready* t)
(setf (compiler-macro-function 'make-instance) #'%expand-literal-constructor)

(defun %find-class-site-miss (site name)
  (let ((generation *clos-dispatch-generation*) (class (find-class name)))
    (setf (car site) (cons generation class))
    class))

(setf (compiler-macro-function 'find-class)
      (lambda (form env)
        (declare (ignore env))
        (let ((name (second form)))
          (if (and (eq (car form) 'find-class) (= (length form) 2)
                   (consp name) (eq (car name) 'quote) (symbolp (second name)))
              `(let* ((site (load-time-value (list (cons nil nil)))) (entry (car site)))
                 (if (eq (car entry) *clos-dispatch-generation*)
                     (cdr entry)
                     (%find-class-site-miss site ,name)))
              form))))

(setf (compiler-macro-function 'class-of)
      (lambda (form env)
        (declare (ignore env))
        (if (and (eq (car form) 'class-of) (= (length form) 2))
            (let ((obj (gensym)) (layout (gensym)))
              `(let ((,obj ,(second form)))
                 (if (and (%instancep ,obj)
                          (let ((,layout (%inst-layout ,obj)))
                            (and (simple-vector-p ,layout) (= (%hdr-data ,layout) 19)
                                 (eq (%svref ,layout 0) :%clos-class))))
                     (%inst-layout ,obj)
                     (locally (declare (notinline class-of)) (class-of ,obj)))))
            form)))

(setf (compiler-macro-function 'class-name) #'%expand-gf-call)

(defmacro %variable-slot-access (instance name operation)
  (let ((obj (gensym)) (key (gensym)) (bucket (gensym)) (entry (gensym)) (table (gensym)))
    `(let* ((,obj ,instance) (,key ,name)
            (,table (load-time-value (make-array 64 :initial-element nil)))
            (,bucket (%ht-eq-index ,key 63))
            (,entry (%svref ,table ,bucket)))
       (unless (and ,entry (eq ,key (car ,entry)))
         (setq ,entry (cons ,key (list nil)))
         (%svset ,table ,bucket ,entry))
       (%cached-slot-access ,obj ,key (cdr ,entry) ,operation))))

(dolist (operator '(slot-value slot-boundp slot-exists-p slot-makunbound))
  (setf (compiler-macro-function operator)
        (lambda (form env)
          (declare (ignore env))
          (if (and (member (car form) '(slot-value slot-boundp slot-exists-p slot-makunbound)) (= (length form) 3))
              (let ((name (third form)) (op (case (car form) (slot-boundp :boundp) (slot-makunbound :makunbound) (slot-exists-p :exists) (t :read))))
                (if (and (consp name) (eq (car name) 'quote) (symbolp (second name)))
                    `(%cached-slot-access ,(second form) ,name (load-time-value (list nil)) ,op)
                    `(%variable-slot-access ,(second form) ,name ,op)))
              form))))

(define-setf-expander slot-value (instance name)
  (let ((obj (gensym)) (key (gensym)) (value (gensym)))
    (values (list obj key) (list instance name) (list value)
            (if (and (consp name) (eq (car name) 'quote) (symbolp (second name)))
                `(%cached-slot-access ,obj ,key (load-time-value (list nil)) :write ,value)
                `(funcall #'(setf slot-value) ,value ,obj ,key))
            `(slot-value ,obj ,key))))

(defun %compile-shared-initializer (fn obj names keys)
  (let* ((class (%inst-layout obj)) (layout (%inst-ref obj 1))
         (protocol (third *clos-standard-init-methods*))
         (d (%gf-desc-of fn))
         (primary nil) (afters nil) (args (loop for k in keys collect (gensym)))
         (instance (gensym)) (slots (gensym)) (writes nil))
    (when (and (eq fn (car protocol)) (%clos-class-p class) (eq layout (%cls-eslots class))
               (eq (%cls-metaclass class) *class-standard-class*)
               (not (%svref d 7)) (%standard-discriminator-p d) (null (%svref d 6))
               (equal (%svref d 13) '(standard)))
      (dolist (m (%compute-applicable-methods-internal d (list obj names) (list class (class-of names))))
        (cond ((member m (cdr protocol)) (setq primary t))
              ((equal (%inst-ref m 2) '(:after)) (push m afters))
              (t (return-from %compile-shared-initializer nil))))
      (unless primary (return-from %compile-shared-initializer nil))
      (dotimes (i (length layout))
        (let* ((sd (%svref layout i)) (index (and (%slot-def-p sd) (%svref sd 10)))
               (pos (and index (position-if (lambda (k) (member k (%svref sd 3))) keys))))
          (unless (typep index 'fixnum) (return-from %compile-shared-initializer nil))
          (cond (pos (push `(%svset ,slots ,index ,(nth pos args)) writes))
                ((and (%svref sd 5) (or (eq names t) (member (%svref sd 2) names)))
                 (unless (eq (%svref sd 5) (gethash (%svref sd 4) *literal-slot-initializers*))
                   (return-from %compile-shared-initializer nil))
                 (push `(when (eq (%svref ,slots ,index) *%clos-unbound-slot*)
                          (%svset ,slots ,index ',(%svref sd 4))) writes)))))
      (eval `(lambda (,instance ,@args)
               (let ((,slots (%inst-ref ,instance 0)))
                 ,@(nreverse writes)
                 ,@(loop for m in afters collect
                         `(funcall ',(%inst-ref m 8)
                                   (list ,instance ',names ,@(loop for k in keys for v in args append (list k v))) nil))
                 ,instance))))))

(defun %shared-initializer-entry (fn obj names keys)
  (let* ((generation *clos-dispatch-generation*) (layout (%inst-ref obj 1)) (class (%inst-layout obj))
         (emf (%compile-shared-initializer fn obj names keys)))
    (when (eq generation *clos-dispatch-generation*)
      (vector generation fn layout class emf))))

(setf (compiler-macro-function 'shared-initialize)
      (lambda (form env)
        (declare (ignore env))
        (let ((names (third form)) (plist (cdddr form)))
          (if (and (eq (car form) 'shared-initialize) (cddr form)
                   (or (member names '(nil t))
                       (and (consp names) (eq (car names) 'quote) (ignore-errors (list-length (second names)))))
                   (evenp (length plist)) (loop for p on plist by #'cddr always (keywordp (car p))))
              (let ((obj (gensym)) (fn (gensym)) (entry (gensym)) (table (gensym)) (i (gensym))
                    (args (loop for p on plist by #'cddr collect (gensym)))
                    (keys (loop for p on plist by #'cddr collect (car p))))
                `(let* ((,obj ,(second form)) ,@(loop for v in args for p on plist by #'cddr collect (list v (second p)))
                        (,fn #'shared-initialize)
                        (,entry
                          (when (and (%instancep ,obj) (%instance-class-layout-p (%inst-layout ,obj))
                                     (not *%clos-custom-svuc-p*))
                            (let* ((,table (load-time-value (make-array 32 :initial-element nil)))
                                   (,i (%fixnum-logand (%svref (%inst-layout ,obj) 9) 31))
                                   (,entry (%svref ,table ,i)))
                              (if (and ,entry (eq (%svref ,entry 0) *clos-dispatch-generation*)
                                       (eq (%svref ,entry 1) ,fn) (eq (%svref ,entry 2) (%inst-ref ,obj 1))
                                       (eq (%svref ,entry 3) (%inst-layout ,obj)))
                                  ,entry
                                  (%svset ,table ,i (%shared-initializer-entry ,fn ,obj ,names ',keys)))))))
                   (if (and ,entry (%svref ,entry 4)) (funcall (%svref ,entry 4) ,obj ,@args)
                       (funcall ,fn ,obj ,names ,@(loop for k in keys for v in args append (list k v))))))
              form))))

(defvar *standard-reinitializer*
  (list #'reinitialize-instance
        (find-method #'reinitialize-instance nil (list *class-standard-object*))
        (find-method #'reinitialize-instance nil (list *class-t*))))

(defun %reinitialize-slot-plan (obj keys)
  (when (and (%instancep obj) (not *%clos-custom-svuc-p*))
    (let ((cls (%inst-layout obj)) (generation *clos-dispatch-generation*))
      (when (and (%clos-class-p cls) (eq (%cls-metaclass cls) *class-standard-class*)
                 (null (svref (%gf-desc-of #'reinitialize-instance) 6))
                 (null (svref (%gf-desc-of #'shared-initialize) 6))
                 (%standard-init-methods-p *standard-reinitializer* (list obj) (list cls))
                 (%standard-init-methods-p (third *clos-standard-init-methods*)
                                           (list obj nil) (list cls (class-of nil))))
        (let ((indices nil) (layout (%cls-eslots cls)))
          (dolist (key keys)
            (let ((matches (remove-if-not (lambda (p) (eq key (car p))) (%cls-initargs cls))))
              (unless (and matches (null (cdr matches))) (return-from %reinitialize-slot-plan nil))
              (let ((idx (gethash (cdar matches) (%cls-slot-map cls))))
                (unless (and idx (not (member idx indices))) (return-from %reinitialize-slot-plan nil))
                (push idx indices))))
          (when (eq generation *clos-dispatch-generation*)
            (vector generation cls layout (coerce (nreverse indices) 'simple-vector))))))))

(setf (compiler-macro-function 'reinitialize-instance)
      (lambda (form env)
        (declare (ignore env))
        (let ((args (cddr form)))
          (if (and (eq (car form) 'reinitialize-instance) (cdr form) args (evenp (length args))
                   (loop for p on args by #'cddr always (keywordp (car p))))
              (let ((obj (gensym)) (site (gensym)) (plan (gensym))
                    (keys (loop for p on args by #'cddr collect (car p)))
                    (vars (loop for p on args by #'cddr collect (gensym))))
                `(let* ((,obj ,(second form))
                        ,@(loop for v in vars for p on args by #'cddr collect (list v (second p)))
                        (,site (load-time-value (list nil))) (,plan (car ,site)))
                   (unless (and ,plan (eq (%svref ,plan 0) *clos-dispatch-generation*)
                                (%instancep ,obj) (eq (%inst-layout ,obj) (%svref ,plan 1)))
                     (setq ,plan (%reinitialize-slot-plan ,obj ',keys))
                     (setf (car ,site) ,plan))
                   (if (and ,plan (not *%clos-custom-svuc-p*)
                            (%current-instance-layout-p ,obj (%svref ,plan 1) (%svref ,plan 2)))
                       (progn
                         ,@(loop for v in vars for i from 0 collect
                             `(%svset (%inst-ref ,obj 0) (%svref (%svref ,plan 3) ,i) ,v))
                         ,obj)
                       (locally (declare (notinline reinitialize-instance))
                         (reinitialize-instance ,obj ,@(loop for k in keys for v in vars append (list k v)))))))
              form))))

(defun %late-unary-entry (fn obj)
  (let ((gf (%gf-desc-of fn)) (generation *clos-dispatch-generation*))
    (when (and gf (%svref gf 10) (= (%svref gf 1) 1)
               (null (%svref gf 6)) (null (%svref gf 7)) (%standard-discriminator-p gf))
      (let* ((args (list obj)) (classes (list (class-of obj)))
             (methods (%compute-applicable-methods-internal gf args classes))
             (constant (and methods (equal (%svref gf 13) '(standard))
                            (every (lambda (m) (null (%inst-ref m 2))) methods)
                            (%inst-ref (first methods) 10)))
             (payload (cond (constant)
                            ((and methods (every (lambda (m) (functionp (%inst-ref m 9))) methods))
                             (%standard-effective-method gf args classes))
                            (t fn))))
        (when (eq generation *clos-dispatch-generation*)
          (vector generation fn (%inst-layout obj) payload))))))

(setf (compiler-macro-function 'funcall)
      (lambda (form env)
        (declare (ignore env))
        (let ((target (second form)))
          (if (and (= (length form) 3) (consp target) (eq (car target) 'quote)
                   (symbolp (second target)) (second target)
                   (or (not (fboundp (second target))) (gethash (second target) *clos-generic-functions*)))
              (let ((obj (gensym)) (fn (gensym)) (entry (gensym)) (site (gensym))
                    (index (gensym)) (layout (gensym)) (payload (gensym)))
                `(let* ((,obj ,(third form))
                        (,fn (let ((f (%sym-fn ,target)))
                               (if (%unboundp f) (%undefined-function-error ,target) f))))
                   (if (%instancep ,obj)
                       (let* ((,layout (%inst-layout ,obj))
                              (,index (if (and (simple-vector-p ,layout) (= (%hdr-data ,layout) 19)
                                               (eq (%svref ,layout 0) :%clos-class))
                                          (%fixnum-logand (%svref ,layout 9) 255)
                                          (%ht-eq-index ,layout 255)))
                              (,site (load-time-value (make-array 256 :initial-element nil)))
                              (,entry (%svref ,site ,index)))
                         (unless (and ,entry (eq (%svref ,entry 2) ,layout)
                                      (eq (%svref ,entry 0) *clos-dispatch-generation*)
                                      (eq (%svref ,entry 1) ,fn))
                           (if (and ,entry (eq (%svref ,entry 0) *clos-dispatch-generation*)
                                    (eq (%svref ,entry 1) ,fn))
                               (setq ,entry nil)
                               (progn
                                 (setq ,entry (or (%late-unary-entry ,fn ,obj)
                                                  (vector *clos-dispatch-generation* ,fn ,layout ,fn)))
                                 (%svset ,site ,index ,entry))))
                         (let ((,payload (if ,entry (%svref ,entry 3) ,fn)))
                           (if (consp ,payload) (car ,payload) (funcall ,payload ,obj))))
                       (funcall ,fn ,obj))))
              form))))
