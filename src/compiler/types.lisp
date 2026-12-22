;;;; Come On Lisp — Compiler Type System & Lattice
;;;; Used for type inference, specialization, unboxing, and declaration processing.

(in-package #:col-comp)

;;; Internal normalized type descriptors:
;;;   :bottom         - unreachable / empty type (CL NIL)
;;;   :top            - any Lisp value (CL T)
;;;   :null           - NIL only
;;;   :fixnum         - 63-bit signed fixnum
;;;   :integer        - fixnum or bignum
;;;   :s64 / :u64     - signed / unsigned 64-bit integer
;;;   (:matrix vector-type columns &optional rows) - simple rank-two array
;;;   (:shaped storage-type narrow-width dimensions &optional :view) - fixed-shape array
;;;   :double-float   - IEEE-754 double-float
;;;   :single-float   - IEEE-754 single-float
;;;   :float          - single-float or double-float
;;;   :real           - integer, ratio, or float
;;;   :number         - real or complex
;;;   :character      - Unicode character
;;;   :cons           - cons cell
;;;   :list           - cons or null
;;;   :symbol         - symbol (including NIL)
;;;   :function       - compiled function / closure
;;;   :simple-vector  - (simple-array t (*))
;;;   :vec-f64        - (simple-array double-float (*))
;;;   :vec-f32        - (simple-array single-float (*))
;;;   :checked-i64-vector - signed 64-bit storage inferred from construction, with checked indices
;;;   :vec-i64        - (simple-array fixnum (*)) or (simple-array (signed-byte 64) (*))
;;;   :vec-u64        - (simple-array (unsigned-byte 64) (*))
;;;   :vec-i32        - (simple-array (signed-byte 32) (*))
;;;   :vec-u32        - (simple-array (unsigned-byte 32) (*))
;;;   :vec-i8         - (simple-array (signed-byte 8) (*))
;;;   :vec-u8         - (simple-array (unsigned-byte 8) (*))
;;;   :simple-bstring - (simple-array base-char (*))
;;;   :simple-string  - (simple-array character (*))
;;;   :string         - any string
;;;   :simple-bit-vec - (simple-array bit (*))
;;;   :vector         - any 1D array
;;;   :array          - any array
;;;   :instance       - struct or CLOS instance
;;;   :hash-table     - hash table
;;;   :package        - package
;;;   :stream         - stream

(defun parse-int-interval-bounds (spec)
  "Extract inclusive (values lo hi) from an (INTEGER raw-lo raw-hi) type specifier."
  (let* ((raw-lo (second spec))
         (raw-hi (third spec))
         (lo (if (and (consp raw-lo) (integerp (car raw-lo)) (null (cdr raw-lo)))
                 (1+ (car raw-lo)) raw-lo))
         (hi (if (and (consp raw-hi) (integerp (car raw-hi)) (null (cdr raw-hi)))
                 (1- (car raw-hi)) raw-hi)))
    (values lo hi)))

(defun cl-type-nonneg-float-p (spec)
  "Return T if CL type specifier SPEC is a float subtype bounded below by >= 0."
  #+col
  (when (and (boundp 'cl-user::*deftype-expanders*)
             (gethash (if (consp spec) (car spec) spec) cl-user::*deftype-expanders*))
    (setq spec (cl-user::%expand-deftype spec)))
  (when (and (consp spec)
             (member (car spec) '(double-float long-float single-float short-float float))
             (cdr spec))
    (let ((lo (second spec)))
      (or (and (realp lo) (>= lo 0))
          (and (consp lo) (null (cdr lo)) (realp (car lo)) (>= (car lo) 0))))))

(defun cl-type-int-interval (spec)
  "Extract inclusive integer interval (values lo hi) from SPEC, where LO or HI may be NIL (unbounded)."
  #+col
  (when (and (boundp 'cl-user::*deftype-expanders*)
             (gethash (if (consp spec) (car spec) spec) cl-user::*deftype-expanders*))
    (setq spec (cl-user::%expand-deftype spec)))
  (let ((fmin (- (ash 1 62)))
        (fmax (1- (ash 1 62))))
    (cond
      ((eq spec 'bit) (values 0 1))
      ((eq spec 'fixnum) (values fmin fmax))
      ((eq spec 'unsigned-byte) (values 0 nil))
      ((not (consp spec)) (values nil nil))
      (t
       (case (car spec)
         (integer
          (multiple-value-bind (lo hi) (parse-int-interval-bounds spec)
            (values (and (integerp lo) lo) (and (integerp hi) hi))))
         (mod
          (let ((n (second spec)))
            (if (and (integerp n) (>= n 1))
                (values 0 (1- n)) (values nil nil))))
         (unsigned-byte
          (let ((bits (second spec)))
            (cond
              ((and (integerp bits) (>= bits 1)) (values 0 (1- (ash 1 bits))))
              ((or (null (cdr spec)) (eq bits '*)) (values 0 nil))
              (t (values nil nil)))))
         (signed-byte
          (let ((bits (second spec)))
            (if (and (integerp bits) (>= bits 1))
                (let ((half (ash 1 (1- bits))))
                  (values (- half) (1- half)))
                (values nil nil))))
         (eql
          (let ((x (second spec)))
            (if (integerp x) (values x x) (values nil nil))))
         (member
          (let ((elts (cdr spec)))
            (if (and elts (every #'integerp elts))
                (let ((lo (first elts)) (hi (first elts)))
                  (dolist (x (cdr elts) (values lo hi))
                    (when (< x lo) (setf lo x))
                    (when (> x hi) (setf hi x))))
                (values nil nil))))
         (and
          (let ((lo nil) (hi nil))
            (dolist (sub (cdr spec))
              (multiple-value-bind (slo shi) (cl-type-int-interval sub)
                (when slo (setf lo (if lo (max lo slo) slo)))
                (when shi (setf hi (if hi (min hi shi) shi)))))
            (values lo hi)))
         (t (values nil nil)))))))

(defun cl-type-fixnum-bounds (spec)
  "If CL type specifier SPEC is a bounded fixnum subtype, return (values lo hi), else (values nil nil)."
  (when (eq spec 'fixnum)
    (return-from cl-type-fixnum-bounds (values nil nil)))
  (let ((fmin (- (ash 1 62)))
        (fmax (1- (ash 1 62))))
    (multiple-value-bind (lo hi) (cl-type-int-interval spec)
      (if (and lo hi (<= fmin lo hi fmax)
               (not (and (= lo fmin) (= hi fmax))))
          (values lo hi)
          (values nil nil)))))

(defun cl-type-u64-bounds (spec)
  "If CL type specifier SPEC is a bounded unsigned 64-bit subtype (above fixnum range), return (values lo hi)."
  (multiple-value-bind (lo hi) (cl-type-int-interval spec)
    (if (and lo hi (<= 0 lo hi #xffffffffffffffff)
             (> hi (1- (ash 1 62))))
        (values lo hi)
        (values nil nil))))

(defun upgrade-int-range-vec-type (lo hi)
  "Map an integer element-type range [LO, HI] to its upgraded COL 1D simple-array compiler type."
  (cond
    ((> lo hi) :array)
    ((>= lo 0)
     (cond ((<= hi 1) :simple-bit-vec)
           ((<= hi 3) :vec-u2)
           ((<= hi 127) :vec-u7-header)
           ((<= hi 255) :vec-u8)
           ((<= hi 32767) :vec-u15-header)
           ((<= hi 65535) :vec-u16)
           ((<= hi #x7fffffff) :vec-u31-header)
           ((<= hi #xffffffff) :vec-u32)
           ((<= hi #x7fffffffffffffff) :vec-u63-header)
           ((<= hi #xffffffffffffffff) :vec-u64)
           (t :simple-vector)))
    ((and (>= lo -128) (<= hi 127)) :vec-i8)
    ((and (>= lo -32768) (<= hi 32767)) :vec-i16)
    ((and (>= lo -2147483648) (<= hi 2147483647)) :vec-i32)
    ((and (>= lo -9223372036854775808) (<= hi 9223372036854775807)) :vec-i64)
    (t :simple-vector)))

;;; Canonical descriptor table for the 17 specialized 1D vector / array element kinds.
;;; Each entry is #(key vec-type arr1-type wt shift esz cl-spec elem-type lo hi).
(defparameter *vec-elem-specs*
  (list
   #(:t     :simple-vector  :arr1-sv   8  3  8  t                     :top          nil nil)
   #(:bchar :simple-bstring nil        9  0  1  base-char             :character    nil nil)
   #(:char  :simple-string  nil       10  2  4  character             :character    nil nil)
   #(:bit   :simple-bit-vec :arr1-bit 11  0  1  bit                   :fixnum       0 1)
   #(:f64   :vec-f64        :arr1-f64 12  3  8  double-float          :double-float nil nil)
   #(:f32   :vec-f32        :arr1-f32 13  2  4  single-float          :single-float nil nil)
   #(:i64   :vec-i64        :arr1-i64 14  3  8  (signed-byte 64)      :s64          nil nil)
   #(:u64   :vec-u64        :arr1-u64 15  3  8  (unsigned-byte 64)    :u64          nil nil)
   #(:i32   :vec-i32        :arr1-i32 16  2  4  (signed-byte 32)      :fixnum       -2147483648 2147483647)
   #(:u32   :vec-u32        :arr1-u32 17  2  4  (unsigned-byte 32)    :fixnum       0 4294967295)
   #(:i8    :vec-i8         :arr1-i8  18  0  1  (signed-byte 8)       :fixnum       -128 127)
   #(:u8    :vec-u8         :arr1-u8  19  0  1  (unsigned-byte 8)     :fixnum       0 255)
   #(:i16   :vec-i16        :arr1-i16 30  1  2  (signed-byte 16)      :fixnum       -32768 32767)
   #(:u16   :vec-u16        :arr1-u16 31  1  2  (unsigned-byte 16)    :fixnum       0 65535)
   #(:u2    :vec-u2         :arr1-u2  32  0  1  (unsigned-byte 2)     :fixnum       0 3)
   #(:c128  :vec-c128       :arr1-c128 33 4 16  (complex double-float) :complex-f64 nil nil)
   #(:c64   :vec-c64        :arr1-c64 34  3  8  (complex single-float) :complex-f32 nil nil)))

(defparameter *vec-spec-by-key* (make-hash-table :test 'eq))
(defparameter *vec-spec-by-type* (make-hash-table :test 'eq))
(defparameter *vec-spec-by-wt* (make-hash-table :test 'eql))

(dolist (sp *vec-elem-specs*)
  (setf (gethash (svref sp 0) *vec-spec-by-key*) sp
        (gethash (svref sp 1) *vec-spec-by-type*) sp
        (gethash (svref sp 3) *vec-spec-by-wt*) sp)
  (when (svref sp 2)
    (setf (gethash (svref sp 2) *vec-spec-by-type*) sp)))
(setf (gethash :checked-i64-vector *vec-spec-by-type*) (gethash :i64 *vec-spec-by-key*)
      (gethash :checked-u8-vector *vec-spec-by-type*) (gethash :u8 *vec-spec-by-key*))

(defun vec-elem-spec (k) (gethash k *vec-spec-by-type*))
(defun vec-elem-spec-by-key (k) (gethash k *vec-spec-by-key*))
(defun vec-elem-spec-by-wt (wt) (gethash wt *vec-spec-by-wt*))

(defun simple-1d-vec-type-p (ty)
  (let ((sp (gethash ty *vec-spec-by-type*)))
    (and sp (eq ty (svref sp 1)))))

(defun narrow-vec-storage-info (kind)
  "For a narrow-width header vector type, return (values storage-kind width arr1-type)."
  (case kind
    (:vec-u7-header  (values :vec-u8  7  :arr1-u7))
    (:vec-u15-header (values :vec-u16 15 :arr1-u15))
    (:vec-u31-header (values :vec-u32 31 :arr1-u31))
    (:vec-u63-header (values :vec-u64 63 :arr1-u63))))

(defun narrow-arr1-info (kind)
  "For a narrow-width 1D array type (:arr1-u7/u15/u31/u63), return (values backing-wt shift width)."
  (case kind
    (:arr1-u7  (values 19 0 7))
    (:arr1-u15 (values 31 1 15))
    (:arr1-u31 (values 17 2 31))
    (:arr1-u63 (values 15 3 63))))

(defun arr1-vec-type-p (ty)
  (or (member ty '(:arr1-u7 :arr1-u15 :arr1-u31 :arr1-u63))
      (let ((sp (gethash ty *vec-spec-by-type*)))
        (and sp (svref sp 2) (eq ty (svref sp 2))))))

(defun simple-vec-to-arr1-type (skind)
  (or (nth-value 2 (narrow-vec-storage-info skind))
      (let ((sp (gethash skind *vec-spec-by-type*)))
        (and sp (eq skind (svref sp 1)) (svref sp 2)))
      :vector))

(defun vec-type-to-arr1-kind (kind)
  (or (nth-value 2 (narrow-vec-storage-info kind))
      (let ((sp (gethash kind *vec-spec-by-type*)))
        (and sp (eq kind (svref sp 1)) (svref sp 2)))))

(defun cl-elem-type-to-vec-key (q)
  "Map a quoted CL element-type specifier Q to its *vec-elem-specs* key, or NIL."
  (cond
    ((eq q t) :t)
    ((eq q 'fixnum) :i64)
    ((member q '(base-char standard-char)) :bchar)
    (t (dolist (sp *vec-elem-specs*)
         (when (equal q (svref sp 6))
           (return (svref sp 0)))))))

(defun array-elem-kind-valid-p (kind)
  (and kind (not (member kind '(:array :vector)))))

(defun parse-cl-type (spec)
  "Normalize a CL type specifier into an internal compiler type keyword."
  #+col
  (when (and (boundp 'cl-user::*deftype-expanders*)
             (gethash (if (consp spec) (car spec) spec) cl-user::*deftype-expanders*))
    (setq spec (cl-user::%expand-deftype spec)))
  (cond
    ((null spec) :bottom)
    ((eq spec t) :top)
    ((symbolp spec)
     (case spec
       (null :null)
       ((fixnum bit) :fixnum)
       ((integer bignum signed-byte unsigned-byte) :integer)
       ((double-float long-float) :double-float)
       ((single-float short-float) :single-float)
       (float :float)
       ((real rational ratio) :real)
       ((number complex) :number)
       ((character base-char standard-char) :character)
       (cons :cons)
       (list :list)
       ((symbol keyword boolean) :symbol)
       ((function compiled-function) :function)
       (simple-vector :simple-vector)
       (simple-base-string :simple-bstring)
       (simple-string :any-simple-string)
       ((base-string string) :string)
       (simple-bit-vector :simple-bit-vec)
       (bit-vector :arr1-bit)
       (vector :vector)
       ((simple-array array) :array)
       (hash-table :hash-table)
       (package :package)
       (stream :stream)
       (t
        #+col
        (let ((info (and (boundp 'cl-user::*col-struct-info*)
                         (gethash spec cl-user::*col-struct-info*))))
          (if (and info (null (fifth info))) (list :structure spec) :top))
        #-col :top)))
    ((consp spec)
     (case (car spec)
       (integer
        (multiple-value-bind (lo hi) (parse-int-interval-bounds spec)
          (if (and (integerp lo) (integerp hi))
              (cond ((> lo hi) :bottom)
                    ((and (>= lo (- (ash 1 62))) (<= hi (1- (ash 1 62)))) :fixnum)
                    ((and (>= lo (- (ash 1 63))) (<= hi (1- (ash 1 63)))) :s64)
                    ((and (>= lo 0) (<= hi (1- (ash 1 64)))) :u64)
                    (t :integer))
              :integer)))
       (cons :cons)
       (mod (let ((n (second spec)))
              (cond ((and (integerp n) (<= n (ash 1 62))) :fixnum)
                    ((and (integerp n) (<= n (ash 1 64))) :u64)
                    (t :integer))))
       (signed-byte
        (let ((bits (second spec)))
          (cond ((eql bits 64) :s64) ((and (integerp bits) (<= bits 63)) :fixnum) (t :integer))))
       (unsigned-byte
        (let ((bits (second spec)))
          (cond ((member bits '(63 64)) :u64) ((and (integerp bits) (<= 1 bits 62)) :fixnum) (t :integer))))
       (complex (case (second spec)
                  ((double-float long-float) :complex-f64)
                  ((single-float short-float) :complex-f32)
                  (t :number)))
       ((double-float long-float) :double-float)
       ((single-float short-float) :single-float)
       (float :float)
       (real :real)
       (simple-array
        (let ((et (second spec)) (dims (third spec)))
          (if (or (eql dims 1) (and (consp dims) (= (length dims) 1)))
              (cond
                ((eq et t) :simple-vector)
                ((eq et '*) :vector)
                ((equal (parse-cl-type et) :double-float) :vec-f64)
                ((equal (parse-cl-type et) :single-float) :vec-f32)
                ((eq et 'fixnum) :vec-i64)
                ((and (consp et) (eq (car et) 'unsigned-byte) (integerp (second et)) (<= 1 (second et) 64))
                 (upgrade-int-range-vec-type 0 (1- (ash 1 (second et)))))
                ((and (consp et) (eq (car et) 'signed-byte) (integerp (second et)) (<= 1 (second et) 64))
                 (let ((half (ash 1 (1- (second et)))))
                   (upgrade-int-range-vec-type (- half) (1- half))))
                ((and (consp et) (eq (car et) 'mod) (integerp (second et)) (> (second et) 0))
                 (upgrade-int-range-vec-type 0 (1- (second et))))
                ((and (consp et) (eq (car et) 'integer))
                 (multiple-value-bind (lo hi) (parse-int-interval-bounds et)
                   (if (and (integerp lo) (integerp hi))
                       (upgrade-int-range-vec-type lo hi)
                       :simple-vector)))
                ((member et '(base-char standard-char)) :simple-bstring)
                ((eq et 'character) :simple-string)
                ((equal et '(complex double-float)) :vec-c128)
                ((equal et '(complex single-float)) :vec-c64)
                ((eq et 'bit) :simple-bit-vec)
                (t :array))
              (if (and (cddr spec) (or (null dims) (eql dims 0)))
                  (let ((kind (parse-cl-type (list 'simple-array et '(*)))))
                    (multiple-value-bind (storage width) (narrow-vec-storage-info kind)
                      (cond ((not (array-elem-kind-valid-p kind)) :array)
                            (storage (list :shaped storage width :0d))
                            (t (list :shaped kind 0 :0d)))))
                  (let* ((axes (if (typep dims '(integer 2 63)) (make-list dims :initial-element '*) dims))
                         (kind (and (consp axes) (consp (cdr axes)) (ignore-errors (list-length axes))
                                    (every (lambda (d) (or (typep d '(integer 0 *)) (eq d '*))) axes)
                                    (parse-cl-type (list 'simple-array et '(*))))))
                    (multiple-value-bind (storage width) (narrow-vec-storage-info kind)
                      (cond ((not (array-elem-kind-valid-p kind)) :array)
                            (storage (list :shaped storage width axes))
                            ((null (cddr axes)) (list :matrix kind (second axes) (first axes)))
                            (t (list :shaped kind 0 axes)))))))))
       (simple-vector :simple-vector)
       (simple-base-string :simple-bstring)
       (simple-string :any-simple-string)
       ((base-string string) :string)
       (simple-bit-vector :simple-bit-vec)
       (bit-vector :arr1-bit)
       (vector (if (cdr spec) (parse-cl-type (list 'array (second spec) '(*))) :vector))
       (array
        (let ((et (second spec)) (dims (third spec)))
          (cond
            ((and (cddr spec) (or (null dims) (eql dims 0)))
             (let ((kind (parse-cl-type (list 'simple-array et '(*)))))
               (multiple-value-bind (storage width) (narrow-vec-storage-info kind)
                 (cond ((not (array-elem-kind-valid-p kind)) :array)
                       (storage (list :shaped storage width :0d :view))
                       (t (list :shaped kind 0 :0d :view))))))
            ((or (eql dims 1) (and (consp dims) (= (length dims) 1)))
             (simple-vec-to-arr1-type (parse-cl-type (list 'simple-array et '(*)))))
            ((or (member dims '(2 3 4))
                 (and (consp dims) (member (ignore-errors (list-length dims)) '(2 3 4))
                      (every (lambda (d) (or (typep d '(integer 0 *)) (eq d '*))) dims)))
             (let* ((rank (if (integerp dims) dims (length dims)))
                    (axes (if (integerp dims) (make-list rank :initial-element '*) dims))
                    (kind (parse-cl-type (list 'simple-array et '(*)))))
               (if (not (array-elem-kind-valid-p kind))
                   :array
                   (ecase rank
                     (2 (list :arr2 kind (second axes) (first axes)))
                     (3 (list :arr3 kind (first axes) (second axes) (third axes)))
                     (4 (list :arr4 kind (first axes) (second axes) (third axes) (fourth axes)))))))
            (t :array))))
       (member (reduce #'type-join (mapcar #'type-of-literal (cdr spec)) :initial-value :bottom))
       (eql (type-of-literal (second spec)))
       (and (reduce #'type-meet (mapcar #'parse-cl-type (cdr spec)) :initial-value :top))
       (or (reduce #'type-join (mapcar #'parse-cl-type (cdr spec)) :initial-value :bottom))
       (values (parse-cl-type (second spec)))
       (t :top)))
    (t :top)))

(defun type-of-literal (obj)
  (cond
    ((null obj) :null)
    ((integerp obj)
     (if (<= (- (ash 1 62)) obj (1- (ash 1 62))) :fixnum :integer))
    ((and (complexp obj) (typep (realpart obj) 'double-float)) :complex-f64)
    ((and (complexp obj) (typep (realpart obj) 'single-float)) :complex-f32)
    ((typep obj 'double-float) :double-float)
    ((typep obj 'single-float) :single-float)
    ((characterp obj) :character)
    ((symbolp obj) :symbol)
    ((consp obj) :cons)
    ((typep obj 'simple-base-string) :simple-bstring)
    ((typep obj 'simple-string) :simple-string)
    ((stringp obj) :string)
    ((simple-vector-p obj) :simple-vector)
    (t :top)))

(defun type-subtypep (a b)
  "Is internal compiler type A a subtype of B?"
  (or (eq a :bottom)
      (eq b :top)
      (eq a b)
      (and (consp a) (member (first a) '(:structure :matrix :shaped :arr2 :arr3 :arr4)) (equal a b))
      (and (consp b) (eq (first b) :arr2) (consp a) (member (first a) '(:matrix :arr2))
           (eq (second a) (second b))
           (or (eq (third b) '*) (eql (third a) (third b)))
           (or (eq (fourth b) '*) (eql (fourth a) (fourth b))))
      (and (consp b) (eq (first b) :arr3) (consp a)
           (or (and (eq (first a) :arr3)
                    (eq (second a) (second b))
                    (or (eq (third b) '*) (eql (third a) (third b)))
                    (or (eq (fourth b) '*) (eql (fourth a) (fourth b)))
                    (or (eq (fifth b) '*) (eql (fifth a) (fifth b))))
               (and (eq (first a) :shaped)
                    (eq (second a) (second b))
                    (consp (fourth a)) (consp (cdr (fourth a)))
                    (consp (cddr (fourth a))) (null (cdddr (fourth a)))
                    (or (eq (third b) '*) (eql (first (fourth a)) (third b)))
                    (or (eq (fourth b) '*) (eql (second (fourth a)) (fourth b)))
                    (or (eq (fifth b) '*) (eql (third (fourth a)) (fifth b))))))
      (and (consp b) (eq (first b) :arr4) (consp a)
           (or (and (eq (first a) :arr4)
                    (eq (second a) (second b))
                    (every (lambda (da db) (or (eq db '*) (eql da db))) (cddr a) (cddr b)))
               (and (eq (first a) :shaped)
                    (eq (second a) (second b))
                    (= (length (fourth a)) 4)
                    (every (lambda (da db) (or (eq db '*) (eql da db))) (fourth a) (cddr b)))))
      (case b
        (:integer (member a '(:fixnum :s64 :u64)))
        (:s64 (eq a :fixnum))
        (:float (member a '(:double-float :single-float)))
        (:real (member a '(:fixnum :s64 :u64 :integer :double-float :single-float :float)))
        (:number (member a '(:complex-f64 :complex-f32 :fixnum :s64 :u64 :integer :double-float :single-float :float :real)))
        (:list (member a '(:null :cons)))
        (:symbol (eq a :null))
        (:instance (and (consp a) (eq (car a) :structure)))
        (:any-simple-string (member a '(:simple-bstring :simple-string)))
        (:string (member a '(:simple-bstring :simple-string :any-simple-string)))
        (:vector (or (and (symbolp a) (gethash a *vec-spec-by-type*))
                     (member a '(:any-simple-string :string
                                 :vec-u7-header :vec-u15-header :vec-u31-header :vec-u63-header
                                 :arr1-u7 :arr1-u15 :arr1-u31 :arr1-u63))))
        (:array (or (type-subtypep a :vector) (and (consp a) (member (car a) '(:matrix :shaped :arr2 :arr3 :arr4))) (eq a :array)))
        (t (or (and (symbolp a) (eq b (nth-value 2 (narrow-vec-storage-info a))))
               (let ((sb (and (symbolp b) (gethash b *vec-spec-by-type*))))
                 (and sb (eq b (svref sb 2))
                      (let ((sa (and (symbolp a) (gethash a *vec-spec-by-type*))))
                        (and sa (eq sa sb) (not (eq a b)))))))))))

(defun type-join (a b)
  "Least upper bound of compiler types A and B."
  (cond
    ((eq a :bottom) b)
    ((eq b :bottom) a)
    ((type-subtypep a b) b)
    ((type-subtypep b a) a)
    ((and (type-subtypep a :integer) (type-subtypep b :integer)) :integer)
    ((and (type-subtypep a :float) (type-subtypep b :float)) :float)
    ((and (type-subtypep a :real) (type-subtypep b :real)) :real)
    ((and (type-subtypep a :number) (type-subtypep b :number)) :number)
    ((and (type-subtypep a :list) (type-subtypep b :list)) :list)
    ((and (type-subtypep a :instance) (type-subtypep b :instance)) :instance)
    ((and (type-subtypep a :any-simple-string) (type-subtypep b :any-simple-string)) :any-simple-string)
    ((and (type-subtypep a :string) (type-subtypep b :string)) :string)
    ((and (type-subtypep a :vector) (type-subtypep b :vector)) :vector)
    ((and (type-subtypep a :array) (type-subtypep b :array)) :array)
    (t :top)))

(defun type-meet (a b)
  "Greatest lower bound of compiler types A and B."
  (cond
    ((type-subtypep a b) a)
    ((type-subtypep b a) b)
    (t :bottom)))

(defun type-preferred-rep (ty)
  "Preferred machine representation for compiler type TY."
  (case ty
    ((:u64 :s64 :fixnum) :i64)
    (:double-float :f64)
    (:single-float :f32)
    (t :tagged)))

(defun specialized-vec-element-type (vec-ty)
  (let ((sp (and (symbolp vec-ty) (gethash vec-ty *vec-spec-by-type*))))
    (cond
      (sp (svref sp 7))
      ((member vec-ty '(:vec-u7-header :vec-u15-header :vec-u31-header :arr1-u7 :arr1-u15 :arr1-u31)) :fixnum)
      ((member vec-ty '(:vec-u63-header :arr1-u63)) :u64)
      ((member vec-ty '(:any-simple-string :arr1-char :arr1-bchar)) :character)
      (t :top))))

(defun specialized-vec-element-bounds (vty)
  (let ((sp (and (symbolp vty) (gethash vty *vec-spec-by-type*))))
    (cond
      ((and sp (svref sp 8)) (values (svref sp 8) (svref sp 9)))
      ((member vty '(:vec-u7-header :arr1-u7)) (values 0 127))
      ((member vty '(:vec-u15-header :arr1-u15)) (values 0 32767))
      ((member vty '(:vec-u31-header :arr1-u31)) (values 0 #x7fffffff))
      ((member vty '(:vec-u63-header :arr1-u63)) (values 0 #x7fffffffffffffff)))))
