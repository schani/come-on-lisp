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

(defun cl-type-fixnum-bounds (spec)
  "If CL type specifier SPEC is a bounded fixnum subtype, return (values lo hi), else (values nil nil)."
  #+col
  (when (and (boundp 'cl-user::*deftype-expanders*)
             (gethash (if (consp spec) (car spec) spec) cl-user::*deftype-expanders*))
    (setq spec (cl-user::%expand-deftype spec)))
  (let ((fmin (- (ash 1 62)))
        (fmax (1- (ash 1 62))))
    (cond
      ((eq spec 'bit) (values 0 1))
      ((not (consp spec)) (values nil nil))
      (t
       (case (car spec)
         (integer
          (multiple-value-bind (lo hi) (parse-int-interval-bounds spec)
            (if (and (integerp lo) (integerp hi) (<= fmin lo hi fmax))
                (values lo hi) (values nil nil))))
         (mod
          (let ((n (second spec)))
            (if (and (integerp n) (<= 1 n (ash 1 62)))
                (values 0 (1- n)) (values nil nil))))
         (unsigned-byte
          (let ((bits (second spec)))
            (if (and (integerp bits) (<= 1 bits 62))
                (values 0 (1- (ash 1 bits))) (values nil nil))))
         (signed-byte
          (let ((bits (second spec)))
            (if (and (integerp bits) (<= 1 bits 63))
                (let ((half (ash 1 (1- bits))))
                  (values (- half) (1- half)))
                (values nil nil))))
         (eql
          (let ((x (second spec)))
            (if (and (integerp x) (<= fmin x fmax))
                (values x x) (values nil nil))))
         (member
          (let ((elts (cdr spec)))
            (if (and elts (every (lambda (x) (and (integerp x) (<= fmin x fmax))) elts))
                (let ((lo (first elts)) (hi (first elts)))
                  (dolist (x (cdr elts) (values lo hi))
                    (when (< x lo) (setf lo x))
                    (when (> x hi) (setf hi x))))
                (values nil nil))))
         (and
          (let ((lo nil) (hi nil))
            (dolist (sub (cdr spec))
              (multiple-value-bind (slo shi) (cl-type-fixnum-bounds sub)
                (when (and slo shi)
                  (setf lo (if lo (max lo slo) slo)
                        hi (if hi (min hi shi) shi)))))
            (if (and lo hi (<= lo hi)) (values lo hi) (values nil nil))))
         (t (values nil nil)))))))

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

(defun simple-vec-to-arr1-type (skind)
  (case skind
    (:simple-vector :arr1-sv)
    (:vec-f64 :arr1-f64) (:vec-f32 :arr1-f32)
    (:vec-u32 :arr1-u32) (:vec-i32 :arr1-i32)
    (:vec-u16 :arr1-u16) (:vec-i16 :arr1-i16)
    (:vec-u8  :arr1-u8)  (:vec-i8  :arr1-i8)
    (:vec-u2  :arr1-u2)
    (:vec-i64 :arr1-i64) (:vec-u64 :arr1-u64)
    (:vec-c128 :arr1-c128) (:vec-c64 :arr1-c64)
    (:simple-bit-vec :arr1-bit)
    (t :vector)))

(defun array-elem-kind-valid-p (kind)
  (and kind (not (member kind '(:array :vector :vec-u7-header :vec-u15-header :vec-u31-header :vec-u63-header)))))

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
          (cond ((eql bits 64) :u64) ((and (integerp bits) (<= bits 62)) :fixnum) (t :integer))))
       (complex (case (second spec)
                  ((double-float long-float) :complex-f64)
                  ((single-float short-float) :complex-f32)
                  (t :number)))
       (double-float :double-float)
       (single-float :single-float)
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
              (let* ((axes (if (typep dims '(integer 2 63)) (make-list dims :initial-element '*) dims))
                     (kind (and (consp axes) (consp (cdr axes)) (ignore-errors (list-length axes))
                                (every (lambda (d) (or (typep d '(integer 0 *)) (eq d '*))) axes)
                                (parse-cl-type (list 'simple-array et '(*))))))
                (cond ((not (array-elem-kind-valid-p kind)) :array)
                      ((null (cddr axes)) (list :matrix kind (second axes) (first axes)))
                      (t (list :shaped kind 0 axes)))))))
       (simple-vector :simple-vector)
       (simple-base-string :simple-bstring)
       (simple-string :any-simple-string)
       (string :string)
       (simple-bit-vector :simple-bit-vec)
       (bit-vector :arr1-bit)
       (vector (if (cdr spec) (parse-cl-type (list 'array (second spec) '(*))) :vector))
       (array
        (let ((et (second spec)) (dims (third spec)))
          (cond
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
        (:any-simple-string (member a '(:simple-bstring :simple-string)))
        (:string (member a '(:simple-bstring :simple-string :any-simple-string)))
        (:arr1-sv (eq a :simple-vector))
        (:arr1-f64 (eq a :vec-f64))
        (:arr1-f32 (eq a :vec-f32))
        (:arr1-u32 (eq a :vec-u32))
        (:arr1-i32 (eq a :vec-i32))
        (:arr1-u16 (eq a :vec-u16))
        (:arr1-i16 (eq a :vec-i16))
        (:arr1-u8  (member a '(:vec-u8 :checked-u8-vector)))
        (:arr1-i8  (eq a :vec-i8))
        (:arr1-u2  (eq a :vec-u2))
        (:arr1-i64 (member a '(:vec-i64 :checked-i64-vector)))
        (:arr1-u64 (eq a :vec-u64))
        (:arr1-c128 (eq a :vec-c128))
        (:arr1-c64 (eq a :vec-c64))
        (:arr1-bit (eq a :simple-bit-vec))
        (:vector (member a '(:simple-vector :arr1-sv :vec-c64 :vec-f64 :vec-f32
                             :arr1-f64 :arr1-f32 :arr1-u32 :arr1-i32 :arr1-u16 :arr1-i16
                             :arr1-u8 :arr1-i8 :arr1-u2 :arr1-i64 :arr1-u64 :arr1-c128 :arr1-c64 :arr1-bit
                             :vec-i64 :vec-u64 :vec-i32 :vec-u32 :vec-i8 :vec-u8
                             :simple-bstring :simple-string :any-simple-string :string :simple-bit-vec :checked-i64-vector :checked-u8-vector
                             :vec-i16 :vec-u16 :vec-u2 :vec-c128)))
        (:array (or (type-subtypep a :vector) (and (consp a) (member (car a) '(:matrix :shaped :arr2 :arr3 :arr4))) (eq a :array)))
        (t nil))))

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
  (case vec-ty
    (:simple-vector :top)
    (:arr1-sv :top)
    (:vec-f64 :double-float)
    (:vec-f32 :single-float)
    (:arr1-f64 :double-float)
    (:arr1-f32 :single-float)
    ((:arr1-u32 :arr1-i32 :arr1-u16 :arr1-i16 :arr1-u8 :arr1-i8 :arr1-u2 :arr1-bit) :fixnum)
    (:arr1-i64 :s64)
    (:arr1-u64 :u64)
    (:arr1-c128 :complex-f64)
    (:arr1-c64 :complex-f32)
    ((:vec-i64 :checked-i64-vector) :s64)
    ((:vec-u63-header :vec-u64) :u64)
    ((:vec-i16 :vec-u16 :vec-u2) :fixnum)
    (:vec-c128 :complex-f64)
    (:vec-c64 :complex-f32)
    (:vec-i32 :fixnum)
    ((:vec-u7-header :vec-u15-header :vec-u31-header :vec-u32) :fixnum)
    (:vec-i8 :fixnum)
    ((:vec-u8 :checked-u8-vector) :fixnum)
    (:simple-bstring :character)
    (:simple-string :character)
    (:any-simple-string :character)
    (:simple-bit-vec :fixnum)
    (t :top)))
