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
          (let* ((raw-lo (second spec))
                 (raw-hi (third spec))
                 (lo (if (and (consp raw-lo) (integerp (car raw-lo)) (null (cdr raw-lo)))
                         (1+ (car raw-lo)) raw-lo))
                 (hi (if (and (consp raw-hi) (integerp (car raw-hi)) (null (cdr raw-hi)))
                         (1- (car raw-hi)) raw-hi)))
            (if (and (integerp lo) (integerp hi) (<= fmin lo hi fmax))
                (values lo hi)
                (values nil nil))))
         (mod
          (let ((n (second spec)))
            (if (and (integerp n) (<= 1 n (ash 1 62)))
                (values 0 (1- n))
                (values nil nil))))
         (unsigned-byte
          (let ((bits (second spec)))
            (if (and (integerp bits) (<= 1 bits 62))
                (values 0 (1- (ash 1 bits)))
                (values nil nil))))
         (signed-byte
          (let ((bits (second spec)))
            (if (and (integerp bits) (<= 1 bits 63))
                (let ((half (ash 1 (1- bits))))
                  (values (- half) (1- half)))
                (values nil nil))))
         (eql
          (let ((x (second spec)))
            (if (and (integerp x) (<= fmin x fmax))
                (values x x)
                (values nil nil))))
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
            (if (and lo hi (<= lo hi))
                (values lo hi)
                (values nil nil))))
         (t (values nil nil)))))))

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
       (fixnum :fixnum)
       (bit :fixnum)
       (integer :integer)
       (bignum :integer)
       (signed-byte :integer)
       (unsigned-byte :integer)
       (double-float :double-float)
       (long-float :double-float)
       (single-float :single-float)
       (short-float :single-float)
       (float :float)
       (real :real)
       (rational :real)
       (ratio :real)
       (number :number)
       (complex :number)
       (character :character)
       (base-char :character)
       (standard-char :character)
       (cons :cons)
       (list :list)
       (symbol :symbol)
       (keyword :symbol)
       (boolean :symbol)
       (function :function)
       (compiled-function :function)
       (simple-vector :simple-vector)
       (simple-base-string :simple-bstring)
       (base-string :string)
       (simple-string :simple-string)
       (string :string)
       (simple-bit-vector :simple-bit-vec)
       (bit-vector :vector)
       (vector :vector)
       (simple-array :array)
       (array :array)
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
     (let ((head (car spec)))
       (case head
         (integer
          (let* ((raw-lo (second spec))
                 (raw-hi (third spec))
                 (lo (if (and (consp raw-lo) (integerp (car raw-lo)) (null (cdr raw-lo)))
                         (1+ (car raw-lo)) raw-lo))
                 (hi (if (and (consp raw-hi) (integerp (car raw-hi)) (null (cdr raw-hi)))
                         (1- (car raw-hi)) raw-hi)))
            (cond
              ((and (integerp lo) (integerp hi))
               (cond ((> lo hi) :bottom)
                     ((and (>= lo (- (ash 1 62))) (<= hi (1- (ash 1 62)))) :fixnum)
                     ((and (>= lo (- (ash 1 63))) (<= hi (1- (ash 1 63)))) :s64)
                     ((and (>= lo 0) (<= hi (1- (ash 1 64)))) :u64)
                     (t :integer)))
              (t :integer))))
         (cons :cons)
         (mod
          (let ((n (second spec)))
            (if (and (integerp n) (<= n (ash 1 62))) :fixnum :integer)))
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
          (let ((et (second spec))
                (dims (third spec)))
            (if (or (eql dims 1)
                    (and (consp dims) (= (length dims) 1)))
                (cond
                  ((eq et t) :simple-vector)
                  ((eq et '*) :vector)
                  ((equal (parse-cl-type et) :double-float) :vec-f64)
                  ((equal (parse-cl-type et) :single-float) :vec-f32)
                  ((or (eq et 'fixnum)
                       (equal et '(signed-byte 64)))
                   :vec-i64)
                  ((and (consp et) (eq (car et) 'unsigned-byte)
                        (eql (second et) 64))
                   :vec-u64)
                  ((and (consp et) (eq (car et) 'signed-byte)
                        (eql (second et) 32))
                   :vec-i32)
                  ((and (consp et) (eq (car et) 'unsigned-byte)
                        (integerp (second et)) (<= 17 (second et) 32))
                   (if (= (second et) 32) :vec-u32 :vec-u31-header))
                  ((and (consp et) (eq (car et) 'signed-byte)
                        (eql (second et) 8))
                   :vec-i8)
                  ((and (consp et) (eq (car et) 'unsigned-byte)
                        (eql (second et) 8))
                   :vec-u8)
                  ((eq et 'base-char)
                   :simple-bstring)
                  ((eq et 'character)
                   :simple-string)
                  ((and (consp et) (member (car et) '(signed-byte unsigned-byte))
                        (if (eq (car et) 'signed-byte) (typep (second et) '(integer 9 16))
                            (eql (second et) 16)))
                   (if (eq (car et) 'signed-byte) :vec-i16 :vec-u16))
                  ((equal et '(unsigned-byte 2)) :vec-u2)
                  ((equal et '(complex double-float)) :vec-c128)
                  ((equal et '(complex single-float)) :vec-c64)
                  ((eq et 'bit)
                   :simple-bit-vec)
                  (t :array))
                (let* ((axes (if (typep dims '(integer 2 63)) (make-list dims :initial-element '*) dims))
                       (kind (and (consp axes) (consp (cdr axes)) (ignore-errors (list-length axes))
                                  (every (lambda (d) (or (typep d '(integer 0 *)) (eq d '*))) axes)
                                  (parse-cl-type (list 'simple-array et '(*))))))
                  (cond ((or (null kind) (member kind '(:array :vector :vec-u31-header))) :array)
                        ((null (cddr axes)) (list :matrix kind (second axes) (first axes)))
                        (t (list :shaped kind 0 axes)))))))
         (simple-vector :simple-vector)
         (simple-base-string :simple-bstring)
         (simple-string :simple-string)
         (string :string)
         (simple-bit-vector :simple-bit-vec)
         (vector
          (if (cdr spec)
              (parse-cl-type (list 'array (second spec) '(*)))
              :vector))
         (array
          (let ((et (second spec))
                (dims (third spec)))
            (cond
              ((or (eql dims 1)
                   (and (consp dims) (= (length dims) 1)))
               (cond
                 ((equal (parse-cl-type et) :double-float) :arr1-f64)
                 ((equal (parse-cl-type et) :single-float) :arr1-f32)
                 ((equal et '(unsigned-byte 32)) :arr1-u32)
                 ((equal et '(signed-byte 32)) :arr1-i32)
                 ((equal et '(unsigned-byte 8)) :arr1-u8)
                 ((equal et '(signed-byte 8)) :arr1-i8)
                 ((or (equal et '(signed-byte 64)) (eq et 'fixnum)) :arr1-i64)
                 ((equal et '(unsigned-byte 64)) :arr1-u64)
                 (t :vector)))
              ((or (eql dims 2)
                   (and (consp dims) (consp (cdr dims)) (null (cddr dims))
                        (every (lambda (d) (or (typep d '(integer 0 *)) (eq d '*))) dims)))
               (let* ((axes (if (eql dims 2) '(* *) dims))
                      (kind (parse-cl-type (list 'simple-array et '(*)))))
                 (if (or (null kind) (member kind '(:array :vector :vec-u31-header)))
                     :array
                     (list :arr2 kind (second axes) (first axes)))))
              (t :array))))
         (member
          (reduce #'type-join (mapcar #'type-of-literal (cdr spec)) :initial-value :bottom))
         (eql (type-of-literal (second spec)))
         (and
          (reduce #'type-meet (mapcar #'parse-cl-type (cdr spec)) :initial-value :top))
         (or
          (reduce #'type-join (mapcar #'parse-cl-type (cdr spec)) :initial-value :bottom))
         (values (parse-cl-type (second spec)))
         (t :top))))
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
      (and (consp a) (member (first a) '(:structure :matrix :shaped :arr2)) (equal a b))
      (and (consp b) (eq (first b) :arr2) (consp a) (member (first a) '(:matrix :arr2))
           (eq (second a) (second b))
           (or (eq (third b) '*) (eql (third a) (third b)))
           (or (eq (fourth b) '*) (eql (fourth a) (fourth b))))
      (case b
        (:integer (member a '(:fixnum :s64 :u64)))
        (:s64 (eq a :fixnum))
        (:float (member a '(:double-float :single-float)))
        (:real (member a '(:fixnum :s64 :u64 :integer :double-float :single-float :float)))
        (:number (member a '(:complex-f64 :complex-f32 :fixnum :s64 :u64 :integer :double-float :single-float :float :real)))
        (:list (member a '(:null :cons)))
        (:symbol (eq a :null))
        (:string (member a '(:simple-bstring :simple-string)))
        (:arr1-f64 (eq a :vec-f64))
        (:arr1-f32 (eq a :vec-f32))
        (:arr1-u32 (eq a :vec-u32))
        (:arr1-i32 (eq a :vec-i32))
        (:arr1-u8  (member a '(:vec-u8 :checked-u8-vector)))
        (:arr1-i8  (eq a :vec-i8))
        (:arr1-i64 (member a '(:vec-i64 :checked-i64-vector)))
        (:arr1-u64 (eq a :vec-u64))
        (:vector (member a '(:simple-vector :vec-c64 :vec-f64 :vec-f32
                             :arr1-f64 :arr1-f32 :arr1-u32 :arr1-i32 :arr1-u8 :arr1-i8 :arr1-i64 :arr1-u64
                             :vec-i64 :vec-u64 :vec-i32 :vec-u32 :vec-i8 :vec-u8
                             :simple-bstring :simple-string :string :simple-bit-vec :checked-i64-vector :checked-u8-vector
                             :vec-i16 :vec-u16 :vec-u2 :vec-c128)))
        (:array (or (type-subtypep a :vector) (and (consp a) (member (car a) '(:matrix :shaped :arr2))) (eq a :array)))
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
    (:vec-f64 :double-float)
    (:vec-f32 :single-float)
    (:arr1-f64 :double-float)
    (:arr1-f32 :single-float)
    ((:arr1-u32 :arr1-i32 :arr1-u8 :arr1-i8) :fixnum)
    (:arr1-i64 :s64)
    (:arr1-u64 :u64)
    ((:vec-i64 :checked-i64-vector) :s64)
    (:vec-u64 :u64)
    ((:vec-i16 :vec-u16 :vec-u2) :fixnum)
    (:vec-c128 :complex-f64)
    (:vec-c64 :complex-f32)
    (:vec-i32 :fixnum)
    ((:vec-u31-header :vec-u32) :fixnum)
    (:vec-i8 :fixnum)
    ((:vec-u8 :checked-u8-vector) :fixnum)
    (:simple-bstring :character)
    (:simple-string :character)
    (:simple-bit-vec :fixnum)
    (t :top)))
