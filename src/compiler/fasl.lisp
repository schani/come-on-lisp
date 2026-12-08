;;;; Come On Lisp — Native Binary FASL (.cfasl) Compiler & Loader
;;;; Format: "COLFASL1" magic + stream of top-level ops with full object graph sharing/circularity,
;;;; ARM64 compiled-units, load-time-value, structs, arrays, hash tables, pathnames, Unicode strings.

(in-package #:col-comp)

;;; ============================================================================
;;; FASL Format Constants & Structures
;;; ============================================================================

(defconstant +fasl-tag-nil+             0)
(defconstant +fasl-tag-t+               1)
(defconstant +fasl-tag-fixnum+          2)
(defconstant +fasl-tag-bignum+          3)
(defconstant +fasl-tag-ratio+           4)
(defconstant +fasl-tag-sfloat+          5)
(defconstant +fasl-tag-dfloat+          6)
(defconstant +fasl-tag-complex+         7)
(defconstant +fasl-tag-char+            8)
(defconstant +fasl-tag-base-string+     9)
(defconstant +fasl-tag-wide-string+    10)
(defconstant +fasl-tag-keyword+        11)
(defconstant +fasl-tag-symbol+         12)
(defconstant +fasl-tag-uninterned+     13)
(defconstant +fasl-tag-cons+           14)
(defconstant +fasl-tag-simple-vector+  15)
(defconstant +fasl-tag-u8-vector+      16)
(defconstant +fasl-tag-bit-vector+     17)
(defconstant +fasl-tag-array+          18)
(defconstant +fasl-tag-pathname+       19)
(defconstant +fasl-tag-compiled-unit+  20)
(defconstant +fasl-tag-ltv+            21)
(defconstant +fasl-tag-struct+         22)
(defconstant +fasl-tag-hash-table+     23)
(defconstant +fasl-tag-package+        24)
(defconstant +fasl-tag-ref+            25)
(defconstant +fasl-tag-load-form+      26)
(defconstant +fasl-tag-class+          27)
(defconstant +fasl-tag-load-form-inits+ 28)

(defconstant +fasl-op-eof+              0)
(defconstant +fasl-op-exec+             1)
(defconstant +fasl-op-defun+            2)
(defconstant +fasl-op-defmacro+         3)
(defconstant +fasl-op-set-package+      4)
(defconstant +fasl-op-mark-special+     5)
(defconstant +fasl-op-key-fast+         6)

(defstruct fasl-ltv
  unit)

(defstruct fasl-writer
  (buf (make-array 4096 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0))
  (seen (make-hash-table :test 'eq))
  (next-id 0)
  (load-forms (make-hash-table :test 'eq)))

(defstruct fasl-reader
  bytes
  (pos 0)
  (len 0)
  (table (make-array 256 :adjustable t :fill-pointer 0)))

;;; ============================================================================
;;; Low-Level Binary Buffer Writer / Reader
;;; ============================================================================

(defun fw-u8 (fw b)
  (vector-push-extend (logand b #xFF) (fasl-writer-buf fw)))

(defun fw-u32 (fw v)
  (fw-u8 fw v)
  (fw-u8 fw (ash v -8))
  (fw-u8 fw (ash v -16))
  (fw-u8 fw (ash v -24)))

(defun fw-i64 (fw v)
  (fw-u8 fw v)
  (fw-u8 fw (ash v -8))
  (fw-u8 fw (ash v -16))
  (fw-u8 fw (ash v -24))
  (fw-u8 fw (ash v -32))
  (fw-u8 fw (ash v -40))
  (fw-u8 fw (ash v -48))
  (fw-u8 fw (ash v -56)))

(defun fw-raw-bytes (fw bytes)
  (let ((n (length bytes)))
    (fw-u32 fw n)
    (dotimes (i n)
      (fw-u8 fw (aref bytes i)))))

(defun fw-string-raw (fw s)
  (let ((n (length s))
        (wide nil))
    (dotimes (i n)
      (when (>= (char-code (char s i)) 256)
        (setq wide t)
        (return)))
    (if wide
        (progn
          (fw-u8 fw 1)
          (fw-u32 fw n)
          (dotimes (i n)
            (fw-u32 fw (char-code (char s i)))))
        (progn
          (fw-u8 fw 0)
          (fw-u32 fw n)
          (dotimes (i n)
            (fw-u8 fw (char-code (char s i))))))))

#+col
(defun fr-require-bytes (fr count)
  (let ((pos (fasl-reader-pos fr)))
    (when (> count (- (fasl-reader-len fr) pos))
      (error "Truncated FASL at byte ~D (need ~D bytes)" pos count))
    pos))

#+col
(defun fr-u8 (fr)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((p (the fixnum (fr-require-bytes fr 1)))
         (bytes (fasl-reader-bytes fr)))
    (setf (fasl-reader-pos fr) (the fixnum (+ p 1)))
    (cl-user::%raw-u8-ref bytes p)))

#+col
(defun fr-u32 (fr)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((p (the fixnum (fr-require-bytes fr 4)))
         (bytes (fasl-reader-bytes fr))
         (b0 (the fixnum (cl-user::%raw-u8-ref bytes p)))
         (b1 (the fixnum (cl-user::%raw-u8-ref bytes (the fixnum (+ p 1)))))
         (b2 (the fixnum (cl-user::%raw-u8-ref bytes (the fixnum (+ p 2)))))
         (b3 (the fixnum (cl-user::%raw-u8-ref bytes (the fixnum (+ p 3))))))
    (setf (fasl-reader-pos fr) (the fixnum (+ p 4)))
    (the fixnum (logior b0
                        (the fixnum (ash b1 8))
                        (the fixnum (ash b2 16))
                        (the fixnum (ash b3 24))))))

#+col
(defun fr-i64 (fr)
  (let* ((lo (fr-u32 fr))
         (hi (fr-u32 fr))
         (u (logior lo (ash hi 32))))
    (if (>= hi #x80000000)
        (- u (ash 1 64))
        u)))

#+col
(defun fr-raw-bytes (fr)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((n (the fixnum (fr-u32 fr)))
         (p (the fixnum (fr-require-bytes fr n)))
         (bytes (fasl-reader-bytes fr))
         (v (cl-user::%alloc-vec +wt-vec-u8+ n 1)))
    (dotimes (i n)
      (cl-user::%raw-u8-set v i (cl-user::%raw-u8-ref bytes (the fixnum (+ p i)))))
    (setf (fasl-reader-pos fr) (the fixnum (+ p n)))
    v))

#+col
(defun fr-string-raw (fr)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((wide-flag (the fixnum (fr-u8 fr)))
         (n (the fixnum (fr-u32 fr)))
         (p (the fixnum (fr-require-bytes fr (if (zerop wide-flag) n (* n 4)))))
         (bytes (fasl-reader-bytes fr)))
    (if (= wide-flag 0)
        (let ((s (cl-user::%alloc-vec +wt-simple-base-string+ n 1)))
          (dotimes (i n)
            (cl-user::%raw-u8-set s i (cl-user::%raw-u8-ref bytes (the fixnum (+ p i)))))
          (setf (fasl-reader-pos fr) (the fixnum (+ p n)))
          s)
        (let ((s (cl-user::%alloc-vec +wt-simple-string+ n 4)))
          (dotimes (i n)
            (let* ((off (the fixnum (+ p (the fixnum (ash i 2)))))
                   (b0 (the fixnum (cl-user::%raw-u8-ref bytes off)))
                   (b1 (the fixnum (cl-user::%raw-u8-ref bytes (the fixnum (+ off 1)))))
                   (b2 (the fixnum (cl-user::%raw-u8-ref bytes (the fixnum (+ off 2)))))
                   (b3 (the fixnum (cl-user::%raw-u8-ref bytes (the fixnum (+ off 3))))))
              (cl-user::%raw-u32-set s i
                (the fixnum (logior b0
                                    (the fixnum (ash b1 8))
                                    (the fixnum (ash b2 16))
                                    (the fixnum (ash b3 24)))))))
          (setf (fasl-reader-pos fr) (the fixnum (+ p (the fixnum (ash n 2)))))
          s))))

#+col
(defun fr-store-id (fr id obj)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((tbl (fasl-reader-table fr))
         (len (the fixnum (length tbl)))
         (id (the fixnum id)))
    (cond
      ((= id len)
       (vector-push-extend obj tbl))
      ((< id len)
       (setf (aref tbl id) obj))
      (t
       (do () ((> (the fixnum (length tbl)) id))
         (vector-push-extend nil tbl))
       (setf (aref tbl id) obj)))
    obj))

;;; ============================================================================
;;; Object Graph Serializer (Write Side, COL Runtime)
;;; ============================================================================

(defvar *fasl-creating* nil)
(defvar *fasl-init-transaction* nil)

#+col
(defun fw-load-form-units (fw obj)
  (or (gethash obj (fasl-writer-load-forms fw))
      (multiple-value-bind (creation init) (make-load-form obj)
        (setf (gethash obj (fasl-writer-load-forms fw))
              (cons (compile-lambda-to-unit nil nil (list creation))
                    (when init (compile-lambda-to-unit nil nil (list init))))))))

#+col
(defun fw-write-init (fw unit)
  ;; Retry a dependent initializer once its enclosing creation has finished.
  (if (null *fasl-creating*)
      (progn (fw-u8 fw 1) (fw-write-obj fw unit))
      (let* ((pos (fill-pointer (fasl-writer-buf fw)))
             (id (fasl-writer-next-id fw))
             (pending (mapcar #'cdr *fasl-creating*))
             (parent *fasl-init-transaction*)
             (*fasl-init-transaction* (list nil))
             (blocked (catch 'fasl-init-blocked
                        (fw-u8 fw 1)
                        (fw-write-obj fw unit)
                        nil)))
        (cond
          (blocked
           (unless (member blocked *fasl-creating*)
             (error "Circular MAKE-LOAD-FORM creation dependency"))
           (dolist (obj (car *fasl-init-transaction*)) (remhash obj (fasl-writer-seen fw)))
           (mapc #'rplacd *fasl-creating* pending)
           (setf (fill-pointer (fasl-writer-buf fw)) pos
                 (fasl-writer-next-id fw) id)
           (push unit (cdr blocked)))
          (parent
           (setf (car parent) (nconc (car *fasl-init-transaction*) (car parent))))))))

#+col
(defun fw-alloc-id (fw obj)
  (let ((id (fasl-writer-next-id fw)))
    (setf (fasl-writer-next-id fw) (+ id 1))
    (when *fasl-init-transaction* (push obj (car *fasl-init-transaction*)))
    (setf (gethash obj (fasl-writer-seen fw)) id)
    id))

#+col
(defun fw-write-obj (fw obj)
  (cond
    ((null obj) (fw-u8 fw +fasl-tag-nil+))
    ((eq obj t) (fw-u8 fw +fasl-tag-t+))
    ((typep obj 'fixnum)
     (fw-u8 fw +fasl-tag-fixnum+)
     (fw-i64 fw obj))
    ((integerp obj)
     ;; Bignum: sign byte + little-endian magnitude bytes
     (fw-u8 fw +fasl-tag-bignum+)
     (let* ((neg (< obj 0))
            (mag (if neg (- obj) obj))
            (bytes nil))
       (do ((m mag (ash m -8)))
           ((= m 0))
         (push (logand m #xFF) bytes))
       (setq bytes (nreverse bytes))
       (fw-u8 fw (if neg 1 0))
       (fw-u32 fw (length bytes))
       (dolist (b bytes) (fw-u8 fw b))))
    ((typep obj 'ratio)
     (fw-u8 fw +fasl-tag-ratio+)
     (fw-write-obj fw (numerator obj))
     (fw-write-obj fw (denominator obj)))
    ((typep obj 'single-float)
     (fw-u8 fw +fasl-tag-sfloat+)
     (let ((v (make-array 1 :element-type 'single-float :initial-element obj)))
       (dotimes (i 4)
         (fw-u8 fw (cl-user::%raw-u8-ref v i)))))
    ((typep obj 'double-float)
     (fw-u8 fw +fasl-tag-dfloat+)
     (let ((v (make-array 1 :element-type 'double-float :initial-element obj)))
       (dotimes (i 8)
         (fw-u8 fw (cl-user::%raw-u8-ref v i)))))
    ((complexp obj)
     (fw-u8 fw +fasl-tag-complex+)
     (fw-write-obj fw (realpart obj))
     (fw-write-obj fw (imagpart obj)))
    ((characterp obj)
     (fw-u8 fw +fasl-tag-char+)
     (fw-u32 fw (char-code obj)))
    ((keywordp obj)
     (fw-u8 fw +fasl-tag-keyword+)
     (fw-string-raw fw (symbol-name obj)))
    ((and (symbolp obj) (symbol-package obj))
     (fw-u8 fw +fasl-tag-symbol+)
     (fw-string-raw fw (package-name (symbol-package obj)))
     (fw-string-raw fw (symbol-name obj)))
    ((packagep obj)
     (fw-u8 fw +fasl-tag-package+)
     (fw-string-raw fw (package-name obj)))
    ((fasl-ltv-p obj)
     (fw-u8 fw +fasl-tag-ltv+)
     (fw-write-obj fw (fasl-ltv-unit obj)))
    (t
     ;; Compound or uninterned object — check sharing/circularity table
     (let ((prev (gethash obj (fasl-writer-seen fw))))
       (when prev
         (let ((blocked (assoc obj *fasl-creating* :test #'eq)))
           (when blocked
             (if *fasl-init-transaction* (throw 'fasl-init-blocked blocked)
                 (error "Circular MAKE-LOAD-FORM creation dependency"))))
         (fw-u8 fw +fasl-tag-ref+)
         (fw-u32 fw prev)
         (return-from fw-write-obj nil)))
     (let ((id (fw-alloc-id fw obj)))
       (cond
         ((symbolp obj)
          ;; Uninterned symbol (gensym)
          (fw-u8 fw +fasl-tag-uninterned+)
          (fw-u32 fw id)
          (fw-string-raw fw (symbol-name obj)))
         ((stringp obj)
          (let ((n (length obj))
                (wt (cl-user::%widetag-of obj)))
            (cond
              ((= wt 9) ; WT_SIMPLE_BASE_STRING
               (fw-u8 fw +fasl-tag-base-string+)
               (fw-u32 fw id)
               (fw-u32 fw n)
               (dotimes (i n)
                 (fw-u8 fw (char-code (char obj i)))))
              ((= wt 10) ; WT_SIMPLE_CHAR_STRING
               (fw-u8 fw +fasl-tag-wide-string+)
               (fw-u32 fw id)
               (fw-u32 fw n)
               (dotimes (i n)
                 (fw-u32 fw (char-code (char obj i)))))
              (t
               ;; Adjustable/displaced string -> serialize as array
               (fw-write-array fw id obj)))))
         ((consp obj)
          (fw-u8 fw +fasl-tag-cons+)
          (fw-u32 fw id)
          (fw-write-obj fw (car obj))
          (fw-write-obj fw (cdr obj)))
         ((compiled-unit-p obj)
          (fw-u8 fw +fasl-tag-compiled-unit+)
          (fw-u32 fw id)
          (fw-write-obj fw (compiled-unit-debug-info obj))
          (fw-u32 fw (or (compiled-unit-env-count obj) 0))
          (fw-raw-bytes fw (compiled-unit-bytes obj))
          (let* ((consts (compiled-unit-consts obj))
                 (nc (length consts)))
            (fw-u32 fw nc)
            (dotimes (i nc)
              (fw-write-obj fw (aref consts i)))))
         ((and (cl-user::%clos-class-p obj) (eq obj (find-class (class-name obj) nil)))
          (fw-u8 fw +fasl-tag-class+)
          (fw-u32 fw id)
          (fw-write-obj fw (class-name obj)))
         ((simple-vector-p obj)
          (fw-u8 fw +fasl-tag-simple-vector+)
          (fw-u32 fw id)
          (let ((n (length obj)))
            (fw-u32 fw n)
            (dotimes (i n)
              (fw-write-obj fw (svref obj i)))))
         ((and (vectorp obj) (not (adjustable-array-p obj)) (not (array-has-fill-pointer-p obj))
               (equal (array-element-type obj) '(unsigned-byte 8)))
          (fw-u8 fw +fasl-tag-u8-vector+)
          (fw-u32 fw id)
          (fw-raw-bytes fw obj))
         ((simple-bit-vector-p obj)
          (fw-u8 fw +fasl-tag-bit-vector+)
          (fw-u32 fw id)
          (let ((n (length obj)))
            (fw-u32 fw n)
            (dotimes (i n)
              (fw-u8 fw (sbit obj i)))))
         ((arrayp obj)
          (fw-write-array fw id obj))
         ((pathnamep obj)
          (fw-u8 fw +fasl-tag-pathname+)
          (fw-u32 fw id)
          (fw-write-obj fw (pathname-host obj))
          (fw-write-obj fw (pathname-device obj))
          (fw-write-obj fw (pathname-directory obj))
          (fw-write-obj fw (pathname-name obj))
          (fw-write-obj fw (pathname-type obj))
          (fw-write-obj fw (pathname-version obj)))
         ((hash-table-p obj)
          (fw-u8 fw +fasl-tag-hash-table+)
          (fw-u32 fw id)
          (fw-write-obj fw (hash-table-test obj))
          (fw-u32 fw (hash-table-count obj))
          (maphash (lambda (k v)
                     (fw-write-obj fw k)
                     (fw-write-obj fw v))
                   obj))
         ((cl-user::%instancep obj)
          (let* ((lay (cl-user::%inst-layout obj))
                 (is-struct (and (simple-vector-p lay)
                                 (not (eq (svref lay 0) :%clos-class))))
                 (custom-mlf (and is-struct
                                  (fboundp 'make-load-form)
                                  (let ((ms (compute-applicable-methods (fdefinition 'make-load-form) (list obj))))
                                    (and ms
                                         (let ((sp (first (col-mop:method-specializers (first ms)))))
                                           (and (not (eq sp (find-class 'structure-object)))
                                                (not (eq sp (find-class 't))))))))))
            (if (and is-struct (not custom-mlf))
                ;; Standard defstruct instance without custom make-load-form
                (let* ((sname (svref lay 0))
                       (nslots (length (svref lay 2))))
                  (fw-u8 fw +fasl-tag-struct+)
                  (fw-u32 fw id)
                  (fw-write-obj fw sname)
                  (fw-u32 fw nslots)
                  (dotimes (i nslots)
                    (fw-write-obj fw (cl-user::%inst-ref obj i))))
                ;; CLOS instance or defstruct with custom make-load-form
                (let ((units (fw-load-form-units fw obj))
                      (entry (list obj)))
                  (fw-u8 fw +fasl-tag-load-form-inits+)
                  (fw-u32 fw id)
                  (let ((*fasl-creating* (cons entry *fasl-creating*)))
                    (fw-write-obj fw (car units)))
                  (when (cdr units) (fw-write-init fw (cdr units)))
                  (dolist (unit (cdr entry)) (fw-write-init fw unit))
                  (fw-u8 fw 0)))))
         (t
          (error "COMPILE-FILE: cannot serialize literal object ~S of type ~S"
                 obj (type-of obj))))))))

#+col
(defun fw-write-array (fw id arr)
  (fw-u8 fw +fasl-tag-array+)
  (fw-u32 fw id)
  (fw-write-obj fw (array-element-type arr))
  (fw-write-obj fw (array-dimensions arr))
  (fw-u8 fw (if (adjustable-array-p arr) 1 0))
  (fw-write-obj fw (when (array-has-fill-pointer-p arr) (fill-pointer arr)))
  (let ((tot (array-total-size arr)))
    (fw-u32 fw tot)
    (dotimes (i tot)
      (fw-write-obj fw (row-major-aref arr i)))))

;;; ============================================================================
;;; Object Graph Deserializer (Read Side, COL Runtime)
;;; ============================================================================

#+col
(defun fr-read-obj (fr)
  (declare (optimize (speed 3) (safety 0)))
  (let ((tag (the fixnum (fr-u8 fr))))
    (case tag
      (#.+fasl-tag-nil+ nil)
      (#.+fasl-tag-t+ t)
      (#.+fasl-tag-fixnum+ (fr-i64 fr))
      (#.+fasl-tag-bignum+
       (let* ((neg (= (fr-u8 fr) 1))
              (nb (fr-u32 fr))
              (val 0)
              (shift 0))
         (dotimes (i nb)
           (setq val (logior val (ash (fr-u8 fr) shift))
                 shift (+ shift 8)))
         (if neg (- val) val)))
      (#.+fasl-tag-ratio+
       (let* ((num (fr-read-obj fr))
              (den (fr-read-obj fr)))
         (/ num den)))
      (#.+fasl-tag-sfloat+
       (let ((v (make-array 1 :element-type 'single-float)))
         (dotimes (i 4)
           (cl-user::%raw-u8-set v i (fr-u8 fr)))
         (aref v 0)))
      (#.+fasl-tag-dfloat+
       (let ((v (make-array 1 :element-type 'double-float)))
         (dotimes (i 8)
           (cl-user::%raw-u8-set v i (fr-u8 fr)))
         (aref v 0)))
      (#.+fasl-tag-complex+
       (let* ((re (fr-read-obj fr))
              (im (fr-read-obj fr)))
         (complex re im)))
      (#.+fasl-tag-char+
       (code-char (fr-u32 fr)))
      (#.+fasl-tag-keyword+
       (intern (fr-string-raw fr) :keyword))
      (#.+fasl-tag-symbol+
       (let* ((pname (fr-string-raw fr))
              (sname (fr-string-raw fr))
              (pkg (or (find-package pname)
                       (error "LOAD FASL: package ~S does not exist" pname))))
         (intern sname pkg)))
      (#.+fasl-tag-package+
       (let ((pname (fr-string-raw fr)))
         (or (find-package pname)
             (error "LOAD FASL: package ~S does not exist" pname))))
      (#.+fasl-tag-ref+
       (let ((id (fr-u32 fr)) (table (fasl-reader-table fr)))
         (unless (< id (length table)) (error "Invalid FASL reference ~D" id))
         (aref table id)))
      (#.+fasl-tag-ltv+
       (let* ((code (fr-read-obj fr))
              (fn (cl-user::%alloc-func code 'load-time-value)))
         (funcall fn)))
      (#.+fasl-tag-uninterned+
       (let* ((id (fr-u32 fr))
              (sym (make-symbol (fr-string-raw fr))))
         (fr-store-id fr id sym)))
      (#.+fasl-tag-base-string+
       (let* ((id (fr-u32 fr))
              (n (the fixnum (fr-u32 fr)))
              (p (the fixnum (fr-require-bytes fr n)))
              (bytes (fasl-reader-bytes fr))
              (s (cl-user::%alloc-vec +wt-simple-base-string+ n 1)))
         (dotimes (i n)
           (cl-user::%raw-u8-set s i (cl-user::%raw-u8-ref bytes (the fixnum (+ p i)))))
         (setf (fasl-reader-pos fr) (the fixnum (+ p n)))
         (fr-store-id fr id s)))
      (#.+fasl-tag-wide-string+
       (let* ((id (fr-u32 fr))
              (n (the fixnum (fr-u32 fr)))
              (s (progn (fr-require-bytes fr (* 4 n))
                        (cl-user::%alloc-vec +wt-simple-string+ n 4))))
         (dotimes (i n)
           (cl-user::%raw-u32-set s i (fr-u32 fr)))
         (fr-store-id fr id s)))
      (#.+fasl-tag-cons+
       (let* ((id (fr-u32 fr))
              (cell (cons nil nil)))
         (fr-store-id fr id cell)
         (rplaca cell (fr-read-obj fr))
         (rplacd cell (fr-read-obj fr))
         cell))
      (#.+fasl-tag-compiled-unit+
       (let* ((id (fr-u32 fr))
              (debug-info (fr-read-obj fr))
              (env-count (fr-u32 fr))
              (nbytes (the fixnum (fr-u32 fr)))
              (p (the fixnum (fr-require-bytes fr nbytes)))
              (bytes (fasl-reader-bytes fr))
              (bv (cl-user::%alloc-vec +wt-vec-u8+ nbytes 1)))
         (declare (ignore env-count))
         (dotimes (i nbytes)
           (cl-user::%raw-u8-set bv i (cl-user::%raw-u8-ref bytes (the fixnum (+ p i)))))
         (setf (fasl-reader-pos fr) (the fixnum (+ p nbytes)))
         (let* ((nc (the fixnum (fr-u32 fr)))
                (cv (progn (fr-require-bytes fr nc)
                        (cl-user::%alloc-vec +wt-simple-vector+ nc 8))))
           (dotimes (i nc)
             (cl-user::%svset cv i (fr-read-obj fr)))
           (let ((code (cl-user::%rt-jit-alloc-code bv cv debug-info)))
             (fr-store-id fr id code)))))
      (#.+fasl-tag-simple-vector+
       (let* ((id (fr-u32 fr))
              (n (the fixnum (fr-u32 fr)))
              (v (progn (fr-require-bytes fr n)
                        (cl-user::%alloc-vec +wt-simple-vector+ n 8))))
         (fr-store-id fr id v)
         (dotimes (i n v)
           (cl-user::%svset v i (fr-read-obj fr)))))
      (#.+fasl-tag-u8-vector+
       (let* ((id (fr-u32 fr))
              (v (fr-raw-bytes fr)))
         (fr-store-id fr id v)))
      (#.+fasl-tag-bit-vector+
       (let* ((id (fr-u32 fr))
              (n (fr-u32 fr))
              (v (progn (fr-require-bytes fr n)
                        (make-array n :element-type 'bit))))
         (fr-store-id fr id v)
         (dotimes (i n v)
           (setf (sbit v i) (fr-u8 fr)))))
      (#.+fasl-tag-array+
       (let* ((id (fr-u32 fr))
              (et (fr-read-obj fr))
              (dims (fr-read-obj fr))
              (adj (= (fr-u8 fr) 1))
              (fp (fr-read-obj fr))
              (tot (fr-u32 fr))
              (arr (progn (fr-require-bytes fr tot)
                        (make-array dims :element-type et :adjustable adj :fill-pointer fp))))
         (fr-store-id fr id arr)
         (dotimes (i tot arr)
           (setf (row-major-aref arr i) (fr-read-obj fr)))))
      (#.+fasl-tag-pathname+
       (let* ((id (fr-u32 fr))
              (h (fr-read-obj fr))
              (dev (fr-read-obj fr))
              (dir (fr-read-obj fr))
              (name (fr-read-obj fr))
              (type (fr-read-obj fr))
              (ver (fr-read-obj fr))
              (p (make-pathname :host h :device dev :directory dir
                                :name name :type type :version ver)))
         (fr-store-id fr id p)))
      (#.+fasl-tag-hash-table+
       (let* ((id (fr-u32 fr))
              (test (fr-read-obj fr))
              (cnt (fr-u32 fr))
              (ht (make-hash-table :test test :size (max 16 cnt))))
         (fr-store-id fr id ht)
         (dotimes (i cnt ht)
           (let* ((k (fr-read-obj fr))
                  (v (fr-read-obj fr)))
             (setf (gethash k ht) v)))))
      (#.+fasl-tag-struct+
       (let* ((id (fr-u32 fr))
              (sname (fr-read-obj fr))
              (nslots (fr-u32 fr))
              (lay (cl-user::%get-struct-layout sname))
              (inst (cl-user::%alloc-instance lay nslots)))
         (fr-store-id fr id inst)
         (dotimes (i nslots inst)
           (cl-user::%inst-set inst i (fr-read-obj fr)))))
      (#.+fasl-tag-class+
       (let* ((id (fr-u32 fr))
              (class (find-class (fr-read-obj fr))))
         (fr-store-id fr id class)
         class))
      (#.+fasl-tag-load-form-inits+
       (let* ((id (fr-u32 fr))
              (code (fr-read-obj fr))
              (obj (funcall (cl-user::%alloc-func code 'make-load-form))))
         (fr-store-id fr id obj)
         (loop while (= (fr-u8 fr) 1)
               do (funcall (cl-user::%alloc-func (fr-read-obj fr) 'make-load-form-init)))
         obj))
      (#.+fasl-tag-load-form+
       (let* ((id (fr-u32 fr))
              (c-code (fr-read-obj fr))
              (obj (funcall (cl-user::%alloc-func c-code 'make-load-form))))
         (fr-store-id fr id obj)
         (let ((i-code (fr-read-obj fr)))
           (when i-code
             (funcall (cl-user::%alloc-func i-code 'make-load-form-init))))
         obj))
      (otherwise
       (error "LOAD FASL: unknown object tag ~D at offset ~D" tag (- (fasl-reader-pos fr) 1))))))

;;; ============================================================================
;;; COMPILE-FILE Driver (Native ARM64 -> .cfasl)
;;; ============================================================================

#+col
(defvar *fasl-declarations* nil)

#+col
(defun fasl-environment (ct-macros ct-smacs)
  (let ((vars (mapcar (lambda (pair)
                        (make-var-binding :name (car pair) :kind :symbol-macro :expansion (cdr pair)))
                      ct-smacs)))
    (apply-declarations (make-comp-env :speed *compile-speed* :safety *compile-safety*
                                       :debug *compile-debug* :vars vars :macros ct-macros)
                        *fasl-declarations*)))

#+col
(defun fasl-compile-unit (name ll body ct-macros ct-smacs)
  (let* ((env (fasl-environment ct-macros ct-smacs))
         (*fasl-ltv-collector*
           (lambda (ltv-form)
             (let ((*fasl-ltv-collector* nil))
               (make-fasl-ltv :unit (compile-lambda-to-unit 'load-time-value nil (list ltv-form)))))))
    (compile-lambda-to-unit name ll body env)))

#+col
(defun fasl-materialize-unit-with-ltv (unit)
  "Materialize a COMPILED-UNIT at compile-time-too, evaluating any FASL-LTV markers."
  (let* ((src-bytes (compiled-unit-bytes unit))
         (nbytes (length src-bytes))
         (bv (cl-user::%alloc-vec +wt-vec-u8+ nbytes 1))
         (src-consts (compiled-unit-consts unit))
         (nconsts (length src-consts))
         (cv (cl-user::%alloc-vec +wt-simple-vector+ nconsts 8)))
    (dotimes (i nbytes)
      (cl-user::%raw-u8-set bv i (aref src-bytes i)))
    (dotimes (i nconsts)
      (let ((el (aref src-consts i)))
        (cl-user::%svset cv i
                         (cond
                           ((compiled-unit-p el) (fasl-materialize-unit-with-ltv el))
                           ((fasl-ltv-p el)
                            (let ((lcode (fasl-materialize-unit-with-ltv (fasl-ltv-unit el))))
                              (funcall (cl-user::%alloc-func lcode 'load-time-value))))
                           (t el)))))
    (let ((code (cl-user::%rt-jit-alloc-code bv cv (compiled-unit-debug-info unit))))
      (setf (gethash code *jit-code-bytes*) bv)
      code)))

#+col
(defun fasl-materialize-func-ct (unit)
  (cl-user::%alloc-func (fasl-materialize-unit-with-ltv unit) (compiled-unit-name unit)))

#+col
(defun fasl-macroexpand-1 (form ct-macros ct-smacs)
  (if (or ct-macros ct-smacs)
      (cl:macroexpand-1 form (comp-env->macro-env (fasl-environment ct-macros ct-smacs)))
      (cl:macroexpand-1 form)))

#+col
(defun fasl-eval-ct (form ct-macros ct-smacs)
  (if (and (null ct-macros) (null ct-smacs) (null *fasl-declarations*))
      (jit-eval-form form)
      (let ((unit (fasl-compile-unit nil nil (list form) ct-macros ct-smacs)))
        (funcall (fasl-materialize-func-ct unit)))))

#+col
(defun fasl-process-form (fw form ctp ct-macros ct-smacs)
  ;; Expand top-level symbol-macros first
  (when (symbolp form)
    (multiple-value-bind (exp expanded) (fasl-macroexpand-1 form ct-macros ct-smacs)
      (when expanded
        (return-from fasl-process-form
          (fasl-process-form fw exp ctp ct-macros ct-smacs))))
    (return-from fasl-process-form nil))
  (when (atom form)
    (return-from fasl-process-form nil))
  (let ((op (car form))
        (args (cdr form)))
    ;; If op is locally shadowed by a MACROLET, expand it before special top-level checks
    (when (and (symbolp op) (assoc op ct-macros :test #'eq))
      (multiple-value-bind (exp expanded) (fasl-macroexpand-1 form ct-macros ct-smacs)
        (when expanded
          (return-from fasl-process-form
            (fasl-process-form fw exp ctp ct-macros ct-smacs)))))
    (case op
      (progn
       (dolist (sub args)
         (fasl-process-form fw sub ctp ct-macros ct-smacs)))

      (locally
       (multiple-value-bind (decls doc body) (split-declarations-and-body args)
         (declare (ignore doc))
         (let ((*fasl-declarations* (append *fasl-declarations* decls)))
           (dolist (sub body)
             (fasl-process-form fw sub ctp ct-macros ct-smacs)))))

      (macrolet
       (let ((defs (first args))
             (body (cdr args))
             (new-macs ct-macros))
         (dolist (d defs)
           (let* ((mname (first d))
                  (mll (second d))
                  (mbody (cddr d))
                  (lform (make-macro-lambda-form mname mll mbody))
                  (exp (fasl-materialize-func-ct
                         (fasl-compile-unit mname (second lform) (cddr lform) ct-macros ct-smacs))))
             (push (cons mname exp) new-macs)))
         (multiple-value-bind (decls doc forms) (split-declarations-and-body body)
           (declare (ignore decls doc))
           (dolist (sub forms)
             (fasl-process-form fw sub ctp new-macs ct-smacs)))))

      (symbol-macrolet
       (let ((defs (first args))
             (body (cdr args))
             (new-sm ct-smacs))
         (multiple-value-bind (decls doc forms) (split-declarations-and-body body)
           (declare (ignore doc))
           (let ((env (fasl-environment ct-macros ct-smacs)))
             (dolist (d defs)
               (check-symbol-macro-binding (first d) env decls)
               (push (cons (first d) (second d)) new-sm)))
           (dolist (sub forms)
             (fasl-process-form fw sub ctp ct-macros new-sm)))))

      (eval-when
       (let* ((sits (first args))
              (body (cdr args))
              (ct (or (member :compile-toplevel sits) (member 'compile sits)))
              (lt (or (member :load-toplevel sits) (member 'load sits)))
              (ex (or (member :execute sits) (member 'eval sits))))
         (cond
           ((and ct lt)
            (dolist (sub body)
              (fasl-process-form fw sub t ct-macros ct-smacs)))
           (lt
            (dolist (sub body)
              (fasl-process-form fw sub (and ctp ex) ct-macros ct-smacs)))
           ((or ct (and ctp ex))
            (dolist (sub body)
              (fasl-eval-ct sub ct-macros ct-smacs))))))

      (in-package
       (let* ((pdesignator (first args))
              (pkg (find-package pdesignator)))
         (unless pkg (error "COMPILE-FILE: IN-PACKAGE package ~S not found" pdesignator))
         (setq *package* pkg)
         (fw-u8 fw +fasl-op-set-package+)
         (fw-string-raw fw (package-name pkg))))

      (declaim
       (dolist (spec args)
         (process-declaim-spec spec)
         (when (member (car spec) '(inline notinline))
           (fw-u8 fw +fasl-op-exec+)
           (fw-write-obj fw (fasl-compile-unit nil nil (list `(jit-declaim-rt '(,spec))) ct-macros ct-smacs)))
         (when (and (consp spec) (eq (car spec) 'special))
           (dolist (s (cdr spec))
             (cl-user::%interp-mark-special s)
             (fw-u8 fw +fasl-op-mark-special+)
             (fw-write-obj fw s)))))

      (defvar
       (let ((sym (first args)))
         (cl-user::%interp-mark-special sym)
         (setf (gethash sym *jit-specials*) t)
         (fw-u8 fw +fasl-op-mark-special+)
         (fw-write-obj fw sym)
         (when ctp
           (when (and (cdr args) (cl-user::%unboundp (cl-user::%sym-val sym)))
             (cl-user::%sym-set-val sym (fasl-eval-ct (second args) ct-macros ct-smacs))))
         (when (cdr args)
           (let ((unit (fasl-compile-unit
                        nil nil
                        (list `(when (cl-user::%unboundp (cl-user::%sym-val ',sym))
                                 (cl-user::%sym-set-val ',sym ,(second args))))
                        ct-macros ct-smacs)))
             (fw-u8 fw +fasl-op-exec+)
             (fw-write-obj fw unit)))))

      (defparameter
       (let ((sym (first args)))
         (cl-user::%interp-mark-special sym)
         (setf (gethash sym *jit-specials*) t)
         (fw-u8 fw +fasl-op-mark-special+)
         (fw-write-obj fw sym)
         (when ctp
           (cl-user::%sym-set-val sym (fasl-eval-ct (second args) ct-macros ct-smacs)))
         (let ((unit (fasl-compile-unit
                      nil nil
                      (list `(cl-user::%sym-set-val ',sym ,(second args)))
                      ct-macros ct-smacs)))
           (fw-u8 fw +fasl-op-exec+)
           (fw-write-obj fw unit))))

      (defconstant
       (let ((sym (first args)))
         (cl-user::%interp-mark-special sym)
         (cl-user::%sym-set-flags sym (logior (cl-user::%sym-flags sym) 3))
         (setf (gethash sym *jit-specials*) t)
         ;; Always evaluate defconstant at compile time per ANSI CL 3.2.3.1.1
         (let ((val (fasl-eval-ct (second args) ct-macros ct-smacs)))
           (when (or (numberp val) (characterp val) (stringp val)
                     (keywordp val) (eq val t) (eq val nil))
             (setf (gethash sym *jit-constants*) val))
           (cl-user::%sym-set-val sym val))
         (fw-u8 fw +fasl-op-mark-special+)
         (fw-write-obj fw sym)
         (let ((unit (fasl-compile-unit
                      nil nil
                      (list `(col-comp::jit-defconstant-rt ',sym ,(second args)))
                      ct-macros ct-smacs)))
           (fw-u8 fw +fasl-op-exec+)
           (fw-write-obj fw unit))))

      (defmacro
       (let* ((mname (first args))
              (mll (second args))
              (mbody (cddr args))
              (lform (make-macro-lambda-form mname mll mbody))
              (unit (fasl-compile-unit mname (second lform) (wrap-defun-body mname (cddr lform))
                                       ct-macros ct-smacs)))
         ;; Always install macro at compile time!
         (cl-user::%install-macro mname (fasl-materialize-func-ct unit))
         (fw-u8 fw +fasl-op-defmacro+)
         (fw-write-obj fw mname)
         (fw-write-obj fw unit)))

      (defun
       (let* ((fname (first args))
              (ll (second args))
              (body (cddr args)))
         (check-defun-name fname)
         (when (symbolp fname) (remhash fname *jit-key-fast-fns*))
         (register-defun-inline-info fname ll body)
         (multiple-value-bind (wsym wll kf-info wargs prelude)
             (unless (and (symbolp fname) (gethash fname *jit-struct-constructors*))
               (analyze-key-fast-defun fname ll))
           (if wsym
               (let* ((wbody (wrap-key-fast-worker-body fname body prelude))
                      (wunit (fasl-compile-unit wsym wll wbody ct-macros ct-smacs))
                      (unit (fasl-compile-unit fname ll
                                               (wrap-defun-body
                                                fname
                                                (key-fast-wrapper-body body wsym wargs))
                                               ct-macros ct-smacs)))
                 (setf (gethash fname *jit-key-fast-fns*) kf-info)
                 (when ctp
                   (cl-user::%sym-set-fn wsym (fasl-materialize-func-ct wunit))
                   (cl-user::%sym-set-fn fname (fasl-materialize-func-ct unit)))
                 (fw-u8 fw +fasl-op-key-fast+)
                 (fw-write-obj fw fname)
                 (fw-write-obj fw wsym)
                 (fw-write-obj fw kf-info)
                 (fw-write-obj fw wunit)
                 (fw-write-obj fw unit))
               (let ((unit (fasl-compile-unit fname ll (wrap-defun-body fname body)
                                              ct-macros ct-smacs)))
                 (when ctp
                   (let ((fn (fasl-materialize-func-ct unit)))
                     (if (and (consp fname) (eq (car fname) 'setf))
                         (cl-user::%sym-set-setf-fn (second fname) fn)
                         (cl-user::%sym-set-fn fname fn))))
                 (fw-u8 fw +fasl-op-defun+)
                 (fw-write-obj fw fname)
                 (fw-write-obj fw unit))))))

      (otherwise
       ;; Macroexpand top-level forms (handles defpackage, defstruct, defclass, defmethod, etc.)
       (multiple-value-bind (exp expanded) (fasl-macroexpand-1 form ct-macros ct-smacs)
         (if expanded
             (fasl-process-form fw exp ctp ct-macros ct-smacs)
             (let ((unit (fasl-compile-unit nil nil (list form) ct-macros ct-smacs)))
               (when ctp
                 (funcall (fasl-materialize-func-ct unit)))
               (fw-u8 fw +fasl-op-exec+)
               (fw-write-obj fw unit))))))))

#+col
(defun jit-compile-file (input-file &key output-file
                                         (verbose *compile-verbose*)
                                         (print *compile-print*)
                                         (external-format :default))
  (declare (ignore external-format))
  (let* ((in-p (merge-pathnames input-file))
         (in-true (truename in-p))
         (out-p (compile-file-pathname in-p :output-file output-file))
         (warnings-p nil)
         (failure-p nil)
         (fw (make-fasl-writer)))
    ;; Write 8-byte magic header "COLFASL1"
    (dolist (b '(67 79 76 70 65 83 76 49))
      (fw-u8 fw b))
    (when verbose
      (format t "~&; Compiling ~A~%" (namestring in-true)))
    (let* ((*package* *package*)
          (*readtable* *readtable*)
          (*fasl-declarations* nil)
          (*jit-notinline* (list (car *jit-notinline*)))
          (*compile-file-pathname* in-p)
          (*compile-file-truename* in-true)
          (*jit-runtime-mode* t)
          (*compile-macros* *jit-macros*)
          (*compile-specials* *jit-specials*)
          (*compile-constants* *jit-constants*)
          (*compile-ftypes* *jit-ftypes*)
          (*compile-notinline* *jit-notinline*)
          (*compile-struct-accessors* *jit-struct-accessors*)
          (*compile-struct-setters* *jit-struct-setters*)
          (*compile-struct-constructors* *jit-struct-constructors*)
          (*compile-key-fast-fns* *jit-key-fast-fns*))
      (handler-bind ((style-warning (lambda (c) (declare (ignore c)) (setq warnings-p t)))
                     (warning (lambda (c) (declare (ignore c)) (setq warnings-p t failure-p t))))
        (with-open-file (in in-true :direction :input)
          (let ((eof (gensym "EOF-")))
            (tagbody
             lp
               (let ((form (read in nil eof)))
                 (when (eq form eof) (go dn))
                 (when print
                   (format t "~&; Compiling ~S~%" (if (consp form) (car form) form)))
                 (fasl-process-form fw form nil nil nil)
                 (go lp))
             dn)))))
    ;; Write EOF op
    (fw-u8 fw +fasl-op-eof+)
    ;; Write entire FASL buffer to output file
    (ensure-directories-exist out-p)
    (let* ((buf (fasl-writer-buf fw))
           (len (length buf)))
      (with-open-file (out out-p :direction :output
                                 :element-type '(unsigned-byte 8)
                                 :if-exists :supersede
                                 :if-does-not-exist :create)
        (write-sequence buf out :start 0 :end len)))
    (let ((out-true (truename out-p)))
      (when verbose
        (format t "~&; Wrote ~A (~D bytes)~%" (namestring out-true) (length (fasl-writer-buf fw))))
      (values out-true warnings-p failure-p))))

;;; ============================================================================
;;; FASL Loader (Native ARM64 MAP_JIT Materialization)
;;; ============================================================================

#+col
(defun jit-load-fasl (path &key verbose print)
  (declare (ignore verbose))
  (let* ((bytes
           (with-open-file (s path :direction :input :element-type '(unsigned-byte 8))
             (let* ((flen (file-length s))
                    (buf (make-array flen :element-type '(unsigned-byte 8))))
               (unless (= (read-sequence buf s) flen) (error "Truncated FASL"))
               buf)))
         (fr (make-fasl-reader :bytes bytes :pos 8 :len (length bytes))))
    (tagbody
     lp
       (let ((op (fr-u8 fr)))
         (case op
           (#.+fasl-op-eof+ (go dn))
           (#.+fasl-op-exec+
            (let* ((code (fr-read-obj fr))
                   (fn (cl-user::%alloc-func code nil))
                   (res (funcall fn)))
              (when print (format t "~&; ~S~%" res))))
           (#.+fasl-op-defun+
            (let* ((fname (fr-read-obj fr))
                   (code (fr-read-obj fr))
                   (fn (cl-user::%alloc-func code fname)))
              (if (and (consp fname) (eq (car fname) 'setf))
                  (cl-user::%sym-set-setf-fn (second fname) fn)
                  (cl-user::%sym-set-fn fname fn))
              (when print (format t "~&; ~S~%" fname))))
           (#.+fasl-op-defmacro+
            (let* ((mname (fr-read-obj fr))
                   (code (fr-read-obj fr))
                   (fn (cl-user::%alloc-func code mname)))
              (cl-user::%install-macro mname fn)
              (when print (format t "~&; ~S~%" mname))))
           (#.+fasl-op-set-package+
            (let* ((pname (fr-string-raw fr))
                   (pkg (or (find-package pname)
                            (error "LOAD FASL: package ~S not found" pname))))
              (setq *package* pkg)))
           (#.+fasl-op-mark-special+
            (let ((sym (fr-read-obj fr)))
              (cl-user::%interp-mark-special sym)
              (setf (gethash sym *jit-specials*) t)))
           (#.+fasl-op-key-fast+
            (let* ((fname (fr-read-obj fr))
                   (wsym (fr-read-obj fr))
                   (kf-info (fr-read-obj fr))
                   (wcode (fr-read-obj fr))
                   (code (fr-read-obj fr)))
              (setf (gethash fname *jit-key-fast-fns*) kf-info)
              (cl-user::%sym-set-fn wsym (cl-user::%alloc-func wcode wsym))
              (cl-user::%sym-set-fn fname (cl-user::%alloc-func code fname))
              (when print (format t "~&; ~S~%" fname))))
           (otherwise
            (error "LOAD FASL: unknown op ~D at offset ~D" op (- (fasl-reader-pos fr) 1)))))
       (go lp)
     dn)
    t))
