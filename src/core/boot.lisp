;;;; Come On Lisp — Core Bootstrap Primitives, Predicates, Symbols, Functions & Macros
;;;; This is the first file compiled into cold.core.

(in-package #:cl-user)

;;; ============================================================================
;;; ABI Constants (mirror of runtime/col.h & src/arch/arm64-abi.lisp)
;;; ============================================================================

(defconstant +tag-fixnum+   0)
(defconstant +tag-immed+    1)
(defconstant +tag-cons+     3)
(defconstant +tag-func+     5)
(defconstant +tag-symbol+   7)
(defconstant +tag-instance+ 9)
(defconstant +tag-other+    11)

(defconstant +wt-symbol+              1)
(defconstant +wt-func+                2)
(defconstant +wt-instance+            3)
(defconstant +wt-double-float+        4)
(defconstant +wt-bignum+              5)
(defconstant +wt-ratio+               6)
(defconstant +wt-complex+             7)
(defconstant +wt-simple-vector+       8)
(defconstant +wt-simple-base-string+  9)
(defconstant +wt-simple-string+       10)
(defconstant +wt-simple-bit-vector+   11)
(defconstant +wt-vec-f64+             12)
(defconstant +wt-vec-f32+             13)
(defconstant +wt-vec-i64+             14)
(defconstant +wt-vec-u64+             15)
(defconstant +wt-vec-i32+             16)
(defconstant +wt-vec-u32+             17)
(defconstant +wt-vec-i8+              18)
(defconstant +wt-vec-u8+              19)
(defconstant +wt-array-header+        20)
(defconstant +wt-hash-table+          21)
(defconstant +wt-package+             22)
(defconstant +wt-stream+              23)
(defconstant +wt-readtable+           24)
(defconstant +wt-pathname+            25)
(defconstant +wt-random-state+        26)
(defconstant +wt-code+                27)
(defconstant +wt-cell+                28)
(defconstant +wt-sap+                 29)

;;; Runtime C table indices (MUST match runtime/col.h)
(defconstant +rt-gc-collect+         0)
(defconstant +rt-alloc-vec+          1)
(defconstant +rt-bignum-add+         2)
(defconstant +rt-bignum-sub+         3)
(defconstant +rt-bignum-mul+         4)
(defconstant +rt-bignum-trunc+       5)
(defconstant +rt-bignum-cmp+         6)
(defconstant +rt-bignum-ash+         7)
(defconstant +rt-bignum-logand+      8)
(defconstant +rt-bignum-logior+      9)
(defconstant +rt-bignum-logxor+      10)
(defconstant +rt-bignum-lognot+      11)
(defconstant +rt-bignum-to-double+   12)
(defconstant +rt-bignum-from-double+ 13)
(defconstant +rt-bignum-from-i64+    14)
(defconstant +rt-math-sin+           15)
(defconstant +rt-math-cos+           16)
(defconstant +rt-math-tan+           17)
(defconstant +rt-math-asin+          18)
(defconstant +rt-math-acos+          19)
(defconstant +rt-math-atan+          20)
(defconstant +rt-math-atan2+         21)
(defconstant +rt-math-sinh+          22)
(defconstant +rt-math-cosh+          23)
(defconstant +rt-math-tanh+          24)
(defconstant +rt-math-asinh+         25)
(defconstant +rt-math-acosh+         26)
(defconstant +rt-math-atanh+         27)
(defconstant +rt-math-exp+           28)
(defconstant +rt-math-log+           29)
(defconstant +rt-math-pow+           30)
(defconstant +rt-math-sqrt+          31)
(defconstant +rt-math-fmod+          32)
(defconstant +rt-math-floor+         33)
(defconstant +rt-math-ceil+          34)
(defconstant +rt-math-trunc+         35)
(defconstant +rt-math-rint+          36)
(defconstant +rt-os-open+            37)
(defconstant +rt-os-close+           38)
(defconstant +rt-os-read+            39)
(defconstant +rt-os-write+           40)
(defconstant +rt-os-lseek+           41)
(defconstant +rt-os-file-length+     42)
(defconstant +rt-os-stat+            43)
(defconstant +rt-os-unlink+          44)
(defconstant +rt-os-rename+          45)
(defconstant +rt-os-mkdir+           46)
(defconstant +rt-os-getcwd+          47)
(defconstant +rt-os-opendir+         48)
(defconstant +rt-os-readdir+         49)
(defconstant +rt-os-closedir+        50)
(defconstant +rt-os-realpath+        51)
(defconstant +rt-os-getenv+          52)
(defconstant +rt-os-real-time-ns+    53)
(defconstant +rt-os-run-time-ns+     54)
(defconstant +rt-os-unix-time+       55)
(defconstant +rt-os-sleep-ns+        56)
(defconstant +rt-os-exit+            57)
(defconstant +rt-os-args+            58)
(defconstant +rt-jit-alloc-code+     59)
(defconstant +rt-save-core+          60)
(defconstant +rt-print-debug+        61)
(defconstant +rt-unwind-search+      62)
(defconstant +rt-memcpy-raw+         63)
(defconstant +rt-memset-raw+         64)
(defconstant +rt-error-trap+         65)
(defconstant +rt-bignum-quot+        66)
(defconstant +rt-os-setenv+          67)
(defconstant +rt-os-chdir+           68)
(defconstant +rt-os-rmdir+           69)
(defconstant +rt-os-chmod+           70)
(defconstant +rt-os-getpid+          71)
(defconstant +rt-os-gethostname+     72)
(defconstant +rt-os-isatty+          73)
(defconstant +rt-os-poll+            74)
(defconstant +rt-os-pipe+            75)
(defconstant +rt-os-spawn+           76)
(defconstant +rt-os-waitpid+         77)
(defconstant +rt-os-kill+            78)
(defconstant +rt-os-lstat+           79)
(defconstant +rt-os-readlink+        80)
(defconstant +rt-ffi-dlopen+         81)
(defconstant +rt-ffi-dlsym+          82)
(defconstant +rt-ffi-dlclose+        83)
(defconstant +rt-ffi-dlerror+        84)
(defconstant +rt-ffi-malloc+         85)
(defconstant +rt-ffi-free+           86)
(defconstant +rt-ffi-make-sap+       87)
(defconstant +rt-ffi-sap-addr+       88)
(defconstant +rt-ffi-mem-ref+        89)
(defconstant +rt-ffi-mem-set+        90)
(defconstant +rt-ffi-call+           91)
(defconstant +rt-ffi-make-callback+  92)
(defconstant +rt-ffi-set-cb-handler+ 93)
(defconstant +rt-os-errno+           94)
(defconstant +rt-thr-create+         95)
(defconstant +rt-thr-current+        96)
(defconstant +rt-thr-join+           97)
(defconstant +rt-thr-yield+          98)
(defconstant +rt-thr-interrupt+      99)
(defconstant +rt-thr-destroy+        100)
(defconstant +rt-thr-check-intr+     101)
(defconstant +rt-mutex-create+       102)
(defconstant +rt-mutex-lock+         103)
(defconstant +rt-mutex-unlock+       104)
(defconstant +rt-cond-create+        105)
(defconstant +rt-cond-wait+          106)
(defconstant +rt-cond-signal+        107)
(defconstant +rt-ffi-vec-ptr+        108)
(defconstant +rt-ffi-copy-to-sap+    109)

(defconstant call-arguments-limit 65536)
(defconstant lambda-parameters-limit 65536)
(defconstant multiple-values-limit 64)
(defconstant lambda-list-keywords
  '(&optional &rest &body &key &allow-other-keys &aux &whole &environment))

;;; ============================================================================
;;; Early Error Hook (upgraded by conditions.lisp once loaded)
;;; ============================================================================

(defvar *error-hook* nil)

(defun %early-error (msg &rest args)
  (if *error-hook*
      (apply *error-hook* msg args)
      (progn
        (%rt-call 61 "COL ERROR:")
        (%rt-call 61 msg)
        (dolist (a args) (%rt-call 61 a))
        (%rt-call 65 1 msg))))

(defun error (datum &rest args)
  (apply #'%early-error datum args))

(defun cerror (continue-fmt datum &rest args)
  (declare (ignore continue-fmt))
  (apply #'error datum args))

(defun warn (datum &rest args)
  (declare (ignore datum args))
  nil)

(defun %undefined-function-error (name)
  (error 'undefined-function :name name))

(defun %coerce-fn-error (obj)
  (if (symbolp obj)
      (error 'undefined-function :name obj)
      (error 'type-error :datum obj :expected-type '(or function symbol))))

(defun %arity-error (fn expected got)
  (error 'simple-program-error
         :format-control "Invalid number of arguments to ~S: expected ~A, got ~D"
         :format-arguments (list fn expected got)))

(defun %key-odd-error (fn)
  (error 'simple-program-error
         :format-control "Odd number of keyword arguments to ~S"
         :format-arguments (list fn)))

(defun %key-unknown-error (fn key)
  (error 'simple-program-error
         :format-control "Unknown keyword argument ~S to ~S"
         :format-arguments (list key fn)))

(defun %type-error (datum expected-type)
  (error 'type-error :datum datum :expected-type expected-type))

(defun %unbound-variable-error (sym)
  (error 'unbound-variable :name sym))

(defun %unwind-error (kind tag)
  (error 'simple-control-error
         :format-control (if (= kind 1)
                             "Attempt to THROW to a tag that does not exist: ~S"
                             "Attempt to RETURN-FROM/GO to an exited dynamic extent: ~S")
         :format-arguments (list tag)))

;;; ============================================================================
;;; Core Type Predicates (Ultra-fast tag / widetag dispatch)
;;; ============================================================================

(defun eq (x y) (eq x y))
(defun null (x) (null x))
(defun not (x) (not x))
(defun consp (x) (consp x))
(defun listp (x) (listp x))
(defun atom (x) (not (consp x)))
(defun symbolp (x) (symbolp x))
(defun functionp (x) (functionp x))
(defun compiled-function-p (x) (functionp x))
(defun characterp (x) (characterp x))
(defun fixnump (x) (%fixnump x))
(defun %otherp-wt (x wt)
  (and (%otherp x) (= (%widetag-of x) wt)))

(defun bignump (x) (%otherp-wt x 5))
(defun integerp (x) (or (%fixnump x) (%otherp-wt x 5)))
(defun ratiop (x) (%otherp-wt x 6))
(defun rationalp (x) (or (%fixnump x) (and (%otherp x) (let ((w (%widetag-of x))) (or (= w 5) (= w 6))))))
(defun single-float-p (x) (%sfloatp x))
(defun short-float-p (x) (%sfloatp x))
(defun double-float-p (x) (%otherp-wt x 4))
(defun long-float-p (x) (%otherp-wt x 4))
(defun floatp (x) (or (%sfloatp x) (%otherp-wt x 4)))
(defun realp (x)
  (or (%fixnump x)
      (%sfloatp x)
      (and (%otherp x)
           (let ((w (%widetag-of x)))
             (or (= w 4) (= w 5) (= w 6))))))
(defun complexp (x) (%otherp-wt x 7))
(defun numberp (x)
  (or (%fixnump x)
      (%sfloatp x)
      (and (%otherp x)
           (let ((w (%widetag-of x)))
             (and (>= w 4) (<= w 7))))))

(defun simple-vector-p (x) (%otherp-wt x 8))
(defun simple-base-string-p (x) (%otherp-wt x 9))
(defun base-string-p (x)
  (or (%otherp-wt x 9)
      (and (%otherp-wt x 20)
           (= (%hdr-data x) 1)
           (%otherp-wt (%obj-ref x 0) 9))))
(defun simple-string-p (x)
  (and (%otherp x)
       (let ((w (%widetag-of x)))
         (or (= w 9) (= w 10)
             (and (= w 20)
                  (= (%hdr-data x) 1)
                  (null (%obj-ref x 0))
                  (= (%obj-ref x 4) 0))))))
(defun stringp (x)
  (and (%otherp x)
       (let ((w (%widetag-of x)))
         (or (= w 9) (= w 10)
             (and (= w 20)
                  (= (%hdr-data x) 1)
                  (let ((d (%obj-ref x 0)))
                    (or (null d)
                        (let ((dw (%widetag-of d)))
                          (or (= dw 9) (= dw 10))))))))))
(defun simple-bit-vector-p (x) (%otherp-wt x 11))
(defun bit-vector-p (x)
  (or (%otherp-wt x 11)
      (and (%otherp-wt x 20)
           (= (%hdr-data x) 1)
           (%otherp-wt (%obj-ref x 0) 11))))
(defun %simple-1d-vector-p (x)
  (and (%otherp x)
       (let ((w (%widetag-of x)))
         (and (>= w 8) (<= w 19)))))
(defun vectorp (x)
  (and (%otherp x)
       (let ((w (%widetag-of x)))
         (or (and (>= w 8) (<= w 19))
             (and (= w 20) (= (%hdr-data x) 1))))))
(defun arrayp (x)
  (and (%otherp x)
       (let ((w (%widetag-of x)))
         (and (>= w 8) (<= w 20)))))
(defun simple-array-p (x)
  (and (%otherp x)
       (let ((w (%widetag-of x)))
         (or (and (>= w 8) (<= w 19))
             (and (= w 20) (= (%obj-ref x 4) 0)))))) ; flags == 0 -> simple multi-dim

(defun hash-table-p (x) (%otherp-wt x 21))
(defun packagep (x) (%otherp-wt x 22))
(defvar *gray-streamp-hook* nil)
(defun streamp (x)
  (or (%otherp-wt x 23)
      (and *gray-streamp-hook* (%instancep x) (funcall *gray-streamp-hook* x))))
(defun readtablep (x) (%otherp-wt x 24))
(defun pathnamep (x) (%otherp-wt x 25))
(defun random-state-p (x) (%otherp-wt x 26))
(defun %sap-p (x) (%otherp-wt x 29))
(defun %instancep-fn (x) (%instancep x))

(defun keywordp (x)
  (and (symbolp x)
       (not (null x))
       (let ((p (%sym-pkg x)))
         (and p
              (if (packagep p)
                  (eq p *keyword-package*)
                  (and (simple-base-string-p p)
                       (%bstring-equal p "KEYWORD")))))))

;;; ============================================================================
;;; Basic String Helper Needed Before arrays.lisp
;;; ============================================================================

(defun %bstring-equal (a b)
  (declare (optimize (speed 3) (safety 0)))
  (let ((la (%hdr-data a))
        (lb (%hdr-data b)))
    (declare (type fixnum la lb))
    (if (not (= la lb))
        nil
        (let ((i 0))
          (declare (type fixnum i))
          (tagbody
           lp
             (when (>= i la) (return-from %bstring-equal t))
             (when (not (= (%raw-u8-ref a i) (%raw-u8-ref b i)))
               (return-from %bstring-equal nil))
             (setq i (+ i 1))
             (go lp))))))

;;; ============================================================================
;;; Equality Predicates: EQL, EQUAL, EQUALP
;;; ============================================================================

(defun eql (x y)
  (locally
      (declare (optimize (speed 3) (safety 0)))
    (cond
      ((eq x y) t)
      ;; Fixnums, chars, single-floats are immediate -> eq handles them (including -0.0 vs +0.0 sfloat!)
      ((and (%otherp x) (%otherp y))
       (let ((wx (%widetag-of x))
             (wy (%widetag-of y)))
         (declare (type fixnum wx wy))
         (when (= wx wy)
           (cond
             ;; Double-float: all 64 IEEE bits (two u32 halves, preserving sign bit & -0.0d0 vs +0.0d0!)
             ((= wx +wt-double-float+)
              (and (= (%raw-u32-ref x 0) (%raw-u32-ref y 0))
                   (= (%raw-u32-ref x 1) (%raw-u32-ref y 1))))
             ;; Bignum: rt_bignum_cmp == 0
             ((= wx +wt-bignum+) (= (%rt-call 6 x y) 0))
             ;; Ratio: equal num and den
             ((= wx +wt-ratio+) (and (eql (%obj-ref x 0) (%obj-ref y 0))
                                     (eql (%obj-ref x 1) (%obj-ref y 1))))
             ;; Complex: eql real and imag
             ((= wx +wt-complex+) (and (eql (%obj-ref x 0) (%obj-ref y 0))
                                       (eql (%obj-ref x 1) (%obj-ref y 1))))
             (t nil)))))
      (t nil))))

(defun equal (x y)
  (declare (optimize (speed 3) (safety 0)))
  (tagbody
   lp
     (when (eq x y) (return-from equal t))
     (when (and (consp x) (consp y))
       (let ((ax (car x)) (ay (car y)))
         (unless (or (eq ax ay) (equal ax ay))
           (return-from equal nil)))
       (setq x (cdr x) y (cdr y))
       (go lp)))
  (if (and (%otherp x) (%otherp y))
      (let ((wx (%widetag-of x))
            (wy (%widetag-of y)))
        (declare (type fixnum wx wy))
        (cond
          ((and (= wx +wt-simple-base-string+) (= wy +wt-simple-base-string+))
           (let ((lx (%hdr-data x))
                 (ly (%hdr-data y)))
             (declare (type fixnum lx ly))
             (when (= lx ly)
               (let ((i 0))
                 (declare (type fixnum i))
                 (tagbody
                  slp
                    (when (>= i lx) (return-from equal t))
                    (unless (= (%raw-u8-ref x i) (%raw-u8-ref y i))
                      (return-from equal nil))
                    (setq i (+ i 1))
                    (go slp))))))
          ((and (= wx wy) (>= wx +wt-double-float+) (<= wx +wt-complex+))
           (eql x y))
          ((and (stringp x) (stringp y))
           (string= x y))
          ((and (bit-vector-p x) (bit-vector-p y))
           (let ((lx (length x))
                 (ly (length y)))
             (when (= lx ly)
               (dotimes (i lx t)
                 (unless (= (bit x i) (bit y i))
                   (return nil))))))
          ((and (= wx +wt-pathname+) (= wy +wt-pathname+))
           (and (equal (%obj-ref x 0) (%obj-ref y 0))
                (equal (%obj-ref x 1) (%obj-ref y 1))
                (equal (%obj-ref x 2) (%obj-ref y 2))
                (equal (%obj-ref x 3) (%obj-ref y 3))
                (equal (%obj-ref x 4) (%obj-ref y 4))
                (equal (%obj-ref x 5) (%obj-ref y 5))))
          (t nil)))
      nil))

(defun equalp (x y)
  (cond
    ((eql x y) t)
    ((and (characterp x) (characterp y))
     (char-equal x y))
    ((and (numberp x) (numberp y))
     (= x y))
    ((and (consp x) (consp y))
     (and (equalp (car x) (car y))
          (equalp (cdr x) (cdr y))))
    ((and (vectorp x) (vectorp y))
     (let ((lx (length x)) (ly (length y)))
       (when (= lx ly)
         (dotimes (i lx t)
           (unless (equalp (aref x i) (aref y i))
             (return nil))))))
    ((and (arrayp x) (arrayp y))
     (when (equal (array-dimensions x) (array-dimensions y))
       (let ((n (array-total-size x)))
         (dotimes (i n t)
           (unless (equalp (row-major-aref x i) (row-major-aref y i))
             (return nil))))))
    ((and (hash-table-p x) (hash-table-p y))
     (when (and (eq (hash-table-test x) (hash-table-test y))
                (= (hash-table-count x) (hash-table-count y)))
       (let ((ok t))
         (maphash (lambda (k v)
                    (multiple-value-bind (v2 found) (gethash k y)
                      (unless (and found (equalp v v2))
                        (setq ok nil))))
                  x)
         ok)))
    ((and (%instancep x) (%instancep y))
     (let ((lay (%inst-layout x)))
       (when (and (eq lay (%inst-layout y))
                  (not (and (simple-vector-p lay) (> (length lay) 0)
                            (eq (svref lay 0) :%clos-class))))
         (let ((n (%hdr-data x)))
           (dotimes (i n t)
             (unless (equalp (%inst-ref x i) (%inst-ref y i))
               (return nil)))))))
    (t nil)))

;;; ============================================================================
;;; Symbols & Properties
;;; ============================================================================

(defun symbol-name (sym)
  (cond
    ((null sym) "NIL")
    ((symbolp sym) (%sym-name sym))
    (t (%type-error sym 'symbol))))

(defun symbol-value (sym)
  (cond
    ((null sym) nil)
    ((symbolp sym)
     (let ((v (%sym-val sym)))
       (when (%unboundp v)
         (%unbound-variable-error sym))
       v))
    (t (%type-error sym 'symbol))))

(defun set (sym val)
  (cond
    ((not (symbolp sym)) (%type-error sym 'symbol))
    ((constantp sym)
     (error 'simple-program-error
            :format-control "Cannot set value of constant symbol ~S"
            :format-arguments (list sym)))
    (t (%sym-set-val sym val))))

(defun (setf symbol-value) (val sym)
  (set sym val))

(defun boundp (sym)
  (cond
    ((null sym) t)
    ((symbolp sym) (not (%unboundp (%sym-val sym))))
    (t (%type-error sym 'symbol))))

(defun makunbound (sym)
  (cond
    ((not (symbolp sym)) (%type-error sym 'symbol))
    ((constantp sym)
     (error 'simple-program-error
            :format-control "Cannot makunbound constant symbol ~S"
            :format-arguments (list sym)))
    (t (%sym-set-val sym (%make-unbound)) sym)))

(defun symbol-function (sym)
  (cond
    ((null sym) (%undefined-function-error nil))
    ((symbolp sym)
     (let ((f (%sym-fn sym)))
       (if (%unboundp f)
           (let ((mf (and *%macro-functions* (gethash sym *%macro-functions*))))
             (cond
               (mf mf)
               ((special-operator-p sym) sym)
               (t (%undefined-function-error sym))))
           f)))
    (t (%type-error sym 'symbol))))

(defun (setf symbol-function) (fn sym)
  (unless (symbolp sym) (%type-error sym 'symbol))
  (unless (functionp fn) (%type-error fn 'function))
  (when (null sym)
    (error 'simple-program-error
           :format-control "Cannot set symbol-function of NIL"
           :format-arguments nil))
  (when *%macro-functions* (remhash sym *%macro-functions*))
  (%sym-set-fn sym fn))

(defun %valid-function-name-p (name)
  (or (symbolp name)
      (and (consp name)
           (eq (car name) 'setf)
           (consp (cdr name))
           (symbolp (car (cdr name)))
           (null (cdr (cdr name))))))

(defvar *%macro-functions* nil)
(defvar *%compiler-macros* nil)
(defvar *%setf-compiler-macros* nil)
(defvar *%symbol-macros* nil)

(defun fboundp (name)
  (cond
    ((null name) nil)
    ((symbolp name)
     (or (not (%unboundp (%sym-fn name)))
         (and *%macro-functions* (not (null (gethash name *%macro-functions*))))
         (special-operator-p name)))
    ((%valid-function-name-p name)
     (not (%unboundp (%sym-setf-fn (car (cdr name))))))
    (t (%type-error name '(or symbol (cons (eql setf) (cons symbol null)))))))

(defun fdefinition (name)
  (cond
    ((symbolp name) (symbol-function name))
    ((%valid-function-name-p name)
     (let ((f (%sym-setf-fn (car (cdr name)))))
       (when (%unboundp f)
         (%undefined-function-error name))
       f))
    (t (%type-error name '(or symbol (cons (eql setf) (cons symbol null)))))))

(defun (setf fdefinition) (fn name)
  (unless (functionp fn) (%type-error fn 'function))
  (cond
    ((symbolp name) (setf (symbol-function name) fn))
    ((%valid-function-name-p name)
     (%sym-set-setf-fn (car (cdr name)) fn))
    (t (%type-error name '(or symbol (cons (eql setf) (cons symbol null)))))))

(defun fmakunbound (name)
  (cond
    ((symbolp name)
     (unless (null name)
       (%sym-set-fn name (%make-unbound))
       (when *%macro-functions* (remhash name *%macro-functions*)))
     name)
    ((%valid-function-name-p name)
     (%sym-set-setf-fn (car (cdr name)) (%make-unbound))
     name)
    (t (%type-error name '(or symbol (cons (eql setf) (cons symbol null)))))))

(defun symbol-package (sym)
  (cond
    ((null sym) *cl-package*)
    ((symbolp sym)
     (let ((p (%sym-pkg sym)))
       (if (packagep p) p nil)))
    (t (%type-error sym 'symbol))))

(defun symbol-plist (sym)
  (cond
    ((null sym) nil)
    ((symbolp sym) (%sym-plist sym))
    (t (%type-error sym 'symbol))))

(defun (setf symbol-plist) (plist sym)
  (unless (symbolp sym) (%type-error sym 'symbol))
  (when (null sym)
    (error 'simple-program-error
           :format-control "Cannot set plist of NIL"
           :format-arguments nil))
  (%sym-set-plist sym plist))

(defun getf (plist indicator &optional default)
  (let ((cur plist))
    (tagbody
     lp
       (when (null cur) (return-from getf default))
       (when (eq (car cur) indicator)
         (return-from getf (car (cdr cur))))
       (setq cur (cdr (cdr cur)))
       (go lp))))

(defun %putf (plist indicator val)
  (let ((cur plist))
    (tagbody
     lp
       (when (null cur)
         (return-from %putf (cons indicator (cons val plist))))
       (when (eq (car cur) indicator)
         (rplaca (cdr cur) val)
         (return-from %putf plist))
       (setq cur (cdr (cdr cur)))
       (go lp))))

(defun %remf (plist indicator)
  (cond
    ((null plist) (values nil nil))
    ((eq (car plist) indicator) (values (cdr (cdr plist)) t))
    (t (let ((prev (cdr plist))
             (cur (cdr (cdr plist))))
         (tagbody
          lp
            (when (null cur) (return-from %remf (values plist nil)))
            (when (eq (car cur) indicator)
              (rplacd prev (cdr (cdr cur)))
              (return-from %remf (values plist t)))
            (setq prev (cdr cur))
            (setq cur (cdr (cdr cur)))
            (go lp))))))

(defun %getf2 (plist indicator)
  (let ((cur plist))
    (tagbody
     lp
       (when (null cur) (return-from %getf2 nil))
       (when (eq (car cur) indicator)
         (return-from %getf2 (car (cdr cur))))
       (setq cur (cdr (cdr cur)))
       (go lp))))

(defun %get2 (sym indicator)
  (cond
    ((null sym) nil)
    ((symbolp sym)
     (let ((cur (%sym-plist sym)))
       (tagbody
        lp
          (when (null cur) (return-from %get2 nil))
          (when (eq (car cur) indicator)
            (return-from %get2 (car (cdr cur))))
          (setq cur (cdr (cdr cur)))
          (go lp))))
    (t (%type-error sym 'symbol))))

(defun get (sym indicator &optional default)
  (cond
    ((null sym) default)
    ((symbolp sym)
     (let ((cur (%sym-plist sym)))
       (tagbody
        lp
          (when (null cur) (return-from get default))
          (when (eq (car cur) indicator)
            (return-from get (car (cdr cur))))
          (setq cur (cdr (cdr cur)))
          (go lp))))
    (t (%type-error sym 'symbol))))

(defun (setf get) (val sym indicator &optional default)
  (declare (ignore default))
  (setf (symbol-plist sym) (%putf (symbol-plist sym) indicator val))
  val)

(defun remprop (sym indicator)
  (multiple-value-bind (new-pl removed) (%remf (symbol-plist sym) indicator)
    (when removed (setf (symbol-plist sym) new-pl))
    removed))

(defun make-symbol (name)
  (unless (stringp name) (%type-error name 'string))
  (%alloc-symbol (if (simple-base-string-p name) name (coerce name 'simple-base-string))))

(defun copy-symbol (sym &optional copy-props)
  (let ((ns (make-symbol (symbol-name sym))))
    (when copy-props
      (when (boundp sym) (setf (symbol-value ns) (symbol-value sym)))
      (when (fboundp sym) (setf (symbol-function ns) (symbol-function sym)))
      (setf (symbol-plist ns) (copy-list (symbol-plist sym))))
    ns))

(defvar *gensym-counter* 0)

(defun %int-to-bstring (n)
  (if (= n 0)
      "0"
      (let ((neg (< n 0))
            (v (if (< n 0) (- 0 n) n))
            (digits nil)
            (len 0))
        (tagbody
         lp
           (when (= v 0) (go dn))
           (if (fixnump v)
               (progn
                 (setq digits (cons (+ 48 (%fixnum-rem v 10)) digits))
                 (setq v (%fixnum-div v 10)))
               (multiple-value-bind (q r) (truncate v 10)
                 (setq digits (cons (+ 48 r) digits))
                 (setq v q)))
           (setq len (+ len 1))
           (go lp)
         dn)
        (when neg (setq len (+ len 1)))
        (let ((s (%alloc-vec 9 len 1))
              (i 0))
          (when neg
            (%raw-u8-set s 0 45)
            (setq i 1))
          (dolist (d digits)
            (%raw-u8-set s i d)
            (setq i (+ i 1)))
          s))))

(defun %concat-bstrings (a b)
  (let* ((la (%hdr-data a))
         (lb (%hdr-data b))
         (res (%alloc-vec 9 (+ la lb) 1)))
    (dotimes (i la) (%raw-u8-set res i (%raw-u8-ref a i)))
    (dotimes (i lb) (%raw-u8-set res (+ la i) (%raw-u8-ref b i)))
    res))

(defun gensym (&optional (x "G"))
  (cond
    ((and (integerp x) (>= x 0))
     (make-symbol (%concat-bstrings "G" (%int-to-bstring x))))
    ((stringp x)
     (let ((c *gensym-counter*))
       (unless (and (integerp c) (>= c 0))
         (%type-error c '(integer 0)))
       (setq *gensym-counter* (+ c 1))
       (let ((pstr (if (simple-base-string-p x) x (coerce x 'simple-base-string))))
         (make-symbol (%concat-bstrings pstr (%int-to-bstring c))))))
    (t (%type-error x '(or string (integer 0))))))

(defvar *gentemp-counter* 0)

(defun gentemp (&optional (prefix "T") (package *package*))
  (unless (stringp prefix) (%type-error prefix 'string))
  (let ((pkg (cond
               ((packagep package) package)
               ((or (stringp package) (symbolp package) (characterp package))
                (or (find-package package)
                    (error 'package-error :package package)))
               (t (%type-error package '(or package string symbol character))))))
    (let ((pstr (if (simple-base-string-p prefix) prefix (coerce prefix 'simple-base-string))))
      (tagbody
       lp
         (let* ((c *gentemp-counter*)
                (name (%concat-bstrings pstr (%int-to-bstring c))))
           (setq *gentemp-counter* (+ c 1))
           (multiple-value-bind (sym status) (find-symbol name pkg)
             (declare (ignore sym))
             (when (null status)
               (return-from gentemp (intern name pkg)))))
         (go lp)))))

;;; ============================================================================
;;; Functional Utilities, VALUES, FUNCALL, APPLY
;;; ============================================================================

(defun identity (x) x)

(defun constantly (val)
  (lambda (&rest args)
    (declare (ignore args))
    val))

(defun complement (fn)
  (lambda (&rest args)
    (not (apply fn args))))

(defun %values-vec (vec n)
  (macrolet ((dispatch (limit)
               `(cond
                  ,@(loop for count from 9 below limit
                          collect `((= n ,count) (values ,@(loop for i below count
                                                               collect `(%svref vec ,i)))))
                  (t (error 'program-error)))))
    (dispatch 64)))

(defun values-list (list)
  (unless (listp list) (%type-error list 'list))
  (let ((n (length list)))
    (when (>= n multiple-values-limit) (error 'program-error))
    (cond
      ((= n 0) (values))
      ((= n 1) (values (car list)))
      ((= n 2) (values (car list) (car (cdr list))))
      ((= n 3) (let ((r1 (cdr list)))
                 (values (car list) (car r1) (car (cdr r1)))))
      ((= n 4) (let* ((r1 (cdr list)) (r2 (cdr r1)))
                 (values (car list) (car r1) (car r2) (car (cdr r2)))))
      ((= n 5) (let* ((r1 (cdr list)) (r2 (cdr r1)) (r3 (cdr r2)))
                 (values (car list) (car r1) (car r2) (car r3) (car (cdr r3)))))
      ((= n 6) (let* ((r1 (cdr list)) (r2 (cdr r1)) (r3 (cdr r2)) (r4 (cdr r3)))
                 (values (car list) (car r1) (car r2) (car r3) (car r4) (car (cdr r4)))))
      ((= n 7) (let* ((r1 (cdr list)) (r2 (cdr r1)) (r3 (cdr r2)) (r4 (cdr r3)) (r5 (cdr r4)))
                 (values (car list) (car r1) (car r2) (car r3) (car r4) (car r5) (car (cdr r5)))))
      ((= n 8) (let* ((r1 (cdr list)) (r2 (cdr r1)) (r3 (cdr r2)) (r4 (cdr r3))
                      (r5 (cdr r4)) (r6 (cdr r5)) (r7 (cdr r6)))
                 (values (car list) (car r1) (car r2) (car r3) (car r4) (car r5) (car r6) (car r7))))
      (t (let ((vec (%alloc-vec 8 n 8))
               (i 0))
           (dolist (x list)
             (%svset vec i x)
             (setq i (+ i 1)))
           (%values-vec vec n))))))

(defun values (&rest args)
  (values-list args))

(defun %coerce-fn (fn-designator)
  (cond
    ((functionp fn-designator) fn-designator)
    ((symbolp fn-designator)
     (let ((f (and (not (null fn-designator)) (%sym-fn fn-designator))))
       (if (and f (not (%unboundp f)))
           f
           (%undefined-function-error fn-designator))))
    (t (%type-error fn-designator '(or function symbol)))))

(defun funcall (fn &rest args)
  (apply fn args))

(defun apply (fn &rest args)
  (when (null args)
    (error "APPLY requires at least 2 arguments"))
  (let ((f (%coerce-fn fn)))
    ;; Fast path: 1 arg which is a list
    (if (null (cdr args))
        (let* ((lst (car args))
               (len (length lst))
               (vec (%alloc-vec 8 len 8))
               (i 0))
          (dolist (x lst)
            (%svset vec i x)
            (setq i (+ i 1)))
          (%apply-vec f vec))
        ;; Spread leading args + final list
        (let ((lead-len 0)
              (cur args))
          (tagbody
           lp1
             (when (null (cdr cur)) (go dn1))
             (setq lead-len (+ lead-len 1))
             (setq cur (cdr cur))
             (go lp1)
           dn1)
          (let* ((last-list (car cur))
                 (total (+ lead-len (length last-list)))
                 (vec (%alloc-vec 8 total 8))
                 (i 0)
                 (p args))
            (tagbody
             lp2
               (when (>= i lead-len) (go dn2))
               (%svset vec i (car p))
               (setq p (cdr p))
               (setq i (+ i 1))
               (go lp2)
             dn2)
            (dolist (x last-list)
              (%svset vec i x)
              (setq i (+ i 1)))
            (%apply-vec f vec))))))

;;; ============================================================================
;;; Runtime Macro Registry & MACROEXPAND
;;; ============================================================================

;; Keep function and variable definitions independent of user symbol plists.
(setq *%macro-functions* (make-hash-table :test 'eq))
(setq *%compiler-macros* (make-hash-table :test 'eq))
(setq *%setf-compiler-macros* (make-hash-table :test 'eq))
(setq *%symbol-macros* (make-hash-table :test 'eq))

(defvar *macro-table* nil)
(defvar *macroexpand-hook* #'funcall)

(defun %install-macro (name fn)
  (setf (macro-function name) fn)
  name)

(defun macro-function (sym &optional env)
  (when (symbolp sym)
    (when (and env (consp env) (eq (car env) :%col-env))
      (let ((entry (assoc sym (caddr env) :test #'eq)))
        (when entry (return-from macro-function (cdr entry)))))
    (when (and sym (%unboundp (%sym-fn sym)))
      (values (gethash sym *%macro-functions*)))))

(defun (setf macro-function) (fn sym &optional env)
  (declare (ignore env))
  (if (null fn)
      (remhash sym *%macro-functions*)
      (progn
        (unless (null sym) (%sym-set-fn sym (%make-unbound)))
        (setf (gethash sym *%macro-functions*) fn)))
  fn)

(defun compiler-macro-function (name &optional env)
  (declare (ignore env))
  (cond
    ((symbolp name) (values (gethash name *%compiler-macros*)))
    ((and (consp name) (eq (car name) 'setf) (symbolp (cadr name)))
     (values (gethash (cadr name) *%setf-compiler-macros*)))
    (t nil)))

(defun (setf compiler-macro-function) (fn name &optional env)
  (declare (ignore env))
  (cond
    ((symbolp name)
     (if (null fn)
         (remhash name *%compiler-macros*)
         (setf (gethash name *%compiler-macros*) fn)))
    ((and (consp name) (eq (car name) 'setf) (symbolp (cadr name)))
     (if (null fn)
         (remhash (cadr name) *%setf-compiler-macros*)
         (setf (gethash (cadr name) *%setf-compiler-macros*) fn))))
  fn)

(defun %symbol-macro-expansion (sym &optional env)
  "Return (values expansion found-p) for symbol macro SYM."
  (when (and env (consp env) (eq (car env) :%col-env))
    (let ((entry (assoc sym (cadddr env) :test #'eq)))
      (when entry
        (if (eq (cdr entry) :%shadowed)
            (return-from %symbol-macro-expansion (values nil nil))
            (return-from %symbol-macro-expansion (values (cdr entry) t))))))
  (let ((cell (gethash sym *%symbol-macros*)))
    (if (consp cell)
        (values (car cell) t)
        (values nil nil))))

(defun %install-symbol-macro (sym expansion)
  (unless (symbolp sym) (%type-error sym 'symbol))
  (when (or (constantp sym) (logbitp 0 (%sym-flags sym)))
    (error 'simple-program-error
           :format-control "Cannot define a symbol macro for ~S"
           :format-arguments (list sym)))
  (setf (gethash sym *%symbol-macros*) (cons expansion nil))
  sym)

(defun special-operator-p (sym)
  (unless (symbolp sym) (%type-error sym 'symbol))
  (not (null (member sym '(block catch eval-when flet function go if labels let let*
                           load-time-value locally macrolet multiple-value-call
                           multiple-value-prog1 progn progv quote return-from setq
                           symbol-macrolet tagbody the throw unwind-protect)))))

(defun macroexpand-1 (form &optional env)
  (cond
    ((symbolp form)
     (multiple-value-bind (exp found) (%symbol-macro-expansion form env)
       (if found
           (values exp t)
           (values form nil))))
    ((and (consp form) (symbolp (car form)))
     (let ((mf (macro-function (car form) env)))
       (if mf
           (values (funcall (or *macroexpand-hook* #'funcall) mf form env) t)
           (values form nil))))
    (t (values form nil))))

(defun macroexpand (form &optional env)
  (let ((ever nil))
    (tagbody
     lp
       (multiple-value-bind (exp expanded) (macroexpand-1 form env)
         (when expanded
           (setq form exp)
           (setq ever t)
           (go lp))))
    (values form ever)))

(defun constantp (form &optional env)
  (declare (ignore env))
  (cond
    ((null form) t)
    ((eq form t) t)
    ((keywordp form) t)
    ((symbolp form)
     (not (= (logand (%sym-flags form) 2) 0)))
    ((consp form) (eq (car form) 'quote))
    (t t)))

(defun proclaim (decl-spec)
  (unless (and (consp decl-spec) (symbolp (car decl-spec)) (list-length decl-spec))
    (%type-error decl-spec 'cons))
  (let ((head (car decl-spec)))
    (cond
      ((eq head 'special)
       (dolist (s (cdr decl-spec))
         (unless (symbolp s) (%type-error s 'symbol))
         (%sym-set-flags s (logior (%sym-flags s) 1))))
      ((eq head 'optimize)
       (dolist (q (cdr decl-spec))
         (cond
           ((symbolp q)
            (unless (or (eq q 'speed) (eq q 'safety) (eq q 'space) (eq q 'debug) (eq q 'compilation-speed))
              (%type-error q '(member speed safety space debug compilation-speed))))
           ((and (consp q) (consp (cdr q)) (null (cddr q)))
            (let ((nm (car q)) (lv (cadr q)))
              (unless (or (eq nm 'speed) (eq nm 'safety) (eq nm 'space) (eq nm 'debug) (eq nm 'compilation-speed))
                (%type-error nm '(member speed safety space debug compilation-speed)))
              (unless (and (integerp lv) (>= lv 0) (<= lv 3))
                (%type-error lv '(integer 0 3)))))
           (t (%type-error q 'list)))))))
  nil)

(defun function-lambda-expression (fn)
  (unless (functionp fn)
    (error "FUNCTION-LAMBDA-EXPRESSION: not a function: ~S" fn))
  (values nil t (%obj-ref fn 2)))

;;; ============================================================================
;;; Early Package Globals (Populated by packages.lisp at startup)
;;; ============================================================================

(defvar *cl-package* nil)
(defvar *keyword-package* nil)
(defvar *cl-user-package* nil)
(defvar *package* nil)
(defvar *all-packages* nil)

;;; ============================================================================
;;; Basic Cons/Car/Cdr/List Functions (So Symbol Functions Always Exist)
;;; ============================================================================

(defun cons (a b) (cons a b))
(defun car (x) (car x))
(defun cdr (x) (cdr x))
(defun rplaca (c v) (rplaca c v))
(defun rplacd (c v) (rplacd c v))
(defun (setf car) (v c) (rplaca c v) v)
(defun (setf cdr) (v c) (rplacd c v) v)
(defun list (&rest args) args)
(defun svref (v i)
  (unless (simple-vector-p v) (%type-error v 'simple-vector))
  (let ((n (%hdr-data v)))
    (unless (and (fixnump i) (>= i 0) (< i n))
      (%type-error i `(integer 0 (,n))))
    (%svref v i)))
(defun (setf svref) (val v i)
  (unless (simple-vector-p v) (%type-error v 'simple-vector))
  (let ((n (%hdr-data v)))
    (unless (and (fixnump i) (>= i 0) (< i n))
      (%type-error i `(integer 0 (,n))))
    (%svset v i val)))
(defun %svset (v i val) (%svset v i val))
(defun %alloc-vec (wt len elem-sz) (%alloc-vec wt len elem-sz))
(defun %alloc-instance (layout nslots) (%alloc-instance layout nslots))
(defun %alloc-func (code name) (%alloc-func code name))
(defun %inst-layout (obj) (%inst-layout obj))
(defun %inst-ref (obj idx) (%inst-ref obj idx))
(defun %inst-set (obj idx val) (%inst-set obj idx val))
(defun %instancep (obj) (%instancep obj))
(defun %hdr-data (obj) (%hdr-data obj))
(defun %widetag-of (obj) (%widetag-of obj))
(defun %tag-of (obj) (%tag-of obj))
(defun %otherp (obj) (%otherp obj))
(defun %unboundp (x) (%unboundp x))
(defun %make-unbound () (%make-unbound))
(defun %sym-val (s) (%sym-val s))
(defun %sym-set-val (s v) (%sym-set-val s v))
(defun %sym-fn (s) (%sym-fn s))
(defun %sym-set-fn (s f) (%sym-set-fn s f))
(defun %sym-setf-fn (s) (%sym-setf-fn s))
(defun %sym-set-setf-fn (s f) (%sym-set-setf-fn s f))
(defun %sym-name (s) (%sym-name s))
(defun %sym-pkg (s) (%sym-pkg s))
(defun %sym-set-pkg (s p) (%sym-set-pkg s p))
(defun %sym-plist (s) (%sym-plist s))
(defun %sym-set-plist (s p) (%sym-set-plist s p))
(defun %sym-flags (s) (%sym-flags s))
(defun %sym-set-flags (s f) (%sym-set-flags s f))
(defun %obj-ref (obj word-idx) (%obj-ref obj word-idx))
(defun %obj-set (obj word-idx val) (%obj-set obj word-idx val))
(defun %raw-u8-ref (v i) (%raw-u8-ref v i))
(defun %raw-u8-set (v i x) (%raw-u8-set v i x))
(defun %raw-u32-ref (v i) (%raw-u32-ref v i))
(defun %raw-u32-set (v i x) (%raw-u32-set v i x))
(defun %raw-u64-ref (v i) (%raw-u64-ref v i))
(defun %raw-u64-set (v i x) (%raw-u64-set v i x))
(defun %raw-f32-ref (v i) (%raw-f32-ref v i))
(defun %raw-f32-set (v i x) (%raw-f32-set v i x))
(defun %raw-f64-ref (v i) (%raw-f64-ref v i))
(defun %raw-f64-set (v i x) (%raw-f64-set v i x))
(defun %dfloat-bits (d) (%dfloat-bits d))
(defun %rt-jit-alloc-code (bytes consts debug-info)
  (%rt-call 59 bytes consts debug-info))
(defun %sfloat-bits (f)
  ;; Extract IEEE-754 32-bit float bits from immediate single-float (stored in bits 32..63)
  (let ((v (%alloc-vec 13 1 4))) ; WT_VEC_F32 = 13
    (%raw-f32-set v 0 f)
    (%raw-u32-ref v 0)))

