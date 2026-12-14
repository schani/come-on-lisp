;;;; Adversarial micro-benchmarks, round 15: COL, SBCL and compiled CLISP
(in-package #:cl-user)

(defvar *adv-sink* nil)
(defvar *adv-only* nil)

(defun adv-run (name fn)
  (when (or (null *adv-only*) (search *adv-only* name))
    (handler-case
        (progn
          (setq *adv-sink* (funcall fn))
          (let ((best nil) (res nil))
            (dotimes (i 3)
              (let* ((t0 (get-internal-real-time)) (r (funcall fn))
                     (dt (/ (float (- (get-internal-real-time) t0) 1d0)
                            (/ internal-time-units-per-second 1000d0))))
                (setq res r)
                (when (or (null best) (< dt best)) (setq best dt))))
            (format t "~&RESULT ~A ~,3F ~A~%" name best
                    (let ((s (prin1-to-string res)))
                      (substitute #\_ #\Space (if (> (length s) 40) (subseq s 0 40) s))))))
      (error (e)
        (format t "~&RESULT ~A ERROR ~A~%" name
                (substitute #\Space #\Newline (princ-to-string e)))))
    (finish-output)))

(defvar *adv-benches* nil)
(defmacro defbench (name &body body)
  `(push (cons ,name (lambda () ,@body)) *adv-benches*))

(defmacro repeat15 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row15 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat15 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun bstr15 (s)
  (make-array (length s) :element-type 'base-char :initial-contents s))

(defun wstr15 (s)
  (make-array (length s) :element-type 'character :initial-contents s))

(defun fold15 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest15 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest15 (s)
  (let ((h 0))
    (dotimes (i (length s) h)
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP15 — Compiler, IR, Type Propagation & Codegen (9 benchmarks)
;;; ============================================================================

(deftype r15-f64 () 'double-float)

(defstruct (r15-raw-s (:copier copy-r15-raw-s))
  (a 0.0d0 :type r15-f64)
  (b 0.0d0 :type (double-float 0.0d0 *))
  (z #C(0.0d0 0.0d0) :type (complex double-float)))

(defclass r15-tc-cls () ((v :initarg :v :reader r15-tc-v)))

(declaim (notinline r15-stencil-5arr r15-f32-inv-loop r15-compound-typecase
                    r15-decl-sstr-vect r15-apply-sum12))

(defun r15-stencil-5arr (a b c d out alpha beta n)
  (declare (type (simple-array double-float (*)) a b c d out)
           (type double-float alpha beta)
           (type fixnum n))
  (dotimes (i n)
    (setf (aref out i)
          (+ (* (aref a i) (aref b i))
             (* (aref c i) (aref d i))
             (/ alpha (sqrt beta)))))
  (aref out (1- n)))

(defun r15-f32-inv-loop (a out x y n)
  (declare (type (simple-array single-float (*)) a out)
           (type single-float x y)
           (type fixnum n))
  (dotimes (i n)
    (setf (aref out i)
          (+ (aref a i) (/ (+ x 1.0f0) (+ y 2.0f0)))))
  (aref out (1- n)))

(defun r15-compound-typecase (x)
  (typecase x
    (fixnum (logand #xfff (+ x 7)))
    ((double-float 0.0d0 *) (truncate (* x 10.0d0)))
    ((simple-array double-float (* *)) (truncate (aref x 0 0)))
    (string (length x))
    (r15-tc-cls (r15-tc-v x))
    (t 0)))

(defun r15-decl-sstr-vect (s v n)
  (declare (type simple-string s)
           (type (vector t) v)
           (type fixnum n))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i n acc)
      (setf acc (logand #xffffff (+ acc (char-code (char s i)) (the fixnum (aref v i))))))))

;; 1.1 Mutually tail-recursive, multi-value, 7-arg, and complex local labels/flet
(row15 "comp15/labels-mutual-mv-7arg-complex" 120
  (labels ((even-f (n a b)
             (declare (type fixnum n) (type double-float a b))
             (if (<= n 0) (+ a b) (odd-f (1- n) (+ a 0.25d0) (* b 0.999d0))))
           (odd-f (n a b)
             (declare (type fixnum n) (type double-float a b))
             (if (<= n 0) (- a b) (even-f (1- n) (* a 0.998d0) (+ b 0.125d0))))
           (pair-f (n x y)
             (declare (type fixnum n) (type double-float x y))
             (if (<= n 0)
                 (values x y)
                 (multiple-value-bind (u v) (pair-f (1- n) (+ x 0.5d0) (- y 0.25d0))
                   (declare (type double-float u v))
                   (values (+ u 0.125d0) (+ v 0.0625d0)))))
           (sum7 (a b c d e f g)
             (declare (type double-float a b c d e f g))
             (+ a b c d e f g))
           (cpx-step (n z)
             (declare (type fixnum n) (type (complex double-float) z))
             (if (<= n 0)
                 z
                 (cpx-step (1- n) (+ (* z #C(0.999d0 0.005d0)) #C(0.01d0 -0.005d0))))))
    (let ((acc 0.0d0)
          (s0 (float s 1.0d0)))
      (declare (type double-float acc s0))
      (dotimes (i 40)
        (let ((d (float i 1.0d0)))
          (declare (type double-float d))
          (incf acc (even-f 16 (+ s0 d) 1.0d0))
          (multiple-value-bind (u v) (pair-f 10 d s0)
            (declare (type double-float u v))
            (incf acc (+ u v)))
          (incf acc (sum7 d (+ d 1.0d0) (+ d 2.0d0) (+ d 3.0d0)
                          (+ d 4.0d0) (+ d 5.0d0) s0))
          (let ((cz (cpx-step 12 (complex (+ 1.0d0 (* 0.01d0 d)) -0.25d0))))
            (declare (type (complex double-float) cz))
            (incf acc (+ (realpart cz) (imagpart cz))))))
      (fdigest15 acc))))

;; 1.2 logbitp with runtime index & high bits 62/63 on u64/s64
(row15 "comp15/logbitp-runtime-idx-and-u64-hi-bit" 100
  (let ((u (logand #xffffffffffffffff (+ #x8123456789abcdef (* s #x100010001))))
        (sv (- #x4000000000000000 (* s 97)))
        (hits 0))
    (declare (type (unsigned-byte 64) u)
             (type (signed-byte 64) sv)
             (type fixnum hits))
    (dotimes (i 2048 hits)
      (let ((k (logand i 63)))
        (declare (type (integer 0 63) k))
        (when (logbitp k u) (incf hits))
        (when (logbitp 63 u) (incf hits 3))
        (when (logbitp 62 sv) (incf hits 5))
        (setf u (logand #xffffffffffffffff (+ (* u 6364136223846793005) 1442695040888963407)))
        (setf sv (- sv 17))))))

;; 1.3 boole on u64 (eqv/nand/nor/orc1/orc2) + runtime boole op on fixnums
(let ((ops (make-array 8 :initial-contents
                       (list boole-and boole-ior boole-xor boole-eqv
                             boole-andc1 boole-andc2 boole-orc1 boole-nand))))
  (row15 "comp15/boole-u64-ops-and-runtime-op" 120
    (let ((a (logand #xffffffffffffffff (+ #x123456789abcdef0 (* s 131))))
          (b (logand #xffffffffffffffff (+ #xfedcba9876543210 (* s 257))))
          (fx (+ 1000 s))
          (fy (+ 7777 (* s 3)))
          (acc 0))
      (declare (type (unsigned-byte 64) a b)
               (type fixnum fx fy acc))
      (dotimes (i 1024)
        (let* ((t1 (logand #xffffffffffffffff (boole boole-eqv a b)))
               (t2 (logand #xffffffffffffffff (boole boole-nand t1 a)))
               (t3 (logand #xffffffffffffffff (boole boole-orc1 t2 b)))
               (op (svref ops (logand i 7))))
          (declare (type (unsigned-byte 64) t1 t2 t3))
          (setf a (logand #xffffffffffffffff (logxor t1 t3))
                b (logand #xffffffffffffffff (+ t2 i)))
          (setf fx (logand #xffffff (boole op fx fy))
                fy (logand #xffffff (+ fy 37)))
          (setf acc (logand #xffffff (+ acc fx (logand t3 #xff))))))
      (logand #xffffff (+ acc (ldb (byte 16 40) a))))))

;; 1.4 ash on u64/s64 with variable signed & positive shift counts
(row15 "comp15/ash-u64-s64-variable-signed-count" 120
  (let ((u (logand #xffffffffffffffff (+ #x0123456789abcdef (* s #x10001))))
        (sv (+ -1234567890123456 (* s 1009)))
        (acc 0))
    (declare (type (unsigned-byte 64) u)
             (type (signed-byte 64) sv)
             (type fixnum acc))
    (dotimes (i 1024)
      (let ((k (- (logand i 31) 15))
            (p (logand i 15)))
        (declare (type (integer -15 16) k)
                 (type (integer 0 15) p))
        (let ((u1 (logand #xffffffffffffffff (ash u k)))
              (u2 (logand #xffffffffffffffff (ash u p)))
              (s1 (ash sv (- p))))
          (declare (type (unsigned-byte 64) u1 u2)
                   (type (signed-byte 64) s1))
          (setf u (logand #xffffffffffffffff (logxor u1 u2 #x9e3779b97f4a7c15))
                sv (logxor s1 #x55555555))
          (setf acc (logand #xffffff (+ acc (logand u #xffff) (logand sv #xffff)))))))
    acc))

;; 1.5 rem / mod on fixnum with runtime signed divisor
(row15 "comp15/rem-mod-fixnum-signed-runtime-divisor" 160
  (let ((acc 0)
        (a (+ 100000 (* s 7919))))
    (declare (type fixnum acc a))
    (dotimes (i 2048 acc)
      (let* ((mag (+ 3 (logand i 63)))
             (d (if (zerop (logand i 1)) mag (- mag)))
             (num (if (zerop (logand i 2)) (+ a i) (- (+ a i)))))
        (declare (type fixnum mag d num))
        (setf acc (logand #xffffff (+ acc (rem num d) (mod num d))))))))

;; 1.6 min / max mixed double-float/single-float + fixnum ReLU/clamp
(let ((df (make-array 512 :element-type 'double-float))
      (sf (make-array 512 :element-type 'single-float)))
  (dotimes (i 512)
    (setf (aref df i) (* 0.01d0 (- (mod (* i 37) 400) 200))
          (aref sf i) (* 0.01f0 (- (mod (* i 41) 400) 200))))
  (row15 "comp15/minmax-mixed-float-fixnum-relu-clamp" 200
    (let ((dsum 0.0d0) (ssum 0.0f0))
      (declare (type double-float dsum) (type single-float ssum))
      (dotimes (i 512)
        (let* ((x (aref df i))
               (y (aref sf i))
               (rx (max x 0))
               (cx (min (max x -1) 1))
               (ry (max y 0))
               (cy (min (max y -1) 1)))
          (declare (type double-float x) (type single-float y)
                   (type real rx cx ry cy))
          (incf dsum (+ rx cx))
          (incf ssum (+ ry cy))))
      (logand #xffffff (+ (fdigest15 dsum) (fdigest15 ssum) s)))))

;; 1.7 5-array double-float stencil + loop-invariant fdiv/fsqrt & f32
(let ((a (make-array 512 :element-type 'double-float))
      (b (make-array 512 :element-type 'double-float))
      (c (make-array 512 :element-type 'double-float))
      (d (make-array 512 :element-type 'double-float))
      (out (make-array 512 :element-type 'double-float :initial-element 0.0d0))
      (fa (make-array 512 :element-type 'single-float))
      (fout (make-array 512 :element-type 'single-float :initial-element 0.0f0)))
  (dotimes (i 512)
    (setf (aref a i) (* 0.005d0 (1+ i))
          (aref b i) (* 0.003d0 (1+ (mod i 29)))
          (aref c i) (* -0.002d0 (1+ (mod i 19)))
          (aref d i) (* 0.007d0 (1+ (mod i 13)))
          (aref fa i) (* 0.01f0 (1+ i))))
  (row15 "comp15/5array-stencil-and-invariant-fdiv-fsqrt-f32" 220
    (let ((r1 (r15-stencil-5arr a b c d out (+ 2.0d0 (* 0.1d0 s)) (+ 4.0d0 (* 0.25d0 s)) 512))
          (r2 (r15-f32-inv-loop fa fout (+ 1.0f0 (* 0.05f0 s)) (+ 2.0f0 (* 0.05f0 s)) 512)))
      (logand #xffffff (+ (fdigest15 r1) (fdigest15 r2))))))

;; 1.8 defstruct with deftype, range-qualified double-float, and complex slots
(let ((st (make-r15-raw-s :a 1.0d0 :b 2.0d0 :z #C(1.0d0 0.25d0))))
  (row15 "comp15/defstruct-deftype-range-and-complex-slots" 180
    (setf (r15-raw-s-a st) (float (+ 1 s) 1.0d0)
          (r15-raw-s-b st) (float (+ 2 s) 1.0d0)
          (r15-raw-s-z st) #C(1.0d0 0.25d0))
    (dotimes (i 512)
      (setf (r15-raw-s-a st) (+ (* (r15-raw-s-a st) 0.999d0) 0.125d0)
            (r15-raw-s-b st) (+ (* (r15-raw-s-b st) 0.998d0) 0.25d0)
            (r15-raw-s-z st) (+ (* (r15-raw-s-z st) #C(0.999d0 0.005d0)) #C(0.01d0 -0.002d0))))
    (logand #xffffff (+ (fdigest15 (r15-raw-s-a st))
                        (fdigest15 (r15-raw-s-b st))
                        (fdigest15 (realpart (r15-raw-s-z st)))))))

;; 1.9 Non-local go in labels sibling + compound typecase + simple-string/(vector t) decl
(let* ((mat (make-array '(2 2) :element-type 'double-float :initial-element 3.5d0))
       (obj (make-instance 'r15-tc-cls :v 19))
       (vals (vector 11 2.5d0 mat "hello" obj nil 42 7.25d0))
       (sstr (bstr15 "abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ01"))
       (vt (make-array 64 :initial-element 3)))
  (row15 "comp15/labels-nonlocal-go-and-compound-typecase" 160
    (let ((acc 0))
      (declare (type fixnum acc))
      (block done
        (tagbody
          (labels ((bail (v) (incf acc (the fixnum v)) (go finish))
                   (step-fn (x)
                     (declare (type fixnum x))
                     (if (= x 999999) (bail x) (logand #xffff (+ (* x 5) 3)))))
            (dotimes (i 256)
              (incf acc (step-fn (+ i s)))
              (incf acc (r15-compound-typecase (svref vals (logand i 7))))))
          (setf acc (logand #xffffff (+ acc (r15-decl-sstr-vect sstr vt 64))))
         finish))
      (logand #xffffff acc))))

;;; ============================================================================
;;; 2. GC15 — GC, Allocator, Write Barriers, Trampolines & Dynamic State (8 benchmarks)
;;; ============================================================================

(defvar *r15-sp1* 1)
(defvar *r15-sp2* 2)
(defvar *r15-sp3* 3)
(defvar *r15-sp4* 4)
(defvar *r15-sp5* 5)
(defvar *r15-sp6* 6)
(defvar *r15-sp7* 7)
(defvar *r15-sp8* 8)

(defstruct (r15-pt4 (:copier copy-r15-pt4))
  (x 0 :type fixnum) (y 0 :type fixnum) (z 0 :type fixnum) (w 0 :type fixnum))

(defstruct r15-mix-node
  (d 0.0d0 :type double-float)
  s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)

(declaim (notinline r15-throw6-uwp r15-deep-stack-gc))

(defun r15-throw6-uwp (depth base)
  (declare (type fixnum depth base))
  (if (<= depth 0)
      (throw 'r15-mv6
        (values (+ base 1) (+ base 2) (+ base 3) (+ base 4) (+ base 5) (+ base 6)))
      (let ((*r15-sp1* (+ *r15-sp1* 1)))
        (unwind-protect
            (r15-throw6-uwp (1- depth) base)
          (incf *r15-sp2*)))))

(defun r15-deep-stack-gc (depth n)
  (declare (type fixnum depth n))
  (if (<= depth 0)
      (let ((acc 0))
        (dotimes (i n acc)
          (let ((c (cons i (cons (+ i 1) (cons (+ i 2) nil)))))
            (setf acc (logand #xffffff (+ acc (car c) (cadr c)))))))
      (let ((*r15-sp1* depth)
            (*r15-sp2* (logxor depth 7))
            (l1 (cons depth nil))
            (l2 (cons (1+ depth) nil)))
        (unwind-protect
            (logand #xffffff (+ (car l1) (car l2) (r15-deep-stack-gc (1- depth) n)))
          (setf *r15-sp3* depth)))))

(defun r15-apply-sum12 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
  (declare (type fixnum a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
  (+ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))

;; 2.1 6-value throw across 6 nested unwind-protect + special bindings
(row15 "gc15/5plus-val-throw-across-uwp-specials" 800
  (let ((*r15-sp2* 0))
    (multiple-value-bind (v1 v2 v3 v4 v5 v6)
        (catch 'r15-mv6 (r15-throw6-uwp 6 s))
      (logand #xffffff (+ v1 v2 v3 v4 v5 v6 *r15-sp2*)))))

;; 2.2 Rotating sparse old-gen mutations (<1024 pages/GC) + minor GC churn
(let ((old-u32 (make-array (* 2 1024 1024) :element-type '(unsigned-byte 32) :initial-element 1)))
  ;; Touch and churn once so old-u32 is promoted to old-gen
  (let ((tmp nil))
    (dotimes (i 20000) (push i tmp))
    (setf *adv-sink* (car tmp)))
  (row15 "gc15/rotating-old-pages-mprotect-cooling" 4
    (let ((acc 0))
      (dotimes (round 4)
        (let ((base (logand (* (+ round s) 128) 511)))
          (dotimes (p 192)
            (let ((idx (logand (* (+ base p) 4096) (1- (length old-u32)))))
              (setf (aref old-u32 idx) (logand #xffffffff (+ (aref old-u32 idx) p 1)))
              (incf acc (logand (aref old-u32 idx) #xff))))
          (dotimes (j 40000)
            (let ((c (cons j (cons (+ j 1) nil))))
              (incf acc (logand (car c) 1))))))
      (logand #xffffff acc))))

;; 2.3 Alternating 5MB temporary buffer + 32KB buffers with live old graph
(let ((live-old (make-array 4096)))
  (dotimes (i 4096)
    (setf (svref live-old i) (make-array 64 :initial-element i)))
  (row15 "gc15/alternating-5mb-and-32kb-nursery-shrink" 2
    (let ((acc 0))
      (dotimes (r 2)
        (let ((big (make-array (* 5 1024 1024) :element-type '(unsigned-byte 8) :initial-element 0)))
          (setf (aref big 0) (logand (+ r s) 255)
                (aref big (1- (length big))) 7)
          (incf acc (+ (aref big 0) (aref big (1- (length big))))))
        (dotimes (j 48)
          (let ((med (make-array (* 32 1024) :element-type '(unsigned-byte 8) :initial-element 0)))
            (setf (aref med 0) (logand j 255))
            (incf acc (aref med 0)))))
      (logand #xffffff (+ acc (svref (svref live-old (logand s 4095)) 0))))))

;; 2.4 Medium-lived sliding-window ring buffer (~2MB live window)
(let ((ring (make-array 512 :initial-element nil)))
  (row15 "gc15/sliding-window-ring-buffer-aging" 2
    (let ((acc 0))
      (dotimes (i 2560)
        (let ((v (make-array 64 :initial-element (logand (+ i s) 255)))
              (lst nil))
          (dotimes (j 16) (push (+ i j) lst))
          (setf (svref ring (logand i 511)) (cons v lst))
          (let ((old (svref ring (logand (+ i 1) 511))))
            (when old (incf acc (the fixnum (svref (car old) 0)))))))
      (logand #xffffff acc))))

;; 2.5 Deep call stack + special bindings + unwind-protect during minor GCs
(row15 "gc15/deep-stack-special-uwp-minor-gc-scan" 3
  (r15-deep-stack-gc 240 45000))

;; 2.6 Surviving graph of closures, displaced array headers, complex, and mixed-raw structs
(let ((nodes (make-array 1024)))
  (let ((backing (make-array 2048 :element-type 'double-float :initial-element 1.0d0)))
    (dotimes (i 1024)
      (let* ((k i)
             (fn (lambda (x) (+ x k)))
             (disp (make-array 4 :element-type 'double-float :displaced-to backing :displaced-index-offset i))
             (cpx (complex (float i 1.0d0) -0.5d0))
             (st (make-r15-mix-node :d (float i 1.0d0)
                                    :s0 fn :s1 disp :s2 cpx :s3 (cons i nil)
                                    :s4 i :s5 nil :s6 fn :s7 disp
                                    :s8 cpx :s9 i :s10 nil :s11 (cons i 1))))
        (setf (svref nodes i) st))))
  (row15 "gc15/mixed-raw-struct-closure-complex-graph-gc" 3
    (let ((acc 0))
      (dotimes (i 70000)
        (let ((c (cons i (cons (+ i 1) nil))))
          (incf acc (logand (car c) 3))))
      (let* ((st (svref nodes (logand s 1023)))
             (fn (r15-mix-node-s0 st))
             (disp (r15-mix-node-s1 st)))
        (logand #xffffff (+ acc (funcall fn s) (truncate (aref disp 0))))))))

;; 2.7 copy-structure + tiny filled make-array (sv & double-float)
(let ((pt (make-r15-pt4 :x 11 :y 22 :z 33 :w 44)))
  (row15 "gc15/copy-structure-and-tiny-filled-make-array" 2500
    (let* ((c (copy-r15-pt4 pt))
           (v1 (make-array 4 :initial-element s))
           (v2 (make-array 4 :element-type 'double-float :initial-element (float s 1.0d0))))
      (logand #xffffff (+ (r15-pt4-x c) (svref v1 3) (truncate (aref v2 3)))))))

;; 2.8 progv 8-special binding + apply with 12 total arguments
(let ((syms '(*r15-sp1* *r15-sp2* *r15-sp3* *r15-sp4* *r15-sp5* *r15-sp6* *r15-sp7* *r15-sp8*))
      (vals '(10 20 30 40 50 60 70 80))
      (tail '(3 4 5 6 7 8 9 10 11 12)))
  (row15 "gc15/progv-dynamic-bind-and-apply-12args" 2500
    (progv syms vals
      (logand #xffffff (+ *r15-sp1* *r15-sp8*
                          (apply #'r15-apply-sum12 s 2 tail))))))

;;; ============================================================================
;;; 3. ARR15 — Arrays & Bit-Vectors (8 benchmarks)
;;; ============================================================================

(deftype r15-u16 () '(unsigned-byte 16))

;; 3.1 adjust-array :fill-pointer alone, same :element-type, :initial-contents, un-displacing
(let ((adj-sv (make-array 64 :adjustable t :fill-pointer 16 :initial-element 1))
      (adj-f64 (make-array 32 :element-type 'double-float :adjustable t :initial-element 1.0d0))
      (adj-u8 (make-array 32 :element-type '(unsigned-byte 8) :adjustable t :initial-element 0))
      (ic-u8 (make-array 32 :element-type '(unsigned-byte 8) :initial-element 7))
      (base-v (make-array 64 :initial-element 9)))
  (row15 "arr15/adjust-array-fp-only-same-et-ic-undisplace" 1500
    (let ((n (if (evenp s) 64 48)))
      (adjust-array adj-sv n :fill-pointer 24)
      (adjust-array adj-f64 n :element-type 'double-float :initial-element 2.0d0)
      (adjust-array adj-u8 32 :initial-contents ic-u8)
      (let ((d (make-array 32 :adjustable t :displaced-to base-v :displaced-index-offset 4)))
        (adjust-array d 32)
        (logand #xffffff (+ (fill-pointer adj-sv) (truncate (aref adj-f64 0))
                            (aref adj-u8 31) (aref d 0)))))))

;; 3.2 adjust-array on 2D/4D bit & u2 arrays + non-adjustable 1D u2
(let ((m2 (make-array '(8 16) :element-type '(unsigned-byte 2) :adjustable t :initial-element 1))
      (u2-non (make-array 32 :element-type '(unsigned-byte 2) :initial-element 2))
      (a4b (make-array '(2 2 4 8) :element-type 'bit :adjustable t :initial-element 1))
      (a4f (make-array '(2 2 4 4) :element-type 'double-float :adjustable t :initial-element 1.5d0)))
  (row15 "arr15/adjust-array-2d-4d-bit-u2-and-nonadj-u2" 600
    (let* ((w (if (evenp s) 24 16))
           (m2r (adjust-array m2 (list 8 w) :initial-element 3))
           (u2r (adjust-array u2-non w :initial-element 1))
           (a4br (adjust-array a4b (list 2 2 4 (if (evenp s) 12 8)) :initial-element 0))
           (a4fr (adjust-array a4f (list 2 2 4 (if (evenp s) 6 4)) :initial-element 0.5d0)))
      (logand #xffffff (+ (aref m2r 0 0) (aref u2r 0) (aref a4br 0 0 0 0)
                          (truncate (aref a4fr 0 0 0 0)))))))

;; 3.3 row-major-aref / (setf row-major-aref) on 2D f32/u8/s32 & displaced 1D f64
(let* ((m-f32 (make-array '(32 32) :element-type 'single-float :initial-element 1.25f0))
       (m-u8  (make-array '(32 32) :element-type '(unsigned-byte 8) :initial-element 5))
       (m-s32 (make-array '(32 32) :element-type '(signed-byte 32) :initial-element -7))
       (back  (make-array 1100 :element-type 'double-float :initial-element 2.5d0))
       (d-f64 (make-array 1024 :element-type 'double-float :displaced-to back :displaced-index-offset 17)))
  (row15 "arr15/row-major-aref-2d-f32-u8-s32-and-displaced" 120
    (let ((acc 0))
      (dotimes (i 1024)
        (let ((v1 (row-major-aref m-f32 i))
              (v2 (row-major-aref m-u8 i))
              (v3 (row-major-aref m-s32 i))
              (v4 (row-major-aref d-f64 i)))
          (setf (row-major-aref m-f32 i) (+ v1 0.5f0)
                (row-major-aref m-u8 i) (logand (+ v2 1) 255)
                (row-major-aref m-s32 i) (+ v3 3)
                (row-major-aref d-f64 i) (+ v4 0.25d0))
          (incf acc (logand (+ v2 v3) #xff))))
      (setf (row-major-aref m-f32 0) 1.25f0
            (row-major-aref d-f64 0) 2.5d0)
      (logand #xffffff (+ acc (truncate (row-major-aref m-f32 1023))
                          (truncate (row-major-aref d-f64 1023)))))))

;; 3.4 bit-* ops on mixed simple+adjustable 1D, non-overlapping displaced slices, and 2D displaced
(let* ((sb (make-array 1024 :element-type 'bit :initial-element 1))
       (ab (make-array 1024 :element-type 'bit :adjustable t :initial-element 0))
       (dst1 (make-array 1024 :element-type 'bit :initial-element 0))
       (pool (make-array 3072 :element-type 'bit :initial-element 0))
       (sl1 (make-array 1024 :element-type 'bit :displaced-to pool :displaced-index-offset 0))
       (sl2 (make-array 1024 :element-type 'bit :displaced-to pool :displaced-index-offset 1024))
       (sl3 (make-array 1024 :element-type 'bit :displaced-to pool :displaced-index-offset 2048))
       (b2a (make-array '(16 64) :element-type 'bit :displaced-to pool :displaced-index-offset 64))
       (b2b (make-array '(16 64) :element-type 'bit :displaced-to pool :displaced-index-offset 1088))
       (b2o (make-array '(16 64) :element-type 'bit :displaced-to pool :displaced-index-offset 2048)))
  (dotimes (i 1024)
    (setf (sbit sb i) (logand i 1)
          (bit ab i) (logand (ash i -1) 1)
          (bit sl1 i) (logand (logxor i (ash i -2)) 1)
          (bit sl2 i) (logand (ash i -3) 1)))
  (row15 "arr15/bit-ops-mixed-simple-adj-nonoverlap-2d" 400
    (bit-andc2 sb ab dst1)
    (bit-orc1 sl1 sl2 sl3)
    (bit-eqv sl1 sl3 sl2)
    (bit-nand b2a b2b b2o)
    (bit-nor b2b b2o b2a)
    (bit-not dst1 dst1)
    (logand #xffffff (+ (sbit dst1 (logand s 1023))
                        (bit sl2 (logand (+ s 7) 1023))
                        (bit b2a (logand s 15) (logand s 63))))))

;; 3.5 vector-push-extend 3-arg on typed vectors + displaced adjustable + vector-push on disp-to-adj
(let* ((vf32 (make-array 16 :element-type 'single-float :adjustable t :fill-pointer 0))
       (vu32 (make-array 16 :element-type '(unsigned-byte 32) :adjustable t :fill-pointer 0))
       (vs32 (make-array 16 :element-type '(signed-byte 32) :adjustable t :fill-pointer 0))
       (vc64 (make-array 16 :element-type '(complex single-float) :adjustable t :fill-pointer 0))
       (vc128 (make-array 16 :element-type '(complex double-float) :adjustable t :fill-pointer 0))
       (vbit (make-array 16 :element-type 'bit :adjustable t :fill-pointer 0))
       (back-s (make-array 256 :initial-element 0))
       (vdisp-s (make-array 16 :adjustable t :fill-pointer 0 :displaced-to back-s :displaced-index-offset 8))
       (back-a (make-array 128 :adjustable t :initial-element 0))
       (vdisp-a (make-array 64 :fill-pointer 0 :displaced-to back-a :displaced-index-offset 4)))
  (row15 "arr15/vpe-3arg-typed-and-displaced-adj" 150
    (setf (fill-pointer vf32) 0 (fill-pointer vu32) 0 (fill-pointer vs32) 0
          (fill-pointer vc64) 0 (fill-pointer vc128) 0 (fill-pointer vbit) 0
          (fill-pointer vdisp-s) 0 (fill-pointer vdisp-a) 0)
    (dotimes (i 64)
      (vector-push-extend (float i 1.0f0) vf32 32)
      (vector-push-extend (+ i s) vu32 32)
      (vector-push-extend (- i s) vs32 32)
      (vector-push-extend (complex (float i 1.0f0) 1.0f0) vc64 32)
      (vector-push-extend (complex (float i 1.0d0) -1.0d0) vc128 32)
      (vector-push-extend (logand i 1) vbit 32)
      (vector-push-extend i vdisp-s 32)
      (vector-push i vdisp-a))
    (logand #xffffff (+ (truncate (aref vf32 63)) (aref vu32 63) (aref vs32 63)
                        (truncate (realpart (aref vc64 63)))
                        (truncate (realpart (aref vc128 63)))
                        (aref vbit 63) (aref vdisp-s 63) (aref vdisp-a 63)))))

;; 3.6 make-array :initial-contents with :adjustable/:fill-pointer, narrow u15, and 2D c64
(let ((ic-f64 (loop for i below 32 collect (float i 1.0d0)))
      (ic-u15 (make-array 32 :initial-contents (loop for i below 32 collect (* i 17))))
      (ic-c64 (loop for r below 4 collect
                    (loop for c below 4 collect (complex (float r 1.0f0) (float c 1.0f0))))))
  (row15 "arr15/make-array-ic-with-adj-fp-narrow-and-c64" 1500
    (let ((a1 (make-array 32 :element-type 'double-float :adjustable t :fill-pointer t :initial-contents ic-f64))
          (a2 (make-array 32 :element-type '(unsigned-byte 15) :initial-contents ic-u15))
          (a3 (make-array '(4 4) :element-type '(complex single-float) :initial-contents ic-c64)))
      (logand #xffffff (+ (truncate (aref a1 31)) (aref a2 31)
                          (truncate (realpart (aref a3 3 3))) s)))))

;; 3.7 upgraded-array-element-type on dynamic compound/member/deftype specs
(let ((specs (vector '(and (integer 0 255) (not (eql 0)))
                     '(or (unsigned-byte 8) (signed-byte 8))
                     '(member 1.0d0 2.0d0 3.0d0)
                     '(complex single-float)
                     'r15-u16
                     '(integer 0 100))))
  (row15 "arr15/upgraded-array-element-type-dyn-compound" 800
    (let ((acc 0))
      (dotimes (i 6 acc)
        (let* ((sp (svref specs i))
               (u (upgraded-array-element-type sp)))
          (when u (incf acc (if (subtypep sp u) 1 0))))))))

;; 3.8 array-in-bounds-p / array-row-major-index on 0D + funcall + 7D aref/(setf aref)
(let ((a0 (make-array nil :initial-element 42))
      (a3 (make-array '(4 4 4) :element-type 'fixnum :initial-element 1))
      (a7 (make-array '(2 2 2 2 2 2 2) :element-type 'fixnum :initial-element 0)))
  (row15 "arr15/array-in-bounds-0d-funcall-and-7d-aref" 1200
    (let ((acc 0)
          (fn-ib #'array-in-bounds-p)
          (fn-rm #'array-row-major-index))
      (dotimes (i 16 acc)
        (let ((b0 (logand i 1))
              (b1 (logand (ash i -1) 1))
              (b2 (logand (ash i -2) 1))
              (b3 (logand (ash i -3) 1)))
          (when (array-in-bounds-p a0) (incf acc (array-row-major-index a0)))
          (when (funcall fn-ib a3 b0 b1 b2)
            (incf acc (funcall fn-rm a3 b0 b1 b2)))
          (setf (aref a7 b0 b1 b2 b3 b0 b1 b2) (+ i s))
          (incf acc (aref a7 b0 b1 b2 b3 b0 b1 b2)))))))

;;; ============================================================================
;;; 4. STR15 — Strings & Characters (8 benchmarks)
;;; ============================================================================

;; 4.1 Misaligned base-string string</<=/>/>=//= with 512-byte common prefix
(let* ((p512 (make-string 520 :element-type 'base-char :initial-element #\a))
       (q512 (make-string 520 :element-type 'base-char :initial-element #\a)))
  (dotimes (i 510)
    (let ((ch (code-char (+ 97 (mod i 26)))))
      (setf (char p512 (+ i 1)) ch
            (char q512 (+ i 2)) ch)))
  (setf (char p512 511) #\b
        (char q512 512) #\c)
  (row15 "str15/string-order-misaligned-long-prefix" 2500
    (let ((acc 0))
      (when (string<  p512 q512 :start1 1 :end1 515 :start2 2 :end2 516) (incf acc 1))
      (when (string<= p512 q512 :start1 1 :end1 515 :start2 2 :end2 516) (incf acc 2))
      (when (string>  q512 p512 :start1 2 :end1 516 :start2 1 :end2 515) (incf acc 4))
      (when (string>= q512 p512 :start1 2 :end1 516 :start2 1 :end2 515) (incf acc 8))
      (let ((d (string/= p512 q512 :start1 1 :end1 515 :start2 2 :end2 516)))
        (logand #xffffff (+ acc (or d 0) s))))))

;; 4.2 string=/string-equal/string</string-lessp with char designators & 2-level displaced strings
(let* ((base1 (bstr15 "____AlphaBetaGammaDeltaEpsilonZeta____"))
       (d1a (make-array 30 :element-type 'base-char :displaced-to base1 :displaced-index-offset 4))
       (d2a (make-array 24 :element-type 'base-char :displaced-to d1a :displaced-index-offset 2))
       (base2 (bstr15 "++++AlphaBetaGammaDeltaEpsilonZeta++++"))
       (d1b (make-array 30 :element-type 'base-char :displaced-to base2 :displaced-index-offset 4))
       (d2b (make-array 24 :element-type 'base-char :displaced-to d1b :displaced-index-offset 2))
       (s1 (bstr15 "a"))
       (s2 (bstr15 "B")))
  (row15 "str15/string-cmp-char-designator-and-2level-disp" 4000
    (let ((acc 0))
      (when (string= #\a s1) (incf acc 1))
      (when (string-equal #\b s2) (incf acc 2))
      (when (string< #\a s2) (incf acc 4))
      (when (string-lessp s1 #\b) (incf acc 8))
      (when (string= d2a d2b :start1 1 :end1 22 :start2 1 :end2 22) (incf acc 16))
      (when (string-equal d2a d2b :start1 0 :end1 24 :start2 0 :end2 24) (incf acc 32))
      (logand #xffffff (+ acc s)))))

;; 4.3 string-upcase/downcase on displaced/adj/symbol + nstring-capitalize ASCII + reversed :end/:start
(let* ((raw (bstr15 "   hello world from come on lisp round fifteen benchmark string   "))
       (disp (make-array 56 :element-type 'base-char :displaced-to raw :displaced-index-offset 3))
       (adj (make-array 56 :element-type 'base-char :adjustable t :fill-pointer 56 :initial-contents disp))
       (buf (bstr15 "the quick brown fox jumps over the lazy dog and runs fast today!")))
  (row15 "str15/string-case-disp-adj-sym-and-nstring-cap" 1500
    (let ((u (string-upcase disp))
          (d (string-downcase adj))
          (sy (string-downcase 'COMMON-LISP-SYMBOL)))
      (nstring-capitalize buf)
      (nstring-upcase buf :end 48 :start 8)
      (nstring-downcase buf :end 48 :start 8)
      (logand #xffffff (+ (char-code (char u (logand s 31)))
                          (char-code (char d (logand s 31)))
                          (char-code (char sy 0))
                          (char-code (char buf 0)))))))

;; 4.4 string-trim constant bag on displaced/adjustable/symbol + Unicode vector bag on wide string
(let* ((raw (bstr15 "xxx  ,.;:hello world,.;:  xxx"))
       (disp (make-array 23 :element-type 'base-char :displaced-to raw :displaced-index-offset 3))
       (adj (make-array 23 :element-type 'base-char :adjustable t :fill-pointer 23 :initial-contents disp))
       (wstr (wstr15 (concatenate 'string (string (code-char #x3000)) "  alpha-beta  " (string (code-char #x3000)))))
       (ubag (vector #\Space #\Tab #\Newline #\, #\; (code-char #x3000))))
  (row15 "str15/string-trim-const-bag-disp-and-uni-vec-bag" 2000
    (let ((t1 (string-trim " ,.;:" disp))
          (t2 (string-right-trim " ,.;:" adj))
          (t3 (string-trim ubag wstr)))
      (logand #xffffff (+ (length t1) (length t2) (length t3)
                          (char-code (char t1 0)) (char-code (char t3 0)) s)))))

;; 4.5 parse-integer radix 2 (32-bit), radix 8 (16-digit), radix 36 (12-char), wide 20-digit, disp junk
(let* ((bin32 (bstr15 "10110100110101011010101101010101"))
       (oct16 (bstr15 "1726354453627107"))
       (b36   (bstr15 "1Z8K9Q2M4P7X"))
       (wdec  (wstr15 "12345678901234567890"))
       (pool  (bstr15 "___11010110101101010101xyz___"))
       (dbin  (make-array 23 :element-type 'base-char :displaced-to pool :displaced-index-offset 3)))
  (row15 "str15/parse-integer-rad2-8-36-and-wide20" 1500
    (let ((v1 (parse-integer bin32 :radix 2))
          (v2 (parse-integer oct16 :radix 8))
          (v3 (parse-integer b36 :radix 36))
          (v4 (parse-integer wdec))
          (v5 (parse-integer dbin :radix 2 :junk-allowed t)))
      (logand #xffffff (+ (fold15 v1) (fold15 v2) (fold15 v3) (fold15 v4) (fold15 v5) s)))))

;; 4.6 name-char standard ASCII names + char designator + char-name
(let ((names (vector "Space" "Newline" "Tab" "Return" "Page" "Backspace" "Rubout" "Linefeed")))
  (row15 "str15/name-char-standard-ascii-and-char-desig" 3000
    (let ((acc 0))
      (dotimes (i 8)
        (let ((ch (name-char (svref names i))))
          (when ch
            (incf acc (char-code ch))
            (let ((nm (char-name ch)))
              (when nm (incf acc (length nm)))))))
      (let ((ca (name-char #\A)))
        (logand #xffffff (+ acc (if (or (null ca) (eql ca #\A)) 1 0) s))))))

;; 4.7 apply char</char/=/char-not-equal + higher-order digit-char / digit-char-p across radices
(let ((cl8 '(#\a #\c #\e #\g #\i #\k #\m #\o))
      (cl6 '(#\a #\B #\c #\D #\e #\F))
      (rads #(2 8 10 16 36)))
  (row15 "str15/char-apply-variadic-and-ho-digit-char" 2500
    (let ((acc 0)
          (f-dc #'digit-char)
          (f-dcp #'digit-char-p))
      (when (apply #'char< cl8) (incf acc 1))
      (when (apply #'char/= cl6) (incf acc 2))
      (when (apply #'char-not-equal cl6) (incf acc 4))
      (dotimes (i 5)
        (let* ((r (svref rads i))
               (w (mod (+ s i) r))
               (ch (funcall f-dc w r))
               (d (funcall f-dcp ch r)))
          (incf acc (+ (char-code ch) (or d 0)))))
      (logand #xffffff acc))))

;; 4.8 write-string / write-line with :start/:end on wide strings & displaced strings
(let* ((ws (wstr15 "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ__"))
       (pool (bstr15 "====the-quick-brown-fox-jumps-over-the-lazy-dog===="))
       (ds (make-array 43 :element-type 'base-char :displaced-to pool :displaced-index-offset 4)))
  (row15 "str15/write-string-start-end-wide-and-disp" 1200
    (let ((st (logand s 7))
          (en (+ 32 (logand s 7))))
      (let ((out (with-output-to-string (o)
                   (dotimes (i 6)
                     (write-string ws o :start st :end en)
                     (write-line ds o :start 2 :end 36)))))
        (logand #xffffff (+ (length out) (char-code (char out 0)) (char-code (char out 40))))))))

;;; ============================================================================
;;; 5. NUM15 — Numerics, Ratios, Complex & Bignums (8 benchmarks)
;;; ============================================================================

;; 5.1 rationalize on small double-floats (|x| < 1/64)
(let ((xs (vector 0.01d0 0.0012345d0 1.0d-5 -3.14159d-4 0.0078125d0 -0.0005d0)))
  (row15 "num15/rationalize-small-dfloat" 1500
    (let ((acc 0))
      (dotimes (i 6 acc)
        (let ((r (rationalize (svref xs i))))
          (setf acc (logand #xffffff (+ acc (fold15 (numerator r)) (fold15 (denominator r))))))))))

;; 5.2 Ratio ordering comparisons (<, <=, >, >=) on fixnum ratios
(let ((rs (vector 3/7 5/11 -4/9 17/31 2/5 -7/13 11/19 13/23)))
  (row15 "num15/ratio-ordering-comparisons" 2000
    (let ((acc 0))
      (dotimes (i 8 acc)
        (let ((a (svref rs i))
              (b (svref rs (logand (+ i s 1) 7))))
          (when (< a b) (incf acc 1))
          (when (<= a b) (incf acc 2))
          (when (> a b) (incf acc 4))
          (when (>= a b) (incf acc 8)))))))

;; 5.3 Complex inverse trig/hyperbolic + complex tan/tanh + real out-of-domain atanh
(row15 "num15/complex-inv-trig-hyp-and-real-atanh-domain" 500
  (let* ((d (* 0.002d0 s))
         (f (* 0.002f0 s))
         (z1 (complex (+ 0.6d0 d) 0.4d0))
         (z2 (complex (+ 1.2f0 f) -0.5f0))
         (r1 (asin z1))
         (r2 (acos z1))
         (r3 (asinh z1))
         (r4 (acosh z1))
         (r5 (tan z2))
         (r6 (tanh z2))
         (r7 (atanh (+ 2.0d0 d))))
    (logand #xffffff (+ (fdigest15 (realpart r1)) (fdigest15 (imagpart r2))
                        (fdigest15 (realpart r3)) (fdigest15 (imagpart r4))
                        (fdigest15 (realpart r5)) (fdigest15 (imagpart r6))
                        (fdigest15 (realpart r7)) (fdigest15 (imagpart r7))))))

;; 5.4 Negative-quotient float floor, ratio/neg-divisor round, mixed float/fixnum rem/mod
(row15 "num15/neg-floor-ratio-round-and-mixed-rem-mod" 2500
  (let ((acc 0)
        (x (- -7.25d0 (* 0.125d0 s)))
        (xf (- 7.25f0 (* 0.125f0 s))))
    (multiple-value-bind (q1 r1) (floor x 2.5d0)
      (multiple-value-bind (q2 r2) (floor xf -2.5f0)
        (multiple-value-bind (q3 r3) (round (+ 17/5 (/ s 7)) 3/7)
          (multiple-value-bind (q4 r4) (round (+ 17 s) -3)
            (let ((m1 (rem (+ 17.5d0 (* 0.25d0 s)) 3))
                  (m2 (mod (+ 17 s) 3.5d0)))
              (setf acc (logand #xffffff (+ q1 q2 q3 q4 r4
                                            (fold15 (numerator r3))
                                            (round (* 16.0d0 r1)) (round (* 16.0d0 (float r2 1.0d0)))
                                            (round (* 16.0d0 m1)) (round (* 16.0d0 m2))))))))))))

;; 5.5 2-arg ffloor/fround/fceiling/ftruncate on mixed (fixnum,df), (df,sf), (sf,df), (ratio,df)
(row15 "num15/2arg-fround-ffloor-mixed-fixnum-float-ratio" 2500
  (multiple-value-bind (q1 r1) (ffloor (+ 17 s) 3.5d0)
    (multiple-value-bind (q2 r2) (fround (+ 17.5d0 (* 0.25d0 s)) 3.25f0)
      (multiple-value-bind (q3 r3) (fceiling (+ 17.5f0 (* 0.25f0 s)) 3.25d0)
        (multiple-value-bind (q4 r4) (ftruncate (+ 19/4 (/ s 4)) 2.5d0)
          (logand #xffffff (+ (round q1) (round (* 16.0d0 r1))
                              (round q2) (round (* 16.0d0 r2))
                              (round q3) (round (* 16.0d0 r3))
                              (round q4) (round (* 16.0d0 r4)))))))))

;; 5.6 expt on bignum^small, neg-sfloat^sfloat, mixed df^sf, and 1.0001d0^2000
(let ((big (+ (ash 1 70) #x123456789)))
  (row15 "num15/expt-bignum-mixed-float-and-large-int-pow" 1500
    (let ((e1 (expt (+ big s) 5))
          (e2 (expt -2.5f0 2.0f0))
          (e3 (expt (+ 2.5d0 (* 0.01d0 s)) 1.5f0))
          (e4 (expt 1.0001d0 (+ 2000 s))))
      (logand #xffffff (+ (fold15 e1) (fdigest15 (realpart e2)) (fdigest15 e3) (fdigest15 e4))))))

;; 5.7 Dynamic boole across all 16 ops on 128-bit bignums + wide dpb (byte 16/32 48)
(let ((ops (vector boole-clr boole-set boole-1 boole-2 boole-c1 boole-c2
                   boole-and boole-ior boole-xor boole-eqv boole-nand boole-nor
                   boole-andc1 boole-andc2 boole-orc1 boole-orc2))
      (b1 (+ (ash #x123456789abcdef0 64) #xfedcba9876543211))
      (b2 (+ (ash #x0fedcba987654321 64) #x1122334455667788)))
  (row15 "num15/boole-bignum-all-ops-and-wide-dpb" 800
    (let ((cur b1) (acc 0))
      (dotimes (i 16)
        (let ((r (boole (svref ops i) cur b2)))
          (setf acc (logand #xffffff (+ acc (ldb (byte 16 64) r))))))
      (let* ((d1 (dpb (+ #xabcd s) (byte 16 48) b1))
             (d2 (dpb (+ #x12345678 s) (byte 32 48) b2)))
        (logand #xffffff (+ acc (ldb (byte 20 48) d1) (ldb (byte 20 56) d2)))))))

;; 5.8 1-arg gcd/lcm, bignum lcm, and 2-arg atan on mixed (fixnum,fixnum), (sf,fixnum), (ratio,ratio)
(let ((g1 (+ (ash 1 72) 1000003))
      (g2 (+ (ash 1 72) 2000007)))
  (row15 "num15/1arg-gcd-lcm-bignum-lcm-and-2arg-atan-mixed" 1200
    (let ((a1 (gcd (- (+ 100 s))))
          (a2 (lcm (- (+ 200 s))))
          (a3 (lcm (+ g1 (* s 6)) (+ g2 (* s 9))))
          (t1 (atan (+ 3 s) 4))
          (t2 (atan (+ 1.5f0 (* 0.1f0 s)) 2))
          (t3 (atan (+ 3/4 (/ s 16)) 5/7)))
      (logand #xffffff (+ a1 a2 (fold15 a3)
                          (fdigest15 t1) (fdigest15 t2) (fdigest15 t3))))))

;;; ============================================================================
;;; 6. SEQ15 — Sequences (8 benchmarks)
;;; ============================================================================

;; 6.1 map to typed vector (f64) & 3-list + map-into on u8 & bit vectors
(let ((df1 (make-array 256 :element-type 'double-float))
      (df2 (make-array 256 :element-type 'double-float))
      (l1 (loop for i below 128 collect i))
      (l2 (loop for i below 128 collect (* i 2)))
      (l3 (loop for i below 128 collect (* i 3)))
      (u8a (make-array 256 :element-type '(unsigned-byte 8)))
      (u8b (make-array 256 :element-type '(unsigned-byte 8)))
      (u8o (make-array 256 :element-type '(unsigned-byte 8)))
      (ba  (make-array 256 :element-type 'bit :initial-element 1))
      (bb  (make-array 256 :element-type 'bit :initial-element 0))
      (bo  (make-array 256 :element-type 'bit :initial-element 0)))
  (dotimes (i 256)
    (setf (aref df1 i) (float i 1.0d0)
          (aref df2 i) (* 0.5d0 i)
          (aref u8a i) (logand i 255)
          (aref u8b i) (logand (* i 3) 255)
          (sbit bb i) (logand i 1)))
  (row15 "seq15/map-typed-vec-list3-and-map-into-u8-bit" 250
    (let ((r1 (map '(vector double-float) #'+ df1 df2))
          (r2 (map 'list #'+ l1 l2 l3)))
      (map-into u8o #'logxor u8a u8b)
      (map-into bo #'logand ba bb)
      (logand #xffffff (+ (truncate (aref r1 (logand s 255)))
                          (car (nthcdr (logand s 63) r2))
                          (aref u8o (logand s 255))
                          (sbit bo (logand s 255)))))))

;; 6.2 every/some on 5 sequences + 3-seq typed f64 and mixed u8/list/f64
(let ((v1 (make-array 256 :initial-contents (loop for i below 256 collect i)))
      (v2 (make-array 256 :initial-contents (loop for i below 256 collect (+ i 1))))
      (v3 (make-array 256 :initial-contents (loop for i below 256 collect (+ i 2))))
      (v4 (make-array 256 :initial-contents (loop for i below 256 collect (+ i 3))))
      (v5 (make-array 256 :initial-contents (loop for i below 256 collect (+ i 4))))
      (f1 (make-array 256 :element-type 'double-float))
      (f2 (make-array 256 :element-type 'double-float))
      (f3 (make-array 256 :element-type 'double-float))
      (u8 (make-array 256 :element-type '(unsigned-byte 8)))
      (ls (loop for i below 256 collect (+ i 1))))
  (dotimes (i 256)
    (setf (aref f1 i) (float i 1.0d0)
          (aref f2 i) (float (+ i 1) 1.0d0)
          (aref f3 i) (float (+ i 2) 1.0d0)
          (aref u8 i) (logand i 255)))
  (row15 "seq15/every-some-5seq-and-3seq-typed-mixed" 400
    (let ((acc 0))
      (when (every (lambda (a b c d e) (and (< a b) (< b c) (< c d) (< d e)))
                   v1 v2 v3 v4 v5)
        (incf acc 1))
      (when (every #'< f1 f2 f3) (incf acc 2))
      (when (some #'= u8 ls f3) (incf acc 4))
      (when (notany #'> f1 f2 f3) (incf acc 8))
      (logand #xffffff (+ acc s)))))

;; 6.3 reduce on f32/u8 with :initial-value/:from-end/:key + list :from-end t
(let ((f32 (make-array 256 :element-type 'single-float))
      (u8  (make-array 256 :element-type '(unsigned-byte 8)))
      (lst (loop for i below 256 collect (1+ (mod i 17)))))
  (dotimes (i 256)
    (setf (aref f32 i) (* 0.25f0 (1+ (mod i 13)))
          (aref u8 i) (logand i 255)))
  (row15 "seq15/reduce-f32-u8-from-end-key-and-list-from-end" 500
    (let ((r1 (reduce #'+ f32 :initial-value 0.0f0))
          (r2 (reduce #'+ u8 :from-end t :key #'1+))
          (r3 (reduce #'- lst :from-end t)))
      (logand #xffffff (+ (fdigest15 r1) r2 r3 s)))))

;; 6.4 merge with custom pred on f64, mixed list+s32, and list :key #'car
(let ((f1 (make-array 128 :element-type 'double-float))
      (f2 (make-array 128 :element-type 'double-float))
      (s32 (make-array 128 :element-type '(signed-byte 32)))
      (li (loop for i below 128 collect (* i 2)))
      (al1 (loop for i below 64 collect (cons (* i 2) i)))
      (al2 (loop for i below 64 collect (cons (1+ (* i 2)) i))))
  (dotimes (i 128)
    (setf (aref f1 i) (* 2.0d0 i)
          (aref f2 i) (+ 1.0d0 (* 2.0d0 i))
          (aref s32 i) (1+ (* i 2))))
  (row15 "seq15/merge-custom-pred-key-and-mixed-list-s32" 200
    (let ((m1 (merge '(vector double-float) (copy-seq f1) (copy-seq f2)
                     (lambda (a b) (< (the double-float a) (the double-float b)))))
          (m2 (merge '(vector (signed-byte 32)) (copy-list li) (copy-seq s32) #'<))
          (m3 (merge 'list (copy-list al1) (copy-list al2) #'< :key #'car)))
      (logand #xffffff (+ (truncate (aref m1 (logand s 255)))
                          (aref m2 (logand s 255))
                          (car (nthcdr (logand s 63) (mapcar #'car m3))))))))

;; 6.5 position/find/count with :test #'equal, :key, :test-not, and displaced f64
(let* ((strs (loop for i below 128 collect (format nil "item-~D" (mod i 32))))
       (back (make-array 300 :element-type 'double-float :initial-element 0.0d0))
       (df64 (make-array 256 :element-type 'double-float :displaced-to back :displaced-index-offset 11))
       (pvec (make-array 128 :initial-contents (loop for i below 128 collect (cons (mod i 40) i))))
       (u8   (make-array 256 :element-type '(unsigned-byte 8))))
  (dotimes (i 256)
    (setf (aref df64 i) (float i 1.0d0)
          (aref u8 i) (mod i 7)))
  (row15 "seq15/position-find-count-key-test-not-disp" 350
    (let ((c1 (count "item-17" strs :test #'equal))
          (p1 (position (float (+ 100 s) 1.0d0) df64 :test #'=))
          (f1 (find (mod s 40) pvec :key #'car :from-end t))
          (c2 (count 0 u8 :test-not #'=)))
      (logand #xffffff (+ c1 (or p1 0) (if f1 (cdr f1) 0) c2)))))

;; 6.6 nsubstitute with :key on u8 + substitute-if/:from-end/:count on list + substitute-if-not on f64
(let ((u8-src (make-array 256 :element-type '(unsigned-byte 8)))
      (u8-buf (make-array 256 :element-type '(unsigned-byte 8)))
      (lst (loop for i below 128 collect i))
      (f64 (make-array 128 :element-type 'double-float)))
  (dotimes (i 256) (setf (aref u8-src i) (logand i 255)))
  (dotimes (i 128) (setf (aref f64 i) (if (evenp i) (float i 1.0d0) (- (float i 1.0d0)))))
  (row15 "seq15/nsubstitute-typed-key-and-substitute-if-kw" 250
    (replace u8-buf u8-src)
    (nsubstitute 99 1 u8-buf :key (lambda (x) (logand (the fixnum x) 3)))
    (let ((r1 (substitute-if 0 #'evenp lst :from-end t :count 20))
          (r2 (substitute-if-not 0.0d0 #'plusp f64 :key #'identity)))
      (logand #xffffff (+ (aref u8-buf (logand s 255))
                          (car (nthcdr 100 r1))
                          (truncate (aref r2 (logand s 127))))))))

;; 6.7 delete-duplicates/remove-duplicates on u32, f64, non-ASCII wide string, and list :start
(let ((u32 (make-array 128 :element-type '(unsigned-byte 32)))
      (f64 (make-array 128 :element-type 'double-float))
      (wg  (make-array 128 :element-type 'character))
      (lst (loop for i below 160 collect (mod (* i 7) 40))))
  (dotimes (i 128)
    (setf (aref u32 i) (mod (* i 11) 37)
          (aref f64 i) (float (mod (* i 13) 31) 1.0d0)
          (char wg i) (code-char (+ #x03b1 (mod i 24)))))
  (row15 "seq15/delete-remove-duplicates-u32-f64-wide-list-start" 180
    (let ((d1 (delete-duplicates (copy-seq u32)))
          (d2 (remove-duplicates f64 :from-end t))
          (d3 (remove-duplicates wg))
          (d4 (remove-duplicates lst :start 12 :end 150)))
      (logand #xffffff (+ (length d1) (length d2) (length d3) (length d4)
                          (aref d1 0) (char-code (char d3 0)) s)))))

;; 6.8 reverse on list, nreverse on displaced bit-vector, sort on u32 with custom predicate
(let* ((lst (loop for i below 256 collect i))
       (bpool (make-array 300 :element-type 'bit :initial-element 0))
       (dbit (make-array 256 :element-type 'bit :displaced-to bpool :displaced-index-offset 13))
       (u32-src (make-array 128 :element-type '(unsigned-byte 32)))
       (u32-buf (make-array 128 :element-type '(unsigned-byte 32))))
  (dotimes (i 256) (setf (bit dbit i) (logand (logxor i (ash i -3)) 1)))
  (dotimes (i 128) (setf (aref u32-src i) (logand #xffff (+ (* i 97) 13))))
  (row15 "seq15/reverse-list-nreverse-disp-bit-and-sort-u32-custom" 300
    (let ((rl (reverse lst)))
      (nreverse dbit)
      (replace u32-buf u32-src)
      (sort u32-buf (lambda (a b) (< (logand (the fixnum a) 255) (logand (the fixnum b) 255))))
      (logand #xffffff (+ (car rl) (bit dbit (logand s 255)) (aref u32-buf (logand s 127)))))))

;;; ============================================================================
;;; 7. LIST15 — Lists, Trees & Set Operations (8 benchmarks)
;;; ============================================================================

(defun r15-user-key (x) (if (consp x) (car x) x))

;; 7.1 nset-exclusive-or medium (len 80) :test #'equal + asymmetric set-exclusive-or (12 vs 250)
(let ((l1 (loop for i below 80 collect (format nil "k~D" (* i 2))))
      (l2 (loop for i below 80 collect (format nil "k~D" (+ 40 (* i 2)))))
      (s12 (loop for i below 12 collect (* i 19)))
      (b250 (loop for i below 250 collect i)))
  (row15 "list15/nset-exclusive-or-medium-and-asym" 150
    (let ((r1 (nset-exclusive-or (copy-list l1) (copy-list l2) :test #'equal))
          (r2 (set-exclusive-or s12 b250 :test #'eql)))
      (logand #xffffff (+ (length r1) (length r2) s)))))

;; 7.2 union/intersection/set-difference with :key on symbol alists & medium asymmetric
(let ((al1 (loop for i below 100 collect (cons (intern (format nil "R15S-~D" i)) i)))
      (al2 (loop for i from 50 below 150 collect (cons (intern (format nil "R15S-~D" i)) i)))
      (l24 (loop for i below 24 collect (cons i i)))
      (l14 (loop for i from 10 below 24 collect (cons i i)))
      (sm3 '(5 50 250))
      (bg300 (loop for i below 300 collect i)))
  (row15 "list15/set-ops-key-sym-and-medium-asymmetric" 200
    (let ((r1 (intersection al1 al2 :key #'car :test #'eq))
          (r2 (set-difference l24 l14 :key #'car :test #'eql))
          (r3 (union sm3 bg300)))
      (logand #xffffff (+ (length r1) (length r2) (length r3) s)))))

;; 7.3 sublis/nsublis len-9 alist :test #'equal + len-16 :key #'r15-user-key :test #'eq
(let* ((al9 (loop for i below 9 collect (cons (format nil "w~D" i) (format nil "W~D" i))))
       (al16 (loop for i below 16 collect (cons (intern (format nil "R15K-~D" i)) i)))
       (tree1 (loop for i below 48 collect (list (format nil "w~D" (mod i 12)) (format nil "w~D" (mod (+ i 3) 12)))))
       (tree2 (loop for i below 48 collect (cons (intern (format nil "R15K-~D" (mod i 20))) i))))
  (row15 "list15/sublis-nsublis-len9-key-and-equal" 200
    (let ((r1 (sublis al9 tree1 :test #'equal))
          (r2 (nsublis al16 (copy-tree tree2) :key #'r15-user-key :test #'eq)))
      (logand #xffffff (+ (length r1) (length r2) (char-code (char (caar r1) 0)) s)))))

;; 7.4 subst-if / nsubst-if-not with :key on nested trees
(let ((tr1 (loop for i below 40 collect (list (cons i (+ i 1)) (cons (+ i 2) (+ i 3)))))
      (tr2 (loop for i below 40 collect (list 'a 1 'b 2))))
  (row15 "list15/subst-nsubst-if-not-with-key" 300
    (let ((r1 (subst-if 0 #'evenp tr1 :key (lambda (x) (if (consp x) (if (integerp (car x)) (car x) 1) 1))))
          (r2 (nsubst-if-not :ok (lambda (x) (or (consp x) (symbolp x))) (copy-tree tr2) :key #'identity)))
      (logand #xffffff (+ (length r1) (length r2) s)))))

;; 7.5 tree-equal with :test #'equalp, :test #'char-equal, and :test-not #'/=
(let ((t1 (loop for i below 40 collect (list (float i 1.0d0) (bstr15 "AbCd") i)))
      (t2 (loop for i below 40 collect (list i (bstr15 "aBcD") (float i 1.0d0))))
      (ct1 (labels ((mk (d) (if (<= d 0) #\a (cons (mk (1- d)) (cons #\Z #\m))))) (mk 5)))
      (ct2 (labels ((mk (d) (if (<= d 0) #\A (cons (mk (1- d)) (cons #\z #\M))))) (mk 5)))
      (nt1 (labels ((mk (d n) (if (<= d 0) n (cons (mk (1- d) n) (mk (1- d) (+ n 1)))))) (mk 5 1)))
      (nt2 (labels ((mk (d n) (if (<= d 0) n (cons (mk (1- d) n) (mk (1- d) (+ n 1)))))) (mk 5 1))))
  (row15 "list15/tree-equal-equalp-char-equal-and-test-not" 400
    (let ((acc 0))
      (when (tree-equal t1 t2 :test #'equalp) (incf acc 1))
      (when (tree-equal ct1 ct2 :test #'char-equal) (incf acc 2))
      (when (tree-equal nt1 nt2 :test-not #'/=) (incf acc 4))
      (logand #xffffff (+ acc s)))))

;; 7.6 list-length on long list (1000) + butlast with n=5 (len 400)
(let ((l1000 (loop for i below 1000 collect i))
      (l400  (loop for i below 400 collect i)))
  (row15 "list15/list-length-long-and-butlast-n" 400
    (let ((n (list-length l1000))
          (b (butlast l400 5)))
      (logand #xffffff (+ n (car b) (length b) s)))))

;; 7.7 rassoc :test #'equal :key #'user-key + dynamic member-if-not + rassoc-if-not
(let ((al (loop for i below 80 collect (cons i (cons (format nil "val-~D" i) i))))
      (nums (loop for i below 80 collect i))
      (al2 (loop for i below 80 collect (cons i (cons i i)))))
  (row15 "list15/rassoc-equal-user-key-and-dyn-if-not" 400
    (let* ((bound (+ 50 (logand s 15)))
           (pred (lambda (x) (< (the fixnum x) bound)))
           (r1 (rassoc "val-63" al :test #'equal :key #'r15-user-key))
           (r2 (member-if-not pred nums))
           (r3 (rassoc-if-not pred al2 :key #'car)))
      (logand #xffffff (+ (if r1 (car r1) 0) (if r2 (car r2) 0) (if r3 (car r3) 0))))))

;; 7.8 mapcan/maplist on 6 lists + make-list :initial-element + 6-arg list*
(let ((l1 (loop for i below 48 collect i))
      (l2 (loop for i below 48 collect (+ i 1)))
      (l3 (loop for i below 48 collect (+ i 2)))
      (l4 (loop for i below 48 collect (+ i 3)))
      (l5 (loop for i below 48 collect (+ i 4)))
      (l6 (loop for i below 48 collect (+ i 5))))
  (row15 "list15/mapcan-maplist-6lists-make-list-and-list-star" 350
    (let ((r1 (mapcan (lambda (a b c d e f)
                        (when (evenp a) (list (+ a b c d e f))))
                      l1 l2 l3 l4 l5 l6))
          (r2 (maplist (lambda (a b c d e f)
                         (+ (car a) (car b) (car c) (car d) (car e) (car f)))
                       l1 l2 l3 l4 l5 l6))
          (r3 (make-list 32 :initial-element s))
          (r4 (list* 1 2 3 4 5 l1)))
      (logand #xffffff (+ (car r1) (car r2) (car r3) (car r4) (length r1))))))

;;; ============================================================================
;;; 8. CLOS15 — CLOS, MOP, Conditions, Types & Structs (7 benchmarks)
;;; ============================================================================

(defclass r15-cslot ()
  ((inst-a :initarg :a :initform 1)
   (cls-x  :allocation :class :initform 10)
   (cls-y  :allocation :class :initform 20)))

(defstruct r15-dstruct (a 1) (b 2) (c 3) (d 4))

(defclass r15-ch-a () ((x :initarg :x :initform 1) (y :initarg :y :initform 2)))
(defclass r15-ch-b () ((x :initarg :x :initform 1) (z :initarg :z :initform 3)))

(defmethod update-instance-for-different-class :after ((prev r15-ch-a) (cur r15-ch-b) &key)
  (setf (slot-value cur 'z) (+ (slot-value prev 'y) 10)))

(defclass r15-obs () ((a :initarg :a :initform 1) (b :initarg :b :initform 2)))

(defclass r15-m0 () ())
(defclass r15-m1 (r15-m0) ())
(defclass r15-m2 (r15-m1) ())
(defclass r15-m3 (r15-m0) ())
(defclass r15-m4 (r15-m2 r15-m3) ())

(defgeneric r15-gf12 (x y))
(defmethod r15-gf12 ((x r15-m0) (y r15-m0)) 1)
(defmethod r15-gf12 ((x r15-m1) (y r15-m0)) 2)
(defmethod r15-gf12 ((x r15-m2) (y r15-m0)) 3)
(defmethod r15-gf12 ((x r15-m3) (y r15-m0)) 4)
(defmethod r15-gf12 ((x r15-m4) (y r15-m0)) 5)
(defmethod r15-gf12 ((x r15-m0) (y r15-m1)) 6)
(defmethod r15-gf12 ((x r15-m1) (y r15-m1)) 7)
(defmethod r15-gf12 ((x r15-m2) (y r15-m1)) 8)
(defmethod r15-gf12 ((x r15-m4) (y r15-m2)) 9)
(defmethod r15-gf12 ((x r15-m4) (y r15-m4)) 10)
(defmethod r15-gf12 ((x integer) (y integer)) (+ x y))
(defmethod r15-gf12 ((x string) (y integer)) (+ (length x) y))

(defvar *r15-sent-inst* (make-instance 'r15-m1))
(defgeneric r15-eql-gf (op val))
(defmethod r15-eql-gf ((op (eql :add)) (val integer)) (+ val 1))
(defmethod r15-eql-gf ((op (eql 0)) (val integer)) (+ val 2))
(defmethod r15-eql-gf ((op (eql #\a)) (val integer)) (+ val 3))
(defmethod r15-eql-gf ((op (eql *r15-sent-inst*)) (val integer)) (+ val 4))
(defmethod r15-eql-gf ((op r15-m0) (val integer)) (+ val 5))
(defmethod r15-eql-gf (op val) (declare (ignore op val)) 0)

(defun r15-pos-even-p (x) (and (integerp x) (> x 0) (evenp x)))

(defclass r15-mi-a () ((s1 :initarg :s1 :accessor r15-s1) (s2 :initarg :s2 :accessor r15-s2)))
(defclass r15-mi-b () ((s3 :initarg :s3 :accessor r15-s3) (s4 :initarg :s4 :accessor r15-s4)))
(defclass r15-mi-1 (r15-mi-a r15-mi-b) ((s5 :initarg :s5 :accessor r15-s5)))
(defclass r15-mi-2 (r15-mi-b r15-mi-a) ((s5 :initarg :s5 :accessor r15-s5)))
(defclass r15-mi-3 (r15-mi-1) ((s6 :initarg :s6 :initform 9)))
(defclass r15-mi-4 (r15-mi-2) ((s6 :initarg :s6 :initform 11)))

(declaim (notinline r15-mi-step))
(defun r15-mi-step (o)
  (with-slots (s1 s2 s3 s4 s5) o
    (incf s1)
    (with-accessors ((a1 r15-s1) (a3 r15-s3) (a5 r15-s5)) o
      (setf a3 (+ a1 s2 s4 a5))
      a3)))

;; 8.1 Dynamic slot-value/setf/boundp/makunbound on :allocation :class & defstruct
(let ((ci (make-instance 'r15-cslot :a 5))
      (ds (make-r15-dstruct :a 1 :b 2 :c 3 :d 4))
      (cnames #(inst-a cls-x cls-y))
      (dnames #(a b c d)))
  (row15 "clos15/dyn-slot-value-class-alloc-and-struct" 2000
    (let ((acc 0))
      (dotimes (i 3)
        (let ((sn (svref cnames i)))
          (when (slot-boundp ci sn)
            (incf acc (the fixnum (slot-value ci sn))))
          (setf (slot-value ci sn) (+ i 10))))
      (slot-makunbound ci 'inst-a)
      (unless (slot-boundp ci 'inst-a)
        (setf (slot-value ci 'inst-a) 5))
      (dotimes (i 4)
        (let ((sn (svref dnames i)))
          (incf acc (the fixnum (slot-value ds sn)))
          (setf (slot-value ds sn) (+ i s))))
      (logand #xffffff acc))))

;; 8.2 change-class with symbol + :initargs + update-instance + make-instances-obsolete
(let ((obj (make-instance 'r15-ch-a :x 10 :y 20))
      (obs-cls (find-class 'r15-obs))
      (obs-vec (make-array 16)))
  (dotimes (i 16) (setf (svref obs-vec i) (make-instance 'r15-obs :a i :b (* i 2))))
  (row15 "clos15/change-class-initargs-and-obsolete-update" 250
    (change-class obj 'r15-ch-b :x (+ 10 s))
    (let ((z (slot-value obj 'z)))
      (change-class obj 'r15-ch-a :y (+ 20 s))
      (make-instances-obsolete obs-cls)
      (let ((acc z))
        (dotimes (i 16)
          (incf acc (the fixnum (slot-value (svref obs-vec i) 'a))))
        (logand #xffffff acc)))))

;; 8.3 compute-applicable-methods, find-method, and remove-method/add-method
(let ((gf #'r15-gf12)
      (o4 (make-instance 'r15-m4))
      (o2 (make-instance 'r15-m2))
      (c-str (find-class 'string))
      (c-int (find-class 'integer)))
  (row15 "clos15/compute-applicable-methods-find-add-remove" 400
    (let* ((ms (compute-applicable-methods gf (list o4 o2)))
           (m (find-method gf nil (list c-str c-int))))
      (remove-method gf m)
      (add-method gf m)
      (logand #xffffff (+ (length ms) (r15-gf12 "abc" s))))))

;; 8.4 2-arg GF with mixed eql specializers (symbol, fixnum, char, CLOS instance, class)
(let ((ops (vector :add 0 #\a *r15-sent-inst* (make-instance 'r15-m2) :other)))
  (row15 "clos15/gf-2arg-mixed-eql-specializers" 3000
    (let ((acc 0))
      (dotimes (i 6 acc)
        (setf acc (logand #xffffff (+ acc (r15-eql-gf (svref ops i) (+ i s)))))))))

;; 8.5 restart-bind + with-condition-restarts + compute-restarts/find-restart + handler-bind
(define-condition r15-cond (condition) ((val :initarg :val :reader r15-cond-val)))
(row15 "clos15/restart-bind-cond-restarts-and-handler-bind" 800
  (let ((tag (+ s 10))
        (acc 0))
    (restart-bind ((r15-r1 (lambda (x) (return-from nil (+ x tag))))
                   (r15-r2 (lambda () 0)))
      (let ((c (make-condition 'r15-cond :val s))
            (r1 (find-restart 'r15-r1)))
        (with-condition-restarts c (list r1)
          (let ((rs (compute-restarts c))
                (found (find-restart r1 c)))
            (incf acc (+ (if (member r1 rs) 1 0) (if found 1 0)))
            (handler-bind ((r15-cond (lambda (cond)
                                       (incf acc (+ tag (r15-cond-val cond)))))
                           (warning (lambda (w) (declare (ignore w)) (incf acc 2))))
              (signal c))))))
    (logand #xffffff acc)))

;; 8.6 dynamic typep on u16/c128 simple-array, exclusive bounds, satisfies, vector-dim + ucpt
(let ((au16 (make-array 8 :element-type '(unsigned-byte 16) :initial-element 1))
      (ac128 (make-array 8 :element-type '(complex double-float) :initial-element #C(1.0d0 0.0d0)))
      (au8 (make-array 10 :element-type '(unsigned-byte 8) :initial-element 2))
      (specs (vector '(simple-array (unsigned-byte 16) (*))
                     '(simple-array (complex double-float) (*))
                     '(real (0.0d0) (1.0d0))
                     '(satisfies r15-pos-even-p)
                     '(vector (unsigned-byte 8) 10)))
      (ucpt-specs (vector '(real (0.0d0) (1.0d0)) '(or single-float double-float) 'fixnum)))
  (row15 "clos15/typep-s16-c128-excl-bounds-satisfies-ucpt" 1200
    (let ((acc 0))
      (when (typep au16 (svref specs 0)) (incf acc 1))
      (when (typep ac128 (svref specs 1)) (incf acc 2))
      (when (typep 0.5d0 (svref specs 2)) (incf acc 4))
      (when (typep 42 (svref specs 3)) (incf acc 8))
      (when (typep au8 (svref specs 4)) (incf acc 16))
      (dotimes (i 3)
        (when (upgraded-complex-part-type (svref ucpt-specs i)) (incf acc 32)))
      (logand #xffffff (+ acc s)))))

;; 8.7 coerce to (vector double-float), u16 simple-array, bit-vector, list + MI with-slots
(let ((lst (loop for i below 32 collect (float i 1.0d0)))
      (u8v (make-array 32 :element-type '(unsigned-byte 8) :initial-contents (loop for i below 32 collect i)))
      (svb (make-array 32 :initial-contents (loop for i below 32 collect (logand i 1))))
      (f64v (make-array 32 :element-type 'double-float :initial-element 1.5d0))
      (objs (vector (make-instance 'r15-mi-1 :s1 1 :s2 2 :s3 3 :s4 4 :s5 5)
                    (make-instance 'r15-mi-2 :s1 1 :s2 2 :s3 3 :s4 4 :s5 5)
                    (make-instance 'r15-mi-3 :s1 1 :s2 2 :s3 3 :s4 4 :s5 5)
                    (make-instance 'r15-mi-4 :s1 1 :s2 2 :s3 3 :s4 4 :s5 5))))
  (row15 "clos15/coerce-typed-vec-bit-list-and-mi-with-slots" 350
    (let ((c1 (coerce lst '(vector double-float)))
          (c2 (coerce u8v '(simple-array (unsigned-byte 16) (*))))
          (c3 (coerce svb 'bit-vector))
          (c4 (coerce f64v 'list))
          (acc 0))
      (dotimes (i 4)
        (setf (r15-s1 (svref objs i)) 1)
        (incf acc (r15-mi-step (svref objs i))))
      (logand #xffffff (+ acc (truncate (aref c1 31)) (aref c2 31)
                          (bit c3 31) (truncate (car c4)) s)))))

;;; ============================================================================
;;; 9. HASH15 — Hash Tables, Symbols & Packages (7 benchmarks)
;;; ============================================================================

;; 9.1 make-package (:use '("CL")) + intern + unuse-package/use-package + delete-package
(row15 "hash15/make-delete-use-unuse-package" 80
  (let* ((pname (format nil "R15-TMP-PKG-~D" s))
         (existing (find-package pname)))
    (when existing (delete-package existing))
    (let ((p (make-package pname :use '("CL"))))
      (let ((s1 (intern "ALPHA" p))
            (s2 (intern "BETA" p))
            (has-car (eq (find-symbol "CAR" p) 'cl:car)))
        (unuse-package '("CL") p)
        (use-package '("CL") p)
        (delete-package p)
        (logand #xffffff (+ (length (symbol-name s1)) (length (symbol-name s2))
                            (if has-car 1 0) s))))))

;; 9.2 Batch import, export, shadowing-import, unintern of 48 symbols across two packages
(let* ((p1 (or (find-package "R15-BATCH-A") (make-package "R15-BATCH-A" :use nil)))
       (p2 (or (find-package "R15-BATCH-B") (make-package "R15-BATCH-B" :use nil)))
       (syms (loop for i below 48 collect (intern (format nil "BSYM-~D" i) p1))))
  (row15 "hash15/batch-import-export-shadowing-unintern" 80
    (export syms p1)
    (import syms p2)
    (shadowing-import syms p2)
    (let ((cnt 0))
      (dolist (sym syms)
        (when (find-symbol (symbol-name sym) p2) (incf cnt))
        (unintern sym p2))
      (logand #xffffff (+ cnt s)))))

;; 9.3 equalp HT keyed by 2D typed arrays (f64, u8) and 1D c128 vectors
(let ((ht (make-hash-table :test 'equalp))
      (kf (make-array 24))
      (ku (make-array 24))
      (kc (make-array 24)))
  (dotimes (i 24)
    (let ((mf (make-array '(4 4) :element-type 'double-float :initial-element (+ (float i 1.0d0) 0.5d0)))
          (mu (make-array '(4 4) :element-type '(unsigned-byte 8) :initial-element i))
          (vc (make-array 8 :element-type '(complex double-float) :initial-element (complex (float i 1.0d0) -0.5d0))))
      (setf (svref kf i) mf (svref ku i) mu (svref kc i) vc
            (gethash mf ht) i
            (gethash mu ht) (+ i 100)
            (gethash vc ht) (+ i 200))))
  (row15 "hash15/equalp-ht-2d-typed-arrays-and-c128-vec" 350
    (let ((acc 0))
      (dotimes (i 24 acc)
        (incf acc (the fixnum (gethash (svref kf i) ht 0)))
        (incf acc (the fixnum (gethash (svref ku i) ht 0)))
        (incf acc (the fixnum (gethash (svref kc i) ht 0)))))))

;; 9.4 equalp HT keyed by 128-bit bignums, (complex ratio), and #(#\a 1 2 3) mixed simple-vectors
(let ((ht (make-hash-table :test 'equalp))
      (kb (make-array 32))
      (kr (make-array 32))
      (kv (make-array 32)))
  (dotimes (i 32)
    (let ((b (+ (ash (+ 100 i) 70) (* i 1234567)))
          (c (complex (/ (+ i 1) 7) (/ (+ i 2) 11)))
          (v (vector #\a i (+ i 1) (+ i 2))))
      (setf (svref kb i) b (svref kr i) c (svref kv i) v
            (gethash b ht) i
            (gethash c ht) (+ i 50)
            (gethash v ht) (+ i 100))))
  (row15 "hash15/equalp-ht-bignum-cpx-ratio-and-char-sv" 400
    (let ((acc 0))
      (dotimes (i 32 acc)
        (incf acc (the fixnum (gethash (svref kb i) ht 0)))
        (incf acc (the fixnum (gethash (svref kr i) ht 0)))
        (incf acc (the fixnum (gethash (svref kv i) ht 0)))))))

;; 9.5 equal HT keyed by displaced bit-vectors, double-floats, bignums, ratios, and complex
(let ((ht (make-hash-table :test 'equal))
      (bpool (make-array 256 :element-type 'bit :initial-element 0))
      (keys (make-array 80)))
  (dotimes (i 256) (setf (sbit bpool i) (logand (logxor i (ash i -2)) 1)))
  (dotimes (i 16)
    (let ((db (make-array 32 :element-type 'bit :displaced-to bpool :displaced-index-offset (* i 4)))
          (df (+ 1.25d0 (* 0.5d0 i)))
          (bg (+ (ash (+ 10 i) 68) i))
          (rt (/ (+ i 3) 17))
          (cx (complex (+ 1.5d0 i) -2.5d0)))
      (setf (svref keys (+ (* i 5) 0)) db (gethash db ht) (+ i 1)
            (svref keys (+ (* i 5) 1)) df (gethash df ht) (+ i 2)
            (svref keys (+ (* i 5) 2)) bg (gethash bg ht) (+ i 3)
            (svref keys (+ (* i 5) 3)) rt (gethash rt ht) (+ i 4)
            (svref keys (+ (* i 5) 4)) cx (gethash cx ht) (+ i 5))))
  (row15 "hash15/equal-ht-disp-bitvec-dfloat-bignum-cpx" 400
    (let ((acc 0))
      (dotimes (i 80 acc)
        (incf acc (the fixnum (gethash (svref keys i) ht 0)))))))

;; 9.6 eql HT keyed by 128-bit bignums and (complex single-float)
(let ((ht (make-hash-table :test 'eql))
      (kb (make-array 32))
      (kc (make-array 32)))
  (dotimes (i 32)
    (let ((b (+ (ash (+ 50 i) 72) (* i 98765)))
          (c (complex (float (+ i 1) 1.0f0) -2.5f0)))
      (setf (svref kb i) b (svref kc i) c
            (gethash b ht) i
            (gethash c ht) (+ i 100))))
  (row15 "hash15/eql-ht-bignum-and-cpx-sfloat" 600
    (let ((acc 0))
      (dotimes (i 32 acc)
        (incf acc (the fixnum (gethash (svref kb i) ht 0)))
        (incf acc (the fixnum (gethash (svref kc i) ht 0)))))))

;; 9.7 find-symbol on 160-char wide names + displaced intern + with-package-iterator :inherited
(let* ((p-base (or (find-package "R15-ITER-BASE") (make-package "R15-ITER-BASE" :use nil)))
       (p-sub  (or (find-package "R15-ITER-SUB")  (make-package "R15-ITER-SUB" :use (list p-base))))
       (w160-hit (wstr15 (concatenate 'string (make-string 150 :initial-element #\X) "HIT-SYMBOL")))
       (w160-miss (wstr15 (concatenate 'string (make-string 150 :initial-element #\Y) "MISS-SYMB!")))
       (dpool (bstr15 "___DISP-INTERN-NAME-01___"))
       (dname (make-array 19 :element-type 'base-char :displaced-to dpool :displaced-index-offset 3)))
  (dotimes (i 200)
    (export (intern (format nil "BASE-SYM-~D" i) p-base) p-base))
  (dotimes (i 24)
    (intern (format nil "SUB-SYM-~D" i) p-sub))
  (intern w160-hit p-sub)
  (row15 "hash15/find-symbol-long-wide-and-pkg-iterator-inherited" 150
    (let ((acc 0))
      (when (find-symbol w160-hit p-sub) (incf acc 1))
      (unless (find-symbol w160-miss p-sub) (incf acc 2))
      (let ((sym (intern dname p-sub)))
        (incf acc (length (symbol-name sym)))
        (unintern sym p-sub))
      (with-package-iterator (next p-sub :internal :external :inherited)
        (loop (multiple-value-bind (more sym) (next)
                (declare (ignore sym))
                (unless more (return))
                (incf acc 1))))
      (do-external-symbols (sym p-base)
        (declare (ignore sym))
        (incf acc 1))
      (logand #xffffff (+ acc s)))))

;;; ============================================================================
;;; 10. IO15 — Format, Printer, Reader, Streams & Pathnames (7 benchmarks)
;;; ============================================================================

;; 10.1 format ~G, ~w,d,eE, high-precision ~w,dF, and single-float ~F
(row15 "io15/format-general-exp-and-highprec-fixed-float" 800
  (let ((str (format nil "~12,4G ~14,5,2E ~12,8F ~8,3F"
                     (+ 120.0d0 (* 0.5d0 (logand s 7)))
                     1.25d-12
                     (+ 3.125d0 (* 0.0625d0 s))
                     (+ 2.5f0 (* 0.25f0 s)))))
    (sdigest15 str)))

;; 10.2 format ~:D, ~@D, ~36R, ~T, ~*, and ~^ inside ~{~}
(row15 "io15/format-comma-sign-radix36-tab-and-iter" 1500
  (let ((str (format nil "~:D ~@D ~36R~30T~*~{~A~^, ~}"
                     (+ 123456789 (* s 1000))
                     (+ 42 s)
                     (+ 987654 s)
                     'skip-me
                     '("alpha" "beta" "gamma" "delta"))))
    (sdigest15 str)))

;; 10.3 read-from-string on large/small-exp floats, float #C, #+/- features, #\Space
(let ((src "(#C(1.5d0 -2.5d0) 1.25d-45 6.25d23 #+(and common-lisp (not r15-no-such-feat)) 42 #\\Space)"))
  (row15 "io15/read-bigexp-float-cpx-and-features" 800
    (let ((form (read-from-string src)))
      (logand #xffffff (+ (fdigest15 (realpart (first form)))
                          (fdigest15 (second form))
                          (fdigest15 (third form))
                          (fourth form)
                          (char-code (fifth form)) s)))))

;; 10.4 prin1-to-string with *print-base* 16 + *print-radix* t, *print-readably* t, typed arrays
(let* ((nums '(0 15 255 65535 -4096 17/3))
       (f64v (make-array 8 :element-type 'double-float :initial-element 1.5d0))
       (u8v  (make-array 8 :element-type '(unsigned-byte 8) :initial-element 7))
       (bpool (make-array 40 :element-type 'bit :initial-element 1))
       (dbit (make-array 24 :element-type 'bit :displaced-to bpool :displaced-index-offset 4)))
  (row15 "io15/prin1-base16-radix-readably-and-typed-arrays" 800
    (let ((s1 (let ((*print-base* 16) (*print-radix* t))
                (prin1-to-string nums)))
          (s2 (let ((*print-readably* t))
                (prin1-to-string (list "hello" :foo dbit))))
          (s3 (let ((*print-readably* nil) (*print-array* t))
                (prin1-to-string (list f64v u8v)))))
      (logand #xffffff (+ (sdigest15 s1) (if (> (length s2) 10) 1 0) (sdigest15 s3) s)))))

;; 10.5 read-sequence / write-sequence with :start/:end on echo, two-way, and broadcast streams
(let ((payload (make-string 128 :initial-element #\x))
      (buf (make-string 160 :initial-element #\Space)))
  (dotimes (i 128) (setf (char payload i) (code-char (+ 65 (mod i 26)))))
  (row15 "io15/read-write-sequence-compound-streams-start-end" 600
    (let* ((in1 (make-string-input-stream payload))
           (out-e (make-string-output-stream))
           (echo (make-echo-stream in1 out-e))
           (n1 (read-sequence buf echo :start 8 :end 104))
           (in2 (make-string-input-stream payload))
           (out-tw (make-string-output-stream))
           (tw (make-two-way-stream in2 out-tw))
           (n2 (read-sequence buf tw :start 4 :end 68))
           (b1 (make-string-output-stream))
           (b2 (make-string-output-stream))
           (bc (make-broadcast-stream b1 b2)))
      (write-sequence payload bc :start 10 :end 90)
      (logand #xffffff (+ n1 n2 (length (get-output-stream-string out-e))
                          (length (get-output-stream-string b1))
                          (length (get-output-stream-string b2))
                          (char-code (char buf 12)) s)))))

;; 10.6 peek-char (t and delim) + unread-char on two-way, synonym, and concatenated streams
(defvar *r15-syn-stream* nil)
(let ((text1 "   foo,  bar,   baz, qux,  ")
      (text2 "  alpha, beta, gamma"))
  (row15 "io15/peek-char-unread-compound-streams" 600
    (let* ((tw (make-two-way-stream (make-string-input-stream text1) (make-string-output-stream)))
           (*r15-syn-stream* (make-string-input-stream text1))
           (syn (make-synonym-stream '*r15-syn-stream*))
           (cat (make-concatenated-stream (make-string-input-stream text1)
                                          (make-string-input-stream text2)))
           (acc 0))
      (dolist (st (list tw syn cat))
        (dotimes (tok 4)
          (let ((c (peek-char t st nil nil)))
            (when c
              (read-char st)
              (unread-char c st)
              (incf acc (char-code (read-char st)))
              (let ((comma (peek-char #\, st nil nil)))
                (when comma (read-char st) (incf acc 1)))))))
      (logand #xffffff (+ acc s)))))

;; 10.7 parse-namestring (:start/:end + logical) + translate-pathname + #n=/#n# & radix ratios + with-input-from-string :index
(setf (logical-pathname-translations "R15HOST")
      '(("SRC;**;*.*.*" "/tmp/r15out/**/*.*")))
(let ((long-p "____/tmp/r15out/sub/dir/sample-file.lisp____")
      (lp-src (logical-pathname "R15HOST:SRC;SUB;MY-FILE.LISP"))
      (lp-from (logical-pathname "R15HOST:SRC;**;MY-*.LISP"))
      (lp-to (pathname "/tmp/r15out/**/gen-*.fasl"))
      (circ-str "(#1=(a b . #1#) #xFF/10 #b11010101 #o755)")
      (multi-str "10 20 30 40 50"))
  (row15 "io15/parse-namestring-range-logical-and-read-circ-radix" 400
    (let* ((p1 (parse-namestring long-p nil *default-pathname-defaults* :start 4 :end 40))
           (p2 (parse-namestring "R15HOST:SRC;CORE;FOO.LISP"))
           (p3 (translate-pathname lp-src lp-from lp-to))
           (cf (read-from-string circ-str))
           (idx 0)
           (sum 0))
      (with-input-from-string (in multi-str :start 0 :end (length multi-str) :index idx)
        (dotimes (i 5) (incf sum (read in))))
      (logand #xffffff (+ (sdigest15 (pathname-name p1))
                          (sdigest15 (pathname-name p2))
                          (sdigest15 (string-downcase (pathname-name p3)))
                          (numerator (second cf)) (third cf) (fourth cf)
                          idx sum s)))))

;;; ============================================================================
;;; 11. EVAL15 — Eval, Macroexpand, Compile, Loop & Control (7 benchmarks)
;;; ============================================================================

;; 11.1 eval of rotatef/shiftf on array places & setf of ldb
(let ((f1 '(let ((v (vector 1 2 3)))
             (rotatef (aref v 0) (aref v 2))
             (shiftf (aref v 1) 9)
             (+ (aref v 0) (aref v 1) (aref v 2))))
      (f2 '(let ((x #x1234))
             (setf (ldb (byte 4 4) x) #xa)
             x)))
  (row15 "eval15/eval-rotatef-shiftf-aref-and-setf-ldb" 600
    (logand #xffffff (+ (eval f1) (eval f2) s))))

;; 11.2 eval of loop across/maximize & dotimes containing lambda
(let ((f1 '(loop for x across #(3 1 9 4 7 2 8 5) maximize x))
      (f2 '(let ((acc 0))
             (dotimes (i 6 acc)
               (incf acc (funcall (lambda (k) (* k 3)) i))))))
  (row15 "eval15/eval-loop-across-max-and-dotimes-lambda" 500
    (logand #xffffff (+ (eval f1) (eval f2) s))))

;; 11.3 eval of deep 14-variable let* + flet + catch/unwind-protect/throw
(let ((form '(let* ((v1 1) (v2 (+ v1 2)) (v3 (+ v2 3)) (v4 (+ v3 4))
                    (v5 (+ v4 5)) (v6 (+ v5 6)) (v7 (+ v6 7)) (v8 (+ v7 8))
                    (v9 (+ v8 9)) (v10 (+ v9 10)) (v11 (+ v10 11)) (v12 (+ v11 12))
                    (v13 (+ v12 13)) (v14 (+ v13 14)))
               (flet ((mix (a b) (+ a b v1 v7 v14)))
                 (let ((c 0))
                   (+ (catch 'esc
                        (unwind-protect
                            (throw 'esc (mix v2 v13))
                          (incf c v3)))
                      c v4 v12))))))
  (row15 "eval15/eval-deep-letstar-flet-catch-uwp" 800
    (logand #xffffff (+ (eval form) s))))

;; 11.4 apply with 5+ spread args + tail list AND apply with 24-element list
(let ((tail5 '(6 7 8 9 10))
      (list24 (loop for i from 1 to 24 collect i))
      (tail16 (loop for i from 6 to 21 collect i)))
  (row15 "eval15/apply-5spread-and-24arg-list" 2500
    (let ((r1 (apply #'+ 1 2 3 4 5 tail5))
          (r2 (apply #'+ list24))
          (r3 (apply #'list 1 2 3 4 5 tail16)))
      (logand #xffffff (+ r1 r2 (length r3) (car r3) s)))))

;; 11.5 constantly & complement in HOFs (mapcar, count-if, every, remove-if)
(let ((lst (loop for i below 128 collect i))
      (vec (make-array 128 :initial-contents (loop for i below 128 collect i)))
      (v1  (make-array 128 :initial-contents (loop for i below 128 collect i)))
      (v2  (make-array 128 :initial-contents (loop for i below 128 collect (+ i 1))))
      (v3  (make-array 128 :initial-contents (loop for i below 128 collect (+ i 2)))))
  (row15 "eval15/constantly-and-complement-in-hofs" 400
    (let ((c-fn (constantly 42))
          (c-t  (constantly t))
          (n-gt (complement #'>))
          (n-ev (complement #'evenp)))
      (let ((r1 (mapcar c-fn lst))
            (r2 (count-if c-t vec))
            (r3 (every n-gt v1 v2 v3))
            (r4 (remove-if n-ev vec)))
        (logand #xffffff (+ (car r1) r2 (if r3 1 0) (length r4) s))))))

;; 11.6 compiled loop parallel across + untyped f64 maximize + parallel hash-keys & index
(let ((fa (make-array 256 :element-type 'double-float))
      (fb (make-array 256 :element-type 'double-float))
      (ht (make-hash-table :test 'eql)))
  (dotimes (i 256)
    (setf (aref fa i) (* 0.125d0 (1+ (mod (* i 7) 50)))
          (aref fb i) (* 0.25d0 (1+ (mod (* i 11) 40)))))
  (dotimes (i 128) (setf (gethash i ht) (* i 2)))
  (row15 "eval15/compiled-loop-parallel-across-max-and-hash-idx" 500
    (let ((m (loop for a across fa and b across fb maximize (* a b)))
          (c (loop for k being the hash-keys of ht using (hash-value v)
                   and i from 0
                   sum (+ k v i))))
      (logand #xffffff (+ (fdigest15 m) c s)))))

;; 11.7 compile medium loop+typecase+shiftf lambda + macroexpand + full destructuring-bind
(let ((lam '(lambda (v)
              (let ((a 0) (b 1))
                (loop for x across v
                      collect (typecase x
                                (fixnum (shiftf a b x))
                                (double-float (truncate (1+ x)))
                                (t 0))
                      into res
                      finally (return (values (length res) a b))))))
      (sample #(10 2.5d0 20 3.5d0 30))
      (lform '(loop for (k . v) in al when (plusp v) collect k into ks and sum v into tot finally (return (cons ks tot))))
      (pform '(psetf (aref v 0) x (car p) y))
      (db-data '((1 (2 3)) :x 10 :y 20 :z 30 :extra 99)))
  (row15 "eval15/compile-medium-loop-macroexpand-and-dbind-full" 20
    (let ((fn (handler-bind ((warning #'muffle-warning))
                (compile nil lam)))
          (acc 0))
      (multiple-value-bind (n a b) (funcall fn sample)
        (incf acc (+ n a b)))
      (dotimes (i 20)
        (when (consp (macroexpand lform)) (incf acc 1))
        (when (consp (macroexpand pform)) (incf acc 1)))
      (dotimes (i 200)
        (destructuring-bind (&whole w (a (b &optional (c 0 cp)))
                             &key (x 1 xp) (y 2) (z 3) &allow-other-keys
                             &aux (tot (+ a b c x y z)))
            db-data
          (incf acc (+ tot (if cp 1 0) (if xp 1 0) (length w)))))
      (logand #xffffff (+ acc s)))))

;;; ============================================================================
;;; Runner
;;; ============================================================================

(dolist (entry (nreverse *adv-benches*))
  (adv-run (car entry) (cdr entry)))
