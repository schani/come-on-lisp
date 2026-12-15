;;;; Adversarial micro-benchmarks, round 16: COL, SBCL and compiled CLISP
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

(defmacro repeat16 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row16 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat16 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun bstr16 (s)
  (make-array (length s) :element-type 'base-char :initial-contents s))

(defun wstr16 (s)
  (make-array (length s) :element-type 'character :initial-contents s))

(defun fold16 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest16 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest16 (s)
  (let ((h 0))
    (dotimes (i (length s) h)
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP16 — Compiler, Type System, Regalloc, Codegen & Defstruct (9 benchmarks)
;;; ============================================================================

(defvar *r16-seq* 0)

(defstruct (r16-vdf (:type (vector double-float)))
  (x 0.0d0 :type double-float)
  (y 0.0d0 :type double-float)
  (z 0.0d0 :type double-float)
  (w 0.0d0 :type double-float))

(defstruct r16-nonconst
  (id (incf *r16-seq*) :type fixnum)
  (a 0 :type fixnum)
  (b 0 :type fixnum))

(defstruct (r16-big12 (:copier copy-r16-big12))
  (s0 0 :type fixnum) (s1 1 :type fixnum) (s2 2 :type fixnum) (s3 3 :type fixnum)
  (s4 4 :type fixnum) (s5 5 :type fixnum) (s6 6 :type fixnum) (s7 7 :type fixnum)
  (s8 8 :type fixnum) (s9 9 :type fixnum) (s10 10 :type fixnum) (s11 11 :type fixnum))

(declaim (notinline r16-stencil3 r16-countdown-f32 r16-stride2-f64
                    r16-fp-leaf r16-typecase-and-case
                    r16-mv3a r16-mv3b r16-mv6))

(defun r16-stencil3 (src dst n)
  (declare (type (simple-array double-float (*)) src dst)
           (type fixnum n))
  (dotimes (i (- n 2))
    (setf (aref dst (+ i 1))
          (+ (* 0.25d0 (aref src i))
             (* 0.50d0 (aref src (+ i 1)))
             (* 0.25d0 (aref src (+ i 2))))))
  (aref dst (- n 2)))

(defun r16-countdown-f32 (a b n)
  (declare (type (simple-array single-float (*)) a b)
           (type fixnum n))
  (let ((acc 0.0f0))
    (declare (type single-float acc))
    (do ((i (1- n) (1- i)))
        ((< i 0) acc)
      (declare (type fixnum i))
      (incf acc (* (aref a i) (aref b i))))))

(defun r16-stride2-f64 (a n)
  (declare (type (simple-array double-float (*)) a)
           (type fixnum n))
  (let ((acc 0.0d0))
    (declare (type double-float acc))
    (do ((i 0 (+ i 2)))
        ((>= i n) acc)
      (declare (type fixnum i))
      (incf acc (aref a i)))))

(defun r16-fp-leaf (x)
  (declare (type double-float x))
  (+ (* x 0.5d0) 0.125d0))

(defun r16-typecase-and-case (x k)
  (declare (type fixnum k))
  (+ (typecase x
       (fixnum (logand #xfff x))
       ((array double-float (*)) (truncate (aref x 0)))
       ((and integer (not fixnum)) 77)
       (string (length x))
       (t 1))
     (case k
       (0 11) (1 13) (2 17) (3 19) (4 23) (5 29) (6 31) (7 37)
       (8 41) (9 43) (10 47) (11 53) (12 59) (13 61) (14 67)
       (1.5d0 99)
       (t 3))))

(defun r16-mv3a (x) (declare (type fixnum x)) (values (+ x 1) (+ x 2) (+ x 3)))
(defun r16-mv3b (x) (declare (type fixnum x)) (values (* x 2) (+ x 5)))
(defun r16-mv6 (x)
  (declare (type fixnum x))
  (values (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6)))

;; 1.1 expt small constant integer powers (2, 3, 4) on f64/f32/fixnum & (expt 2 k)
(let ((df (make-array 512 :element-type 'double-float))
      (sf (make-array 512 :element-type 'single-float)))
  (dotimes (i 512)
    (setf (aref df i) (* 0.005d0 (1+ (mod i 40)))
          (aref sf i) (* 0.005f0 (1+ (mod i 40)))))
  (row16 "comp16/expt-small-const-int-powers-and-pow2" 160
    (let ((ds 0.0d0) (ss 0.0f0) (isum 0))
      (declare (type double-float ds) (type single-float ss) (type fixnum isum))
      (dotimes (i 512)
        (let ((x (aref df i))
              (y (aref sf i))
              (n (+ 1 (logand (+ i s) 15)))
              (k (logand i 15)))
          (declare (type double-float x) (type single-float y)
                   (type (integer 1 16) n) (type (integer 0 15) k))
          (incf ds (+ (expt x 2) (expt x 3) (expt x 4)))
          (incf ss (+ (expt y 2) (expt y 3)))
          (setf isum (logand #xffffff (+ isum (expt n 2) (expt n 3) (expt 2 k))))))
      (logand #xffffff (+ (fdigest16 ds) (fdigest16 ss) isum)))))

;; 1.2 single-float 2-arg floor/truncate/fround/ffloor with runtime divisor
(row16 "comp16/sfloat-2arg-floor-truncate-fround-ffloor" 120
  (let ((acc 0) (facc 0.0f0)
        (d (+ 1.5f0 (* 0.25f0 (logand s 7)))))
    (declare (type fixnum acc) (type single-float facc d))
    (dotimes (i 512)
      (let ((x (- (* 0.25f0 (float i 1.0f0)) 32.0f0)))
        (declare (type single-float x))
        (multiple-value-bind (q1 r1) (floor x d)
          (declare (type fixnum q1) (type single-float r1))
          (multiple-value-bind (q2 r2) (truncate x d)
            (declare (type fixnum q2) (type single-float r2))
            (multiple-value-bind (fq1 fr1) (fround x d)
              (declare (type single-float fq1 fr1))
              (multiple-value-bind (fq2 fr2) (ffloor x d)
                (declare (type single-float fq2 fr2))
                (setf acc (logand #xffffff (+ acc q1 q2)))
                (incf facc (+ r1 r2 fq1 fr1 fq2 fr2))))))))
    (logand #xffffff (+ acc (fdigest16 facc)))))

;; 1.3 u64 -> float conversion & runtime-divisor u64/s64 ceiling/round
(row16 "comp16/u64-to-float-and-u64-s64-dyn-ceiling-round" 120
  (let ((u (logand #xffffffffffffffff (+ #x8000000100000000 (* s #x10001))))
        (sv (+ -900000000000000000 (* s 97)))
        (d (+ 13 (logand s 31)))
        (dacc 0.0d0) (sacc 0.0f0) (iacc 0))
    (declare (type (unsigned-byte 64) u)
             (type (signed-byte 64) sv)
             (type (integer 13 64) d)
             (type double-float dacc) (type single-float sacc) (type fixnum iacc))
    (dotimes (i 512)
      (incf dacc (* 1.0d-18 (float u 1.0d0)))
      (incf sacc (* 1.0f-18 (float u 1.0f0)))
      (multiple-value-bind (q1 r1) (ceiling u d)
        (declare (type (unsigned-byte 64) q1) (type fixnum r1))
        (multiple-value-bind (q2 r2) (round u d)
          (declare (type (unsigned-byte 64) q2) (type fixnum r2))
          (multiple-value-bind (q3 r3) (round sv d)
            (declare (type (signed-byte 64) q3) (type fixnum r3))
            (setf iacc (logand #xffffff (+ iacc (logand q1 #xff) r1 (logand q2 #xff) r2 (logand q3 #xff) r3))))))
      (setf u (logand #xffffffffffffffff (+ u #x10000003))
            sv (+ sv 997)))
    (logand #xffffff (+ iacc (fdigest16 dacc) (fdigest16 sacc)))))

;; 1.4 (complex single-float) exp/sin/cos & single-float scale-float
(row16 "comp16/c64-exp-sin-cos-and-sfloat-scale-float" 160
  (let ((z (complex (+ 0.25f0 (* 0.005f0 s)) 0.375f0))
        (acc #C(0.0f0 0.0f0))
        (sfacc 0.0f0))
    (declare (type (complex single-float) z acc) (type single-float sfacc))
    (dotimes (i 128)
      (let* ((e (exp z))
             (sn (sin z))
             (cs (cos z))
             (k (- (logand i 7) 3)))
        (declare (type (complex single-float) e sn cs) (type (integer -3 4) k))
        (setf acc (+ acc e sn cs))
        (incf sfacc (scale-float (realpart e) k))
        (setf z (complex (+ 0.1f0 (* 0.002f0 i)) (+ 0.2f0 (* 0.003f0 i))))))
    (logand #xffffff (+ (fdigest16 (realpart acc)) (fdigest16 (imagpart acc)) (fdigest16 sfacc)))))

;; 1.5 64-bit u64 bit-rotate + constant-divisor u64 mod/rem
(row16 "comp16/u64-rotate-and-const-divisor-mod-rem" 120
  (let ((u (logand #xffffffffffffffff (+ #x123456789abcdef1 (* s #x10001))))
        (v (logand #xffffffffffffffff (+ #xfedcba9876543211 (* s #x20003))))
        (acc 0))
    (declare (type (unsigned-byte 64) u v) (type fixnum acc))
    (dotimes (i 1024)
      (let* ((r1 (logior (logand #xffffffffffffffff (ash u 13)) (ash u -51)))
             (r2 (logior (logand #xffffffffffffffff (ash v 17)) (ash v -47)))
             (m1 (mod r1 1000000007))
             (m2 (rem r2 10)))
        (declare (type (unsigned-byte 64) r1 r2) (type fixnum m1 m2))
        (setf u (logand #xffffffffffffffff (+ r1 v))
              v (logxor r2 u))
        (setf acc (logand #xffffff (+ acc m1 m2)))))
    acc))

;; 1.6 Array loop-versioning: 3-point stencil (i+1/i+2), countdown f32, stride-2 f64
(let ((src (make-array 512 :element-type 'double-float))
      (dst (make-array 512 :element-type 'double-float :initial-element 0.0d0))
      (fa  (make-array 512 :element-type 'single-float))
      (fb  (make-array 512 :element-type 'single-float)))
  (dotimes (i 512)
    (setf (aref src i) (* 0.01d0 (1+ i))
          (aref fa i)  (* 0.01f0 (1+ (mod i 31)))
          (aref fb i)  (* 0.02f0 (1+ (mod i 17)))))
  (row16 "comp16/array-loop-versioning-stencil-countdown-stride2" 240
    (let* ((n (- 512 (logand s 3)))
           (r1 (r16-stencil3 src dst n))
           (r2 (r16-countdown-f32 fa fb n))
           (r3 (r16-stride2-f64 src n)))
      (logand #xffffff (+ (fdigest16 r1) (fdigest16 r2) (fdigest16 r3))))))

;; 1.7 FP register pressure: 10 live double-float accumulators across a non-inlined call
(row16 "comp16/fp-regalloc-10-live-dfloats-cross-call" 140
  (let ((h1 (+ 1.0d0 (* 0.01d0 s))) (h2 2.0d0)
        (c0 0.1d0) (c1 0.2d0) (c2 0.3d0) (c3 0.4d0)
        (c4 0.5d0) (c5 0.6d0) (c6 0.7d0) (c7 0.8d0))
    (declare (type double-float h1 h2 c0 c1 c2 c3 c4 c5 c6 c7))
    (dotimes (i 256)
      (let ((k (r16-fp-leaf h1)))
        (declare (type double-float k))
        (dotimes (j 8)
          (setf h1 (+ (* h1 0.999d0) k)
                h2 (+ (* h2 0.998d0) (* h1 0.01d0))))
        (incf c0 (* k 0.001d0)) (incf c1 (* k 0.002d0))
        (incf c2 (* k 0.003d0)) (incf c3 (* k 0.004d0))
        (incf c4 (* k 0.005d0)) (incf c5 (* k 0.006d0))
        (incf c6 (* k 0.007d0)) (incf c7 (* k 0.008d0))))
    (fdigest16 (+ h1 h2 c0 c1 c2 c3 c4 c5 c6 c7))))

;; 1.8 defstruct :type (vector double-float), non-const initform ctor, and 12-slot copy-struct
(let ((vd (make-r16-vdf :x 1.0d0 :y 2.0d0 :z 3.0d0 :w 4.0d0))
      (b12 (make-r16-big12)))
  (row16 "comp16/defstruct-vdf-nonconst-ctor-and-12slot-copy" 300
    (setf *r16-seq* s
          (r16-vdf-x vd) (float (1+ s) 1.0d0))
    (let ((acc 0))
      (declare (type fixnum acc))
      (dotimes (i 64)
        (setf (r16-vdf-x vd) (+ (* (r16-vdf-x vd) 0.99d0) (r16-vdf-y vd) 0.125d0)
              (r16-vdf-z vd) (+ (r16-vdf-z vd) (* 0.01d0 (r16-vdf-w vd))))
        (let ((nc (make-r16-nonconst :a i :b s))
              (cp (copy-r16-big12 b12)))
          (setf acc (logand #xffffff (+ acc (r16-nonconst-id nc) (r16-nonconst-a nc) (r16-big12-s11 cp))))))
      (logand #xffffff (+ acc (fdigest16 (r16-vdf-x vd)) (fdigest16 (r16-vdf-z vd)))))))

;; 1.9 typecase (array double-float (*)) + (and integer (not fixnum)), mixed-key case, mv-call 3 producers, dyn nth-value
(let ((vals (vector 17 (make-array 4 :element-type 'double-float :initial-element 3.5d0)
                    (ash 1 70) "hello" nil)))
  (row16 "comp16/typecase-mixed-case-mvcall-and-dyn-nth-value" 350
    (let ((acc 0))
      (declare (type fixnum acc))
      (dotimes (i 32 acc)
        (incf acc (r16-typecase-and-case (svref vals (mod i 5)) (logand (+ i s) 15)))
        (incf acc (the fixnum (multiple-value-call #'+ (r16-mv3a i) (r16-mv3b s) (r16-mv3a s))))
        (incf acc (the fixnum (nth-value (mod (+ i s) 6) (r16-mv6 i))))
        (setf acc (logand #xffffff acc))))))

;;; ============================================================================
;;; 2. GC16 — GC, Allocator, Write Barriers & Runtime Trampolines (8 benchmarks)
;;; ============================================================================

(defstruct r16-wide48
  (d 0.0d0 :type double-float)
  s01 s02 s03 s04 s05 s06 s07 s08 s09 s10 s11 s12
  s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24
  s25 s26 s27 s28 s29 s30 s31 s32 s33 s34 s35 s36
  s37 s38 s39 s40 s41 s42 s43 s44 s45 s46 s47)

(declaim (notinline r16-deep-catch r16-call-esc r16-mv4-leaf r16-sum12-mv))

(defun r16-deep-catch (depth val)
  (declare (type fixnum depth val))
  (if (<= depth 0)
      (throw 'r16-outer (+ val 7))
      (catch (if (evenp depth) 'r16-inner-a 'r16-inner-b)
        (r16-deep-catch (1- depth) val))))

(defun r16-call-esc (fn k) (funcall fn k))

(defun r16-mv4-leaf (x)
  (declare (type fixnum x))
  (values (+ x 1) (+ x 2) (+ x 3) (+ x 4)))

(defun r16-sum12-mv (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
  (declare (type fixnum a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
  (+ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))

;; 2.1 Old-gen simple-vector sparse mutations with fresh nursery conses
(let ((old-sv (make-array (* 512 2048) :initial-element 0)))
  (let ((tmp nil))
    (dotimes (i 25000) (push i tmp))
    (setf *adv-sink* (car tmp)))
  (row16 "gc16/old-sv-sparse-nursery-ptr-page-scan" 3
    (let ((acc 0))
      (dotimes (round 3)
        (dotimes (p 256)
          (let ((idx (+ (* p 2048) (logand (+ round s) 63))))
            (setf (svref old-sv idx) (cons (+ p s) round))
            (incf acc (logand (the fixnum (car (svref old-sv idx))) #xff))))
        (dotimes (j 45000)
          (let ((c (cons j (cons (+ j 1) nil))))
            (incf acc (logand (car c) 1)))))
      (logand #xffffff acc))))

;; 2.2 Wide 48-slot mixed-raw defstruct graph during GC
(let ((wvec (make-array 2048)))
  (dotimes (i 2048)
    (setf (svref wvec i)
          (make-r16-wide48 :d (float i 1.0d0) :s01 (cons i nil) :s24 i :s47 (cons i 1))))
  (row16 "gc16/wide-48slot-mixed-raw-struct-gc-scan" 3
    (let ((acc 0))
      (dotimes (i 60000)
        (let ((c (cons i (cons (+ i 1) nil))))
          (incf acc (logand (car c) 3))))
      (let ((st (svref wvec (logand s 2047))))
        (logand #xffffff (+ acc (truncate (r16-wide48-d st)) (car (r16-wide48-s01 st))))))))

;; 2.3 Surviving graph of 80-256B medium objects (12-elem vectors & 80-char strings)
(let ((med (make-array 6144)))
  (dotimes (i 6144)
    (setf (svref med i)
          (if (evenp i)
              (make-array 12 :initial-element i)
              (make-string 80 :element-type 'base-char :initial-element #\a))))
  (row16 "gc16/medium-80-256b-surviving-objects-gc" 2
    (let ((acc 0))
      (dotimes (i 50000)
        (let ((v (make-array 12 :initial-element (logand i 255))))
          (incf acc (the fixnum (svref v 0)))))
      (logand #xffffff (+ acc (the fixnum (svref (svref med (* 2 (logand s 1023))) 0)))))))

;; 2.4 Medium/large filled vector alloc churn (16KB-64KB sv, f64, u8)
(row16 "gc16/medium-filled-vec-alloc-churn-16k-64k" 12
  (let ((acc 0))
    (dotimes (i 4)
      (let ((sv (make-array 2048 :initial-element (+ i s)))
            (df (make-array 2048 :element-type 'double-float :initial-element 1.25d0))
            (u8 (make-array 32768 :element-type '(unsigned-byte 8) :initial-element 7)))
        (incf acc (+ (the fixnum (svref sv 2047))
                     (truncate (aref df 2047))
                     (aref u8 32767)))))
    (logand #xffffff acc)))

;; 2.5 Deep balanced binary cons tree (depth 14 = 32767 conses) across GC churn
(let ((tree (labels ((mk (d n)
                       (if (<= d 0)
                           n
                           (cons (mk (1- d) (* n 2)) (mk (1- d) (1+ (* n 2)))))))
              (mk 14 1))))
  (row16 "gc16/balanced-binary-cons-tree-gc-and-sum" 3
    (let ((churn 0))
      (dotimes (i 35000)
        (let ((c (cons i (cons (+ i 1) nil))))
          (incf churn (logand (car c) 1))))
      (labels ((tsum (x)
                 (if (consp x)
                     (logand #xffffff (+ (tsum (car x)) (tsum (cdr x))))
                     (logand #xffffff (the fixnum x)))))
        (logand #xffffff (+ churn (tsum tree) s))))))

;; 2.6 Throwing 48 multiple values across 4 nested unwind-protect frames
(let ((lst48 (loop for i from 1 to 48 collect i)))
  (row16 "gc16/throw-48-values-across-uwp" 800
    (let ((clean 0))
      (let ((vals (multiple-value-list
                   (catch 'r16-mv48
                     (unwind-protect
                         (unwind-protect
                             (unwind-protect
                                 (unwind-protect
                                     (throw 'r16-mv48 (values-list lst48))
                                   (incf clean 1))
                               (incf clean 1))
                           (incf clean 1))
                       (incf clean 1))))))
        (logand #xffffff (+ (length vals) (car vals) (car (last vals)) clean s))))))

;; 2.7 32-deep catch stack + escaping block/tagbody from closures
(row16 "gc16/deep-catch32-and-escaping-block-tagbody" 500
  (let ((r1 (catch 'r16-outer (r16-deep-catch 32 s)))
        (r2 (block blk
              (r16-call-esc (lambda (k) (return-from blk (+ k 10))) s)))
        (r3 0))
    (tagbody
       (r16-call-esc (lambda (k) (setf r3 (+ k 20)) (go done)) s)
     done)
    (logand #xffffff (+ r1 r2 r3))))

;; 2.8 multiple-value-call 12 values + large float-to-bignum (truncate 1d22) & u64 boxing
(let ((sink-v (make-array 32 :initial-element 0)))
  (row16 "gc16/mvcall-12vals-and-large-float-u64-bignum-alloc" 350
    (let ((acc 0)
          (u (+ #x8000000000000001 (* s #x10001))))
      (declare (type (unsigned-byte 64) u))
      (dotimes (i 32)
        (incf acc (the fixnum (multiple-value-call #'r16-sum12-mv
                                (r16-mv4-leaf i) (r16-mv4-leaf (+ i 1)) (r16-mv4-leaf s))))
        (let ((b (truncate (+ 1.0d22 (* 1.0d19 (float i 1.0d0))))))
          (setf (svref sink-v i) u)
          (incf acc (fold16 b)))
        (setf u (logand #xffffffffffffffff (+ u #x10000003))))
      (logand #xffffff (+ acc (fold16 (svref sink-v (logand s 31))))))))

;;; ============================================================================
;;; 3. ARR16 — Arrays & Bit-Vectors (8 benchmarks)
;;; ============================================================================

(declaim (notinline r16-fill-disp-f64 r16-fill-disp-u64 r16-fill-disp-c128))

(defun r16-fill-disp-f64 (v n base)
  (declare (type (array double-float (*)) v) (type fixnum n) (type double-float base))
  (dotimes (i n)
    (setf (aref v i) (+ base (float i 1.0d0))))
  (aref v (1- n)))

(defun r16-fill-disp-u64 (v n base)
  (declare (type (array (unsigned-byte 64) (*)) v)
           (type fixnum n) (type (unsigned-byte 64) base))
  (dotimes (i n)
    (setf (aref v i) (logand #xffffffffffffffff (+ base i))))
  (aref v (1- n)))

(defun r16-fill-disp-c128 (v n z)
  (declare (type (array (complex double-float) (*)) v)
           (type fixnum n) (type (complex double-float) z))
  (dotimes (i n)
    (setf (aref v i) (+ z (complex (float i 1.0d0) 0.5d0))))
  (aref v (1- n)))

;; 3.1 (setf (aref slice i) val) on declared 1D views displaced to 2D f64/u64/c128 matrices
(let* ((m-f64  (make-array '(16 64) :element-type 'double-float :initial-element 0.0d0))
       (sl-f64 (make-array 64 :element-type 'double-float :displaced-to m-f64 :displaced-index-offset 128))
       (m-u64  (make-array '(16 64) :element-type '(unsigned-byte 64) :initial-element 0))
       (sl-u64 (make-array 64 :element-type '(unsigned-byte 64) :displaced-to m-u64 :displaced-index-offset 128))
       (m-c128 (make-array '(16 64) :element-type '(complex double-float) :initial-element #C(0.0d0 0.0d0)))
       (sl-c128 (make-array 64 :element-type '(complex double-float) :displaced-to m-c128 :displaced-index-offset 128)))
  (row16 "arr16/setf-aref-1d-slice-displaced-to-2d-f64-u64-c128" 600
    (let ((r1 (r16-fill-disp-f64 sl-f64 64 (float s 1.0d0)))
          (r2 (r16-fill-disp-u64 sl-u64 64 (+ #x8000000000000000 s)))
          (r3 (r16-fill-disp-c128 sl-c128 64 (complex (float s 1.0d0) -0.25d0))))
      (logand #xffffff (+ (fdigest16 r1) (ldb (byte 16 0) r2) (fdigest16 (realpart r3)))))))

;; 3.2 make-array :displaced-to dynamic (list r c) + 3D displaced + 3D :initial-element
(let ((bf64 (make-array 256 :element-type 'double-float :initial-element 1.5d0))
      (bu8  (make-array 256 :element-type '(unsigned-byte 8) :initial-element 7))
      (bbit (make-array 256 :element-type 'bit :initial-element 1)))
  (row16 "arr16/make-array-disp-dyn-2d-3d-and-3d-init-elem" 1000
    (let* ((off (logand s 15))
           (r (if (evenp s) 4 8))
           (c (if (evenp s) 8 4))
           (d1 (make-array (list r c) :element-type 'double-float :displaced-to bf64 :displaced-index-offset off))
           (d2 (make-array '(2 4 4) :element-type '(unsigned-byte 8) :displaced-to bu8 :displaced-index-offset off))
           (d3 (make-array '(2 4 4) :element-type 'bit :displaced-to bbit :displaced-index-offset off))
           (a1 (make-array '(4 4 4) :element-type 'double-float :initial-element 1.0d0))
           (a2 (make-array '(4 4 4) :element-type 'single-float :initial-element 0.5f0))
           (a3 (make-array '(4 4 4) :element-type '(signed-byte 16) :initial-element -3)))
      (logand #xffffff (+ (truncate (aref d1 0 0)) (aref d2 0 0 0) (bit d3 0 0 0)
                          (truncate (aref a1 3 3 3)) (truncate (* 2.0f0 (aref a2 3 3 3)))
                          (aref a3 3 3 3))))))

;; 3.3 array-element-type on narrow u7/u15/u31 + 5D array-dimensions / array-displacement
(let* ((a7  (make-array 16 :element-type '(unsigned-byte 7) :initial-element 1))
       (a15 (make-array 16 :element-type '(unsigned-byte 15) :initial-element 2))
       (a31 (make-array 16 :element-type '(unsigned-byte 31) :initial-element 3))
       (a5d (make-array '(2 2 2 2 2) :element-type 'fixnum :initial-element 4))
       (back (make-array 64 :element-type 'fixnum :initial-element 5))
       (d5d (make-array '(2 2 2 2 2) :element-type 'fixnum :displaced-to back :displaced-index-offset 4))
       (nvec (vector a7 a15 a31 a7))
       (hvec (vector a5d d5d a5d d5d)))
  (row16 "arr16/array-element-type-narrow-and-5d-dimensions" 3000
    (let* ((i (logand s 3))
           (e1 (array-element-type (svref nvec i)))
           (e2 (array-element-type (svref nvec (logand (+ i 1) 3))))
           (e3 (array-element-type (svref nvec (logand (+ i 2) 3))))
           (h  (svref hvec i))
           (dm (array-dimensions h))
           (ts (array-total-size (svref hvec 1))))
      (multiple-value-bind (tgt off) (array-displacement (svref hvec 1))
        (logand #xffffff (+ (if e1 1 0) (if e2 2 0) (if e3 4 0)
                            (length dm) ts off (if tgt 1 0) s))))))

;; 3.4 adjust-array 3D u2, 3D f32 :initial-element, adjustable narrow u15, and :displaced-to + :fill-pointer
(let ((a3u2 (make-array '(2 4 8) :element-type '(unsigned-byte 2) :adjustable t :initial-element 1))
      (a3f32 (make-array '(2 4 4) :element-type 'single-float :adjustable t :initial-element 1.0f0))
      (au15 (make-array 32 :element-type '(unsigned-byte 15) :adjustable t :initial-element 5))
      (tgt1 (make-array 64 :initial-element 11))
      (tgt2 (make-array 64 :initial-element 22))
      (dfp  (make-array 16 :adjustable t :fill-pointer 8 :initial-element 0)))
  (row16 "arr16/adjust-array-3d-u2-f32-narrow-u15-and-redisp-fp" 600
    (let ((w (if (evenp s) 12 8)))
      (adjust-array a3u2 (list 2 4 w) :initial-element 2)
      (adjust-array a3f32 (list 2 4 (if (evenp s) 6 4)) :initial-element 0.5f0)
      (adjust-array au15 (if (evenp s) 48 32) :initial-element 9)
      (adjust-array dfp 16 :displaced-to (if (evenp s) tgt1 tgt2)
                    :displaced-index-offset (logand s 7) :fill-pointer 10)
      (logand #xffffff (+ (aref a3u2 0 0 0) (truncate (* 2.0f0 (aref a3f32 0 0 0)))
                          (aref au15 0) (aref dfp 0) (fill-pointer dfp))))))

;; 3.5 vector-push & 2-arg vector-push-extend (no growth) on u8/s16/u64/base-char/bit + displaced narrow u15
(let* ((vu8 (make-array 128 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0))
       (vs16 (make-array 128 :element-type '(signed-byte 16) :adjustable t :fill-pointer 0))
       (vu64 (make-array 128 :element-type '(unsigned-byte 64) :adjustable t :fill-pointer 0))
       (vbc (make-array 128 :element-type 'base-char :adjustable t :fill-pointer 0))
       (vbit (make-array 128 :element-type 'bit :adjustable t :fill-pointer 0))
       (bu15 (make-array 256 :element-type '(unsigned-byte 15) :initial-element 0))
       (du15 (make-array 128 :element-type '(unsigned-byte 15) :fill-pointer 0
                         :displaced-to bu15 :displaced-index-offset 8)))
  (row16 "arr16/vector-push-and-2arg-vpe-typed-and-disp-narrow" 180
    (setf (fill-pointer vu8) 0 (fill-pointer vs16) 0 (fill-pointer vu64) 0
          (fill-pointer vbc) 0 (fill-pointer vbit) 0 (fill-pointer du15) 0)
    (dotimes (i 128)
      (vector-push (logand (+ i s) 255) vu8)
      (vector-push-extend (- i s) vs16)
      (vector-push-extend (+ #x100000000 i) vu64)
      (vector-push (code-char (+ 65 (mod i 26))) vbc)
      (vector-push-extend (logand i 1) vbit)
      (vector-push (+ i s) du15))
    (logand #xffffff (+ (aref vu8 127) (aref vs16 127) (logand (aref vu64 127) #xff)
                        (char-code (char vbc 127)) (bit vbit 127) (aref du15 127)))))

;; 3.6 vector-pop on fill-pointer views displaced to 2D/adjustable arrays + f32/s16/bit
(let* ((m2d (make-array '(8 64) :element-type 'double-float :initial-element 2.5d0))
       (vdm (make-array 64 :element-type 'double-float :fill-pointer 64
                        :displaced-to m2d :displaced-index-offset 64))
       (au8 (make-array 128 :element-type '(unsigned-byte 8) :adjustable t :initial-element 9))
       (vda (make-array 64 :element-type '(unsigned-byte 8) :fill-pointer 64
                        :displaced-to au8 :displaced-index-offset 4))
       (vf32 (make-array 64 :element-type 'single-float :fill-pointer 64 :initial-element 1.5f0))
       (vs16 (make-array 64 :element-type '(signed-byte 16) :fill-pointer 64 :initial-element -5))
       (vbit (make-array 64 :element-type 'bit :fill-pointer 64 :initial-element 1)))
  (row16 "arr16/vector-pop-disp-to-header-and-f32-s16-bit" 250
    (setf (fill-pointer vdm) 64 (fill-pointer vda) 64
          (fill-pointer vf32) 64 (fill-pointer vs16) 64 (fill-pointer vbit) 64)
    (let ((acc 0) (facc 0.0d0))
      (dotimes (i 64)
        (incf facc (vector-pop vdm))
        (incf acc (+ (vector-pop vda) (truncate (* 2.0f0 (vector-pop vf32)))
                     (vector-pop vs16) (vector-pop vbit))))
      (logand #xffffff (+ acc (fdigest16 facc) s)))))

;; 3.7 3D aref/(setf aref) on base-char, character, u2, and 3D f32 displaced to 2D matrix
(let* ((a3bc (make-array '(4 8 8) :element-type 'base-char :initial-element #\a))
       (a3wc (make-array '(4 8 8) :element-type 'character :initial-element #\b))
       (a3u2 (make-array '(4 8 8) :element-type '(unsigned-byte 2) :initial-element 1))
       (m2f  (make-array '(16 8) :element-type 'single-float :initial-element 1.25f0))
       (d3f  (make-array '(4 4 8) :element-type 'single-float :displaced-to m2f :displaced-index-offset 0)))
  (row16 "arr16/3d-aref-setf-bchar-wchar-u2-and-disp-to-2d" 150
    (let ((acc 0))
      (dotimes (i 4)
        (dotimes (j 4)
          (dotimes (k 8)
            (let ((c1 (aref a3bc i j k))
                  (c2 (aref a3wc i j k))
                  (u  (aref a3u2 i j k))
                  (f  (aref d3f i j k)))
              (setf (aref a3bc i j k) (code-char (+ 97 (logand (+ i j k s) 15)))
                    (aref a3wc i j k) (code-char (+ 65 (logand (+ i j k s) 15)))
                    (aref a3u2 i j k) (logand (+ u 1) 3)
                    (aref d3f i j k)  (+ f 0.25f0))
              (incf acc (+ (char-code c1) (char-code c2) u))))))
      (setf (aref d3f 0 0 0) 1.25f0)
      (logand #xffffff (+ acc (truncate (* 4.0f0 (aref d3f 3 3 7))))))))

;; 3.8 bit-* ops: 3D opt=nil allocation, unaligned displaced bit-not, simple + non-overlapping slice
(let* ((b3a (make-array '(4 8 32) :element-type 'bit :initial-element 1))
       (b3b (make-array '(4 8 32) :element-type 'bit :initial-element 0))
       (pool (make-array 2048 :element-type 'bit :initial-element 0))
       (du  (make-array 1024 :element-type 'bit :displaced-to pool :displaced-index-offset 13))
       (sb1 (make-array 2048 :element-type 'bit :initial-element 1))
       (sb2 (make-array 1024 :element-type 'bit :initial-element 0))
       (sl-a (make-array 1024 :element-type 'bit :displaced-to sb1 :displaced-index-offset 0))
       (sl-b (make-array 1024 :element-type 'bit :displaced-to sb1 :displaced-index-offset 1024)))
  (dotimes (i 1024)
    (setf (bit du i) (logand i 1)
          (sbit sb2 i) (logand (ash i -1) 1)))
  (row16 "arr16/bit-ops-3d-alloc-unaligned-not-and-nonoverlap-slice" 350
    (let ((r1 (bit-and b3a b3b nil))
          (r2 (bit-orc2 b3a b3b nil)))
      (bit-not du t)
      (bit-xor sl-a sb2 sl-b)
      (logand #xffffff (+ (bit r1 0 0 0) (bit r2 3 7 31)
                          (bit du (logand s 1023)) (bit sl-b (logand s 1023)))))))

;;; ============================================================================
;;; 4. STR16 — Strings & Characters (8 benchmarks)
;;; ============================================================================

;; 4.1 string-capitalize on displaced/adjustable/symbol + :start/:end on simple-base-string
(let* ((raw (bstr16 "___hello world from come on lisp round sixteen benchmark___"))
       (disp (make-array 53 :element-type 'base-char :displaced-to raw :displaced-index-offset 3))
       (adj (make-array 53 :element-type 'base-char :adjustable t :fill-pointer 53 :initial-contents disp))
       (sbase (bstr16 "the quick brown fox jumps over the lazy dog and runs fast")))
  (row16 "str16/string-capitalize-disp-adj-sym-and-subrange" 1200
    (let ((c1 (string-capitalize disp))
          (c2 (string-capitalize adj))
          (c3 (string-capitalize 'hello-world-symbol-name))
          (c4 (string-capitalize sbase :start 4 :end 44)))
      (logand #xffffff (+ (char-code (char c1 (logand s 31)))
                          (char-code (char c2 (logand s 31)))
                          (char-code (char c3 0))
                          (char-code (char c4 4)))))))

;; 4.2 string-upcase/downcase on displaced/fp wide strings & :start/:end on base-string
(let* ((wraw (wstr16 "___Hello World From Come On Lisp Round Sixteen Benchmark String___"))
       (wdisp (make-array 60 :element-type 'character :displaced-to wraw :displaced-index-offset 3))
       (wfp (make-array 60 :element-type 'character :adjustable t :fill-pointer 60 :initial-contents wdisp))
       (bstr (bstr16 "the quick brown fox jumps over the lazy dog and runs fast today!")))
  (row16 "str16/string-up-down-disp-fp-wide-and-subrange" 1200
    (let ((u1 (string-upcase wdisp))
          (d1 (string-downcase wfp))
          (u2 (string-upcase bstr :start 8 :end 48))
          (d2 (string-downcase bstr :start 8 :end 48)))
      (logand #xffffff (+ (char-code (char u1 (logand s 31)))
                          (char-code (char d1 (logand s 31)))
                          (char-code (char u2 8))
                          (char-code (char d2 8)))))))

;; 4.3 string</string>/string<=/string>=/string/= on 16-32 char strings differing early (idx 0..3)
(let ((bs1 (vector (bstr16 "alpha-benchmark-01") (bstr16 "beta-benchmark-022")
                   (bstr16 "gamma-benchmark-03") (bstr16 "delta-benchmark-04")))
      (bs2 (vector (bstr16 "alxha-benchmark-01") (bstr16 "bfta-benchmark-022")
                   (bstr16 "zamma-benchmark-03") (bstr16 "delua-benchmark-04")))
      (ws1 (vector (wstr16 "alpha-wide-string-1") (wstr16 "beta-wide-string-22")))
      (ws2 (vector (wstr16 "alxha-wide-string-1") (wstr16 "zeta-wide-string-22"))))
  (row16 "str16/string-order-early-mismatch-16-32-chars" 2500
    (let ((acc 0))
      (dotimes (i 4)
        (let ((a (svref bs1 i)) (b (svref bs2 i)))
          (when (string< a b) (incf acc 1))
          (when (string> b a) (incf acc 2))
          (when (string<= a b) (incf acc 4))
          (when (string>= b a) (incf acc 8))
          (let ((d (string/= a b))) (when d (incf acc d)))))
      (dotimes (i 2)
        (when (string< (svref ws1 i) (svref ws2 i)) (incf acc 16)))
      (logand #xffffff (+ acc s)))))

;; 4.4 Case-insensitive ordering (string-lessp/greaterp/not-equal) on Latin-1 & Greek/Cyrillic wide strings
(let* ((e-lo (code-char #xe9)) (e-hi (code-char #xc9))
       (l1 (concatenate 'string (string e-lo) "lpha-beta-gamma-delta-epsilon-zeta-eta-theta-iota-kappa-a"))
       (l2 (concatenate 'string (string e-hi) "LPHA-BETA-GAMMA-DELTA-EPSILON-ZETA-ETA-THETA-IOTA-KAPPA-Z"))
       (g1 (make-string 48 :element-type 'character))
       (g2 (make-string 48 :element-type 'character)))
  (dotimes (i 47)
    (setf (char g1 i) (code-char (+ #x03b1 (mod i 16)))
          (char g2 i) (code-char (+ #x0391 (mod i 16)))))
  (setf (char g1 47) (code-char #x03b1)
        (char g2 47) (code-char #x03b2))
  (row16 "str16/string-ci-order-latin1-and-greek-wide" 1500
    (let ((acc 0))
      (when (string-lessp l1 l2) (incf acc 1))
      (when (string-greaterp l2 l1) (incf acc 2))
      (when (string-not-greaterp l1 l2) (incf acc 4))
      (when (string-not-lessp l2 l1) (incf acc 8))
      (let ((d1 (string-not-equal l1 l2))
            (d2 (string-lessp g1 g2))
            (d3 (string-not-equal g1 g2)))
        (logand #xffffff (+ acc (or d1 0) (or d2 0) (or d3 0) s))))))

;; 4.5 Short subrange (6-14 chars) string=/string-equal + short-literal against sym/wide/disp
(let* ((buf1 (bstr16 "Header: Content-Type: application/json; Accept-Encoding: gzip"))
       (buf2 (bstr16 "header: content-type: APPLICATION/JSON; accept-encoding: GZIP"))
       (wlit (wstr16 "alpha-beta"))
       (dlit (make-array 15 :element-type 'base-char :displaced-to buf1 :displaced-index-offset 40))
       (syms #(get content-type post accept)))
  (row16 "str16/short-subrange-and-literal-sym-wide-disp-eq" 3000
    (let ((acc 0))
      (when (string= buf1 buf1 :start1 8 :end1 20 :start2 8 :end2 20) (incf acc 1))
      (when (string-equal buf1 buf2 :start1 8 :end1 20 :start2 8 :end2 20) (incf acc 2))
      (when (string-equal buf1 buf2 :start1 22 :end1 34 :start2 22 :end2 34) (incf acc 4))
      (when (string= (svref syms 0) "GET") (incf acc 8))
      (when (string-equal (svref syms 1) "content-type") (incf acc 16))
      (when (string= wlit "alpha-beta") (incf acc 32))
      (when (string-equal dlit "accept-encoding") (incf acc 64))
      (logand #xffffff (+ acc s)))))

;; 4.6 make-string runtime :initial-element (wide character sizes 16 & 48) + (string ch/sym/disp)
(let* ((pool (bstr16 "___hello___"))
       (disp (make-array 5 :element-type 'base-char :displaced-to pool :displaced-index-offset 3))
       (fn-str #'string))
  (row16 "str16/make-string-runtime-ie-wide-and-string-coercion" 2000
    (let* ((ch (code-char (+ 65 (logand s 15))))
           (s1 (make-string 16 :initial-element ch))
           (s2 (make-string 48 :initial-element ch))
           (s3 (string ch))
           (s4 (funcall fn-str 'alpha))
           (s5 (funcall fn-str disp)))
      (logand #xffffff (+ (char-code (char s1 15)) (char-code (char s2 47))
                          (char-code (char s3 0)) (length s4) (length s5))))))

;; 4.7 HOF 2-arg char-not-equal/char-greaterp/char-not-lessp + char/= & char-not-equal with #\~ + HOF Latin-1/Greek preds
(let ((f-ne #'char-not-equal) (f-gt #'char-greaterp) (f-nl #'char-not-lessp)
      (f-ng #'char-not-greaterp) (f-up #'char-upcase) (f-dn #'char-downcase)
      (f-al #'alpha-char-p) (f-an #'alphanumericp)
      (tlist1 '(#\a #\b #\c #\d #\~))
      (tlist2 '(#\a #\B #\c #\D #\~))
      (mix (wstr16 (concatenate 'string "Ab1" (string (code-char #xe9)) (string (code-char #x03b1))))))
  (row16 "str16/ho-char-ci-cmp-tilde-and-latin1-preds" 2000
    (let ((acc 0))
      (when (funcall f-ne #\a #\B) (incf acc 1))
      (when (funcall f-gt #\z #\A) (incf acc 2))
      (when (funcall f-nl #\M #\m) (incf acc 4))
      (when (funcall f-ng #\a #\Z) (incf acc 8))
      (when (apply #'char/= tlist1) (incf acc 16))
      (when (apply #'char-not-equal tlist2) (incf acc 32))
      (dotimes (i 5)
        (let ((ch (char mix i)))
          (incf acc (char-code (funcall f-up ch)))
          (incf acc (char-code (funcall f-dn ch)))
          (when (funcall f-al ch) (incf acc 1))
          (when (funcall f-an ch) (incf acc 2))))
      (logand #xffffff (+ acc s)))))

;; 4.8 parse-integer :junk-allowed t on wide hex/no-digits & base :start > 0
(let ((whex (wstr16 "   1a2b3c4d5e6f78xyz"))
      (wjnk (wstr16 "   xyz"))
      (lline (bstr16 "HEADER: 1a2b3c4d5e6f78;rest")))
  (row16 "str16/parse-integer-junk-wide-hex-nodigits-and-start" 2500
    (multiple-value-bind (v1 p1) (parse-integer whex :radix 16 :junk-allowed t)
      (multiple-value-bind (v2 p2) (parse-integer wjnk :junk-allowed t)
        (multiple-value-bind (v3 p3) (parse-integer lline :start 8 :end 26 :radix 16 :junk-allowed t)
          (logand #xffffff (+ (fold16 v1) p1 (or v2 0) p2 (fold16 v3) p3 s)))))))

;;; ============================================================================
;;; 5. NUM16 — Numerics, Ratios, Complex & Bignums (8 benchmarks)
;;; ============================================================================

;; 5.1 logtest on 128-bit and 256-bit bignums (hit & miss)
(let ((ba (vector (+ (ash #x123456789abcdef0 64) #x0102030405060708)
                  (+ (ash #x123456789abcdef1 64) #x0102030405060709)
                  (+ (ash #x123456789abcdef2 64) #x010203040506070a)
                  (+ (ash #x123456789abcdef3 64) #x010203040506070b)))
      (bb (vector (ash 1 64) (ash 1 60) (ash 1 65) (ash 1 59)))
      (b2a (vector (+ (ash 1 200) (ash #xabcdef 120) 15)
                   (+ (ash 1 200) (ash #xabcdef 120) 31)
                   (+ (ash 1 200) (ash #xabcdef 120) 63)
                   (+ (ash 1 200) (ash #xabcdef 120) 127)))
      (b2b (vector (ash 1 200) (ash 1 180) (ash 1 120) (ash 1 181))))
  (row16 "num16/logtest-bignum-128-256" 4000
    (let ((i (logand s 3)) (acc 0))
      (when (logtest (svref ba i) (svref bb 0)) (incf acc 1))
      (when (logtest (svref ba i) (svref bb 1)) (incf acc 2))
      (when (logtest (svref b2a i) (svref b2b 0)) (incf acc 4))
      (when (logtest (svref b2a i) (svref b2b 1)) (incf acc 8))
      (logand #xffffff (+ acc s)))))

;; 5.2 3-arg mixed-type comparisons (< 0 x 10.0d0), (<= -1.0f0 x 10), (= 1 y 1.0d0), (/= fx df sf)
(let ((dfs (vector 0.5d0 1.5d0 2.5d0 3.5d0))
      (sfs (vector 0.5f0 1.5f0 2.5f0 3.5f0))
      (fxs (vector 1 2 3 4))
      (fx2s (vector 10 11 12 13)))
  (row16 "num16/3arg-mixed-type-comparisons" 6000
    (let* ((i (logand s 3))
           (acc 0)
           (df (svref dfs i))
           (sf (svref sfs i))
           (fx (svref fxs i))
           (fx2 (svref fx2s i)))
      (when (< 0 df 10.0d0) (incf acc 1))
      (when (<= -1.0f0 sf 10) (incf acc 2))
      (when (< 0 df fx2) (incf acc 4))
      (when (= fx (float fx 1.0d0) (float fx 1.0f0)) (incf acc 8))
      (when (/= fx df sf) (incf acc 16))
      (when (> fx2 df 0) (incf acc 32))
      (logand #xffffff (+ acc s)))))

;; 5.3 Float vs bignum-component ratio & 56-bit fixnum comparisons
(let ((brs (vector (/ (1+ (ash 1 65)) (ash 1 66))
                   (/ (1- (ash 1 65)) (ash 1 66))
                   (/ (+ 3 (ash 1 65)) (ash 1 66))
                   (/ (- (ash 1 65) 3) (ash 1 66))))
      (fls (vector 0.5d0 0.5d0 0.5f0 0.5f0))
      (f56s (vector (float (ash 1 56) 1.0d0) (float (ash 1 55) 1.0d0)
                    (float (ash 1 56) 1.0d0) (float (ash 1 55) 1.0d0)))
      (i56s (vector (1+ (ash 1 56)) (1+ (ash 1 55))
                    (1- (ash 1 56)) (1- (ash 1 55)))))
  (row16 "num16/float-vs-bignum-ratio-and-56bit-fixnum-cmp" 1500
    (let* ((i (logand s 3))
           (acc 0)
           (r1 (svref brs i))
           (r2 (svref brs (logand (+ i 1) 3)))
           (f0 (svref fls i))
           (f56 (svref f56s i))
           (i56 (svref i56s i)))
      (when (< f0 r1) (incf acc 1))
      (when (> f0 r2) (incf acc 2))
      (when (<= 0.5f0 r1) (incf acc 4))
      (when (< f56 i56) (incf acc 8))
      (when (= f56 i56) (incf acc 16))
      (logand #xffffff (+ acc s)))))

;; 5.4 2-arg = and /= on complex (c128, c64, complex-rational) vs complex & real
(let ((cs (vector #C(1.5d0 2.25d0) #C(1.5d0 -2.25d0) #C(2.5d0 2.25d0) #C(1.5d0 0.0d0)))
      (fs (vector #C(1.5f0 2.25f0) #C(1.5f0 0.0f0) #C(2.5f0 2.25f0) #C(1.5f0 -2.25f0)))
      (rs (vector #C(3/5 4/5) #C(3/5 0) #C(4/5 3/5) #C(3/5 -4/5)))
      (reals (vector 1.5f0 3/5 2.5d0 1.5d0)))
  (row16 "num16/complex-eq-neq-c128-c64-rational" 4000
    (let* ((i (logand s 3))
           (j (logand (+ s 1) 3))
           (acc 0)
           (c1 (svref cs i)) (c2 (svref cs j))
           (f1 (svref fs i)) (f2 (svref fs j))
           (r1 (svref rs i)) (r2 (svref rs j)))
      (when (= c1 c1) (incf acc 1))
      (when (/= c1 c2) (incf acc 2))
      (when (= f1 f2) (incf acc 4))
      (when (= f1 (svref reals 0)) (incf acc 8))
      (when (= r1 r1) (incf acc 16))
      (when (= r1 (svref reals 1)) (incf acc 32))
      (when (/= c1 r1) (incf acc 64))
      (logand #xffffff (+ acc s)))))

;; 5.5 Dynamic-limit random on fixnums + make-random-state copying
(let ((rs (make-random-state t))
      (lims #(64 100 1024 997 65536 100000)))
  (row16 "num16/dyn-fixnum-random-and-make-random-state" 1000
    (let ((acc 0))
      (dotimes (i 12)
        (let* ((lim (svref lims (mod i 6)))
               (r (random lim rs)))
          (when (and (>= r 0) (< r lim)) (incf acc 1))))
      (let ((cp (make-random-state rs)))
        (logand #xffffff (+ acc (if (random-state-p cp) 1 0) s))))))

;; 5.6 2-arg ceiling on bignums, const-divisor (ceiling/truncate fx 7), 1-arg large-float floor/ceiling/round
(let ((big1 (+ (ash 1 70) #x123456789))
      (big2 (+ (ash 1 65) #x55555)))
  (row16 "num16/bignum-ceiling-const-div-and-large-float-round" 1200
    (let ((fx (+ 1000 (* s 37))))
      (multiple-value-bind (q1 r1) (ceiling (+ big1 s) big2)
        (multiple-value-bind (q2 r2) (ceiling (+ big1 s) 17)
          (multiple-value-bind (q3 r3) (ceiling fx 7)
            (multiple-value-bind (q4 r4) (truncate fx 7)
              (let ((f1 (floor 1.5d20))
                    (f2 (ceiling -1.5d20))
                    (f3 (round 1.5d20)))
                (logand #xffffff (+ (fold16 q1) (fold16 r1) (fold16 q2) r2
                                    q3 r3 q4 r4 (fold16 f1) (fold16 f2) (fold16 f3)))))))))))

;; 5.7 rationalize on small/large floats + rational on single-float
(let ((sfs (vector 0.25f0 0.00390625f0 -0.0009765625f0 1.25f-10))
      (dfs (vector 1.0d20 -2.5d20)))
  (row16 "num16/rationalize-small-sfloat-large-dfloat-and-rational" 1500
    (let ((acc 0))
      (dotimes (i 4)
        (let* ((x (svref sfs i))
               (r1 (rationalize x))
               (r2 (rational x)))
          (setf acc (logand #xffffff (+ acc (fold16 (numerator r1)) (fold16 (denominator r1))
                                        (fold16 (numerator r2)) (fold16 (denominator r2)))))))
      (dotimes (i 2)
        (let ((r (rationalize (svref dfs i))))
          (setf acc (logand #xffffff (+ acc (fold16 (numerator r)) (fold16 (denominator r)))))))
      (logand #xffffff (+ acc s)))))

;; 5.8 exp on complex, cis on single-float/fixnum, and abs on (complex rational)
(row16 "num16/complex-exp-sfloat-cis-and-cpx-rational-abs" 1500
  (let* ((d (* 0.01d0 s))
         (f (* 0.01f0 s))
         (e1 (exp (complex (+ 0.5d0 d) 1.2d0)))
         (e2 (exp (complex (+ 0.5f0 f) 1.2f0)))
         (c1 (cis (+ 0.7f0 f)))
         (c2 (cis (+ 1 (logand s 3))))
         (a1 (abs (complex (+ 3 (logand s 7)) 4)))
         (a2 (abs (complex (/ (+ 3 (logand s 7)) 5) 4/5))))
    (logand #xffffff (+ (fdigest16 (realpart e1)) (fdigest16 (imagpart e2))
                        (fdigest16 (realpart c1)) (fdigest16 (imagpart c2))
                        (fdigest16 a1) (fdigest16 a2)))))

;;; ============================================================================
;;; 6. SEQ16 — Sequences (8 benchmarks)
;;; ============================================================================

;; 6.1 remove/delete/remove-if on displaced & adjustable (non-fp) typed vectors + list remove with keywords
(let* ((adj-f64 (make-array 128 :element-type 'double-float :adjustable t :initial-element 1.0d0))
       (bs32 (make-array 160 :element-type '(signed-byte 32) :initial-element 0))
       (ds32 (make-array 128 :element-type '(signed-byte 32) :displaced-to bs32 :displaced-index-offset 11))
       (bpool (make-string 160 :element-type 'base-char :initial-element #\b))
       (dbstr (make-array 128 :element-type 'base-char :displaced-to bpool :displaced-index-offset 7))
       (slst (loop for i below 96 collect (format nil "k~D" (mod i 12)))))
  (dotimes (i 128)
    (setf (aref adj-f64 i) (if (zerop (mod i 8)) 0.0d0 (float i 1.0d0))
          (aref ds32 i) i
          (char dbstr i) (if (zerop (mod i 6)) #\a #\b)))
  (row16 "seq16/remove-delete-disp-adj-typed-and-list-kw" 200
    (let ((r1 (remove 0.0d0 adj-f64))
          (r2 (remove-if #'evenp ds32))
          (r3 (delete #\a (copy-seq dbstr)))
          (r4 (remove "k5" slst :test #'equal :count 3 :from-end t)))
      (logand #xffffff (+ (length r1) (length r2) (length r3) (length r4) s)))))

;; 6.2 remove/delete on simple strings (#\e, :test #'char-equal) and f64/f32 with default eql
(let ((str (make-string 256 :element-type 'base-char))
      (f64 (make-array 256 :element-type 'double-float))
      (f32 (make-array 256 :element-type 'single-float)))
  (dotimes (i 256)
    (setf (char str i) (code-char (+ (if (evenp i) 97 65) (mod i 16)))
          (aref f64 i) (if (zerop (mod i 7)) 0.0d0 (float i 1.0d0))
          (aref f32 i) (if (zerop (mod i 7)) 0.0f0 (float i 1.0f0))))
  (row16 "seq16/remove-string-char-equal-and-f64-f32-eql" 250
    (let ((r1 (remove #\e str))
          (r2 (remove #\e str :test #'char-equal))
          (r3 (remove 0.0d0 f64))
          (r4 (remove 0.0f0 f32)))
      (logand #xffffff (+ (length r1) (length r2) (length r3) (length r4) s)))))

;; 6.3 mismatch :from-end t (:test #'char-equal & base+wide), :key #'car, and mixed list+u8
(let* ((s1 (bstr16 "alpha-beta-gamma-delta-epsilon-zeta-eta-theta-iota-kappa-lambda-mu"))
       (s2 (bstr16 "ALPHA-BETA-GAMMA-DELTA-EPSILON-ZETA-XTA-THETA-IOTA-KAPPA-LAMBDA-MU"))
       (ws (wstr16 "alpha-beta-gamma-delta-epsilon-zeta-xta-theta-iota-kappa-lambda-mu"))
       (p1 (make-array 96 :initial-contents (loop for i below 96 collect (cons i i))))
       (p2 (make-array 96 :initial-contents (loop for i below 96 collect (cons (if (= i 77) 999 i) (+ i 1)))))
       (u8 (make-array 96 :element-type '(unsigned-byte 8) :initial-contents (loop for i below 96 collect i)))
       (ls (loop for i below 96 collect (if (= i 81) 250 i))))
  (row16 "seq16/mismatch-from-end-ci-wide-key-and-mixed" 400
    (let ((m1 (mismatch s1 s2 :from-end t :test #'char-equal))
          (m2 (mismatch s1 ws :from-end t))
          (m3 (mismatch p1 p2 :key #'car))
          (m4 (mismatch ls u8)))
      (logand #xffffff (+ (or m1 0) (or m2 0) (or m3 0) (or m4 0) s)))))

;; 6.4 search :test #'equal, :key #'car, :test-not #'=, and :from-end t on lists
(let* ((vsv (make-array 128 :initial-contents (loop for i below 128 collect (format nil "s~D" (mod i 24)))))
       (psv #("s17" "s18" "s19"))
       (vp  (make-array 128 :initial-contents (loop for i below 128 collect (cons (mod i 30) i))))
       (pp  #((21 . 0) (22 . 0) (23 . 0)))
       (lst (loop for i below 128 collect (format nil "s~D" (mod i 24))))
       (pl  '("s17" "s18" "s19"))
       (u8  (make-array 128 :element-type '(unsigned-byte 8) :initial-contents (loop for i below 128 collect (mod i 5))))
       (pu8 (make-array 3 :element-type '(unsigned-byte 8) :initial-contents '(0 0 0))))
  (row16 "seq16/search-equal-key-test-not-and-list-from-end" 250
    (let ((r1 (search psv vsv :test #'equal))
          (r2 (search pp vp :key #'car))
          (r3 (search pl lst :test #'equal :from-end t))
          (r4 (search pu8 u8 :test-not #'=)))
      (logand #xffffff (+ (or r1 0) (or r2 0) (or r3 0) (or r4 0) s)))))

;; 6.5 replace overlapping backward shift on bit-vector & list + list -> typed vector
(let ((bv (make-array 512 :element-type 'bit :initial-element 0))
      (lst (loop for i below 64 collect i))
      (f64v (make-array 64 :element-type 'double-float :initial-element 0.0d0))
      (lf64 (loop for i below 64 collect (float i 1.0d0)))
      (s32v (make-array 64 :element-type '(signed-byte 32) :initial-element 0))
      (lint (loop for i below 64 collect (- i 32))))
  (dotimes (i 512) (setf (sbit bv i) (logand (logxor i (ash i -2)) 1)))
  (row16 "seq16/replace-overlap-bit-list-and-list-to-typed" 500
    (replace bv bv :start1 13 :start2 0)
    (let ((lcp (copy-list lst)))
      (replace lcp lcp :start1 8 :start2 0)
      (replace f64v lf64)
      (replace s32v lint)
      (logand #xffffff (+ (sbit bv (logand s 511)) (car (nthcdr 20 lcp))
                          (truncate (aref f64v (logand s 63))) (aref s32v (logand s 63)))))))

;; 6.6 count-if/count-if-not/position-if/find-if on lists with :from-end t / :end / :key
(let ((lst (loop for i below 128 collect i))
      (plst (loop for i below 128 collect (cons i (+ i 1)))))
  (row16 "seq16/count-position-find-if-list-from-end-key" 500
    (let ((c1 (count-if #'evenp lst :from-end t))
          (c2 (count-if-not #'oddp plst :start 10 :end 110 :key #'car))
          (p1 (position-if #'evenp lst :from-end t))
          (f1 (find-if #'plusp lst :from-end t :end 100)))
      (logand #xffffff (+ c1 c2 (or p1 0) (or f1 0) s)))))

;; 6.7 map-into 1-source (dyn fn, fill-pointer u8, list) & 0-source generator
(let ((sf64 (make-array 128 :element-type 'double-float :initial-element 1.5d0))
      (df64 (make-array 128 :element-type 'double-float :initial-element 0.0d0))
      (su8  (make-array 128 :element-type '(unsigned-byte 8) :initial-element 3))
      (fpu8 (make-array 128 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 128 :initial-element 0))
      (slst (loop for i below 64 collect i))
      (dlst (make-list 64 :initial-element 0))
      (du16 (make-array 64 :element-type '(unsigned-byte 16) :initial-element 0)))
  (row16 "seq16/map-into-1src-dyn-fp-list-and-0src" 400
    (let* ((dyn-fn (lambda (x) (+ (the double-float x) 0.5d0)))
           (ctr s)
           (gen (lambda () (incf ctr))))
      (map-into df64 dyn-fn sf64)
      (map-into fpu8 #'1+ su8)
      (map-into dlst #'1+ slst)
      (map-into du16 gen)
      (logand #xffffff (+ (truncate (aref df64 (logand s 127)))
                          (aref fpu8 (logand s 127))
                          (car dlst) (aref du16 63))))))

;; 6.8 concatenate 3+ seqs into u8/bit + copy-seq & 2-arg subseq on lists + dynamic make-sequence
(let ((u1 (make-array 32 :element-type '(unsigned-byte 8) :initial-element 1))
      (u2 (make-array 32 :element-type '(unsigned-byte 8) :initial-element 2))
      (lu (loop for i below 32 collect (logand i 255)))
      (b1 (make-array 32 :element-type 'bit :initial-element 1))
      (b2 (make-array 32 :element-type 'bit :initial-element 0))
      (b3 (make-array 32 :element-type 'bit :initial-element 1))
      (l64 (loop for i below 64 collect i))
      (dtypes (vector 'list '(vector (unsigned-byte 8)) '(vector double-float) 'bit-vector)))
  (row16 "seq16/concat-3seq-typed-copy-subseq-list-and-dyn-mkseq" 400
    (let ((c1 (concatenate '(vector (unsigned-byte 8)) u1 u2 lu))
          (c2 (concatenate 'bit-vector b1 b2 b3))
          (cp (copy-seq l64))
          (sb (subseq l64 16))
          (ms (make-sequence (svref dtypes (logand s 3)) 32
                             :initial-element (if (= (logand s 3) 2) 1.0d0 1))))
      (logand #xffffff (+ (aref c1 95) (bit c2 95) (car cp) (car sb) (length ms) s)))))

;;; ============================================================================
;;; 7. LIST16 — Lists, Trees & Set Operations (8 benchmarks)
;;; ============================================================================

(defstruct r16-rec (id 0 :type fixnum) (name "" :type simple-string))

;; 7.1 assoc/rassoc :test #'= on floats, :test #'equalp on structs, user :key, :test-not #'string=
(let* ((fa (loop for i below 64 collect (cons (float i 1.0d0) i)))
       (sa (loop for i below 32 collect (cons (make-r16-rec :id i :name (bstr16 (format nil "R~D" i))) i)))
       (sk (make-r16-rec :id 25 :name (bstr16 "r25")))
       (ra (loop for i below 48 collect (cons (make-r16-rec :id i :name (bstr16 "x")) i)))
       (sta (loop for i below 48 collect (cons i (if (= i 35) "bar" "foo")))))
  (row16 "list16/assoc-rassoc-float-eq-equalp-user-key-test-not" 400
    (let ((r1 (assoc (float (logand s 63) 1.0d0) fa :test #'=))
          (r2 (assoc sk sa :test #'equalp))
          (r3 (assoc (+ 10 (logand s 31)) ra :key #'r16-rec-id))
          (r4 (rassoc "foo" sta :test-not #'string=)))
      (logand #xffffff (+ (if r1 (cdr r1) 0) (if r2 (cdr r2) 0)
                          (if r3 (cdr r3) 0) (if r4 (car r4) 0))))))

;; 7.2 member :test-not #'eql/:test-not #'equal, :test #'equalp, :test #'= on floats, user :key
(let ((recs (loop for i below 48 collect (make-r16-rec :id (if (= i 33) 99 42) :name (bstr16 "x"))))
      (strs (loop for i below 48 collect (format nil "str-~D" i)))
      (flts (loop for i below 48 collect (float i 1.0d0)))
      (cns  (loop for i below 32 collect (if (= i 20) (list 3 4) (list 1 2)))))
  (row16 "list16/member-test-not-equalp-float-eq-and-user-key" 500
    (let ((r1 (member 42 recs :test-not #'eql :key #'r16-rec-id))
          (r2 (member "STR-37" strs :test #'equalp))
          (r3 (member (float (mod s 48) 1.0d0) flts :test #'=))
          (r4 (member '(1 2) cns :test-not #'equal)))
      (logand #xffffff (+ (if r1 (r16-rec-id (car r1)) 0)
                          (if r2 (length r2) 0)
                          (if r3 (length r3) 0)
                          (if r4 (caar r4) 0))))))

;; 7.3 union/nunion/intersection/set-difference with :test-not #'=/#'equalp & float #'=
(let ((n1 (loop for i below 24 collect i))
      (n2 (loop for i from 10 below 34 collect i))
      (s1 (loop for i below 20 collect (format nil "k~D" i)))
      (s2 (loop for i from 10 below 30 collect (format nil "K~D" i)))
      (f1 (loop for i below 32 collect (float i 1.0d0)))
      (f2 (loop for i from 16 below 48 collect (float i 1.0d0)))
      (st1 (loop for i below 15 collect (make-r16-rec :id i :name (bstr16 "a"))))
      (st2 (loop for i from 8 below 23 collect (make-r16-rec :id i :name (bstr16 "A")))))
  (row16 "list16/set-ops-test-not-and-float-struct-equalp" 200
    (let ((r1 (intersection n1 n2 :test-not #'=))
          (r2 (set-difference s1 s2 :test-not #'equalp))
          (r3 (nunion (copy-list f1) (copy-list f2) :test #'=))
          (r4 (union st1 st2 :test #'equalp)))
      (logand #xffffff (+ (length r1) (length r2) (length r3) (length r4) s)))))

;; 7.4 subsetp threshold boundary (n1=8, n2=64) with user :key, :test #'equalp, :test-not #'=
(let ((sm8  (loop for i below 8 collect (make-r16-rec :id (* i 7) :name (bstr16 "a"))))
      (bg64 (loop for i below 64 collect (make-r16-rec :id i :name (bstr16 "b"))))
      (e1   (loop for i below 40 collect (format nil "s~D" i)))
      (e2   (loop for i below 80 collect (format nil "S~D" i)))
      (m1   (loop for i below 20 collect i))
      (m2   (loop for i below 40 collect (+ i 50))))
  (row16 "list16/subsetp-boundary-8x64-equalp-and-test-not" 300
    (let ((acc 0))
      (when (subsetp sm8 bg64 :key #'r16-rec-id :test #'eql) (incf acc 1))
      (when (subsetp e1 e2 :test #'equalp) (incf acc 2))
      (when (subsetp m1 m2 :test-not #'=) (incf acc 4))
      (logand #xffffff (+ acc s)))))

;; 7.5 Long 2-arg & 3-arg append/nconc + acons + revappend
(let ((l128 (loop for i below 128 collect i))
      (l32a (loop for i below 32 collect i))
      (l32b (loop for i below 32 collect (+ i 32)))
      (l32c (loop for i below 32 collect (+ i 64)))
      (l64  (loop for i below 64 collect i)))
  (row16 "list16/append-nconc-2-3arg-acons-and-revappend" 500
    (let* ((a2 (append l128 l32a))
           (a3 (append l32a l32b l32c))
           (nc (nconc (copy-list l32a) (copy-list l32b) (copy-list l32c)))
           (al (acons :k s (acons :m 2 nil)))
           (rv (revappend l64 l32a)))
      (logand #xffffff (+ (car a2) (car a3) (car nc) (cdar al) (car rv) (length a3))))))

;; 7.6 subst/nsubst :test #'equalp on mixed trees + subst-if :key #'car
(let ((tr1 (loop for i below 32 collect (list "hello" i (list "HELLO" (1+ i)))))
      (tr2 (loop for i below 32 collect (list 1.0d0 2.0d0 (list 1 3.0d0))))
      (tr3 (loop for i below 32 collect (list (cons i (+ i 1)) (cons (+ i 2) (+ i 3))))))
  (row16 "list16/subst-nsubst-equalp-and-subst-if-key" 250
    (let ((r1 (subst :x "Hello" tr1 :test #'equalp))
          (r2 (nsubst 0 1.0d0 (copy-tree tr2) :test #'equalp))
          (r3 (subst-if 0 #'evenp tr3 :key (lambda (x) (if (consp x) (if (integerp (car x)) (car x) 1) 1)))))
      (logand #xffffff (+ (length r1) (length r2) (length r3) s)))))

;; 7.7 adjoin/pushnew with user :key, :test #'equalp, and :test-not #'equal
(let ((recs (loop for i below 25 collect (make-r16-rec :id i :name (bstr16 "x"))))
      (hit  (make-r16-rec :id 18 :name (bstr16 "h")))
      (miss (make-r16-rec :id 99 :name (bstr16 "m")))
      (slst (loop for i below 25 collect (format nil "item-~D" i)))
      (clst (loop for i below 20 collect (list 1 2))))
  (row16 "list16/adjoin-pushnew-user-key-equalp-test-not" 600
    (let ((a1 (adjoin hit recs :key #'r16-rec-id))
          (a2 (adjoin miss recs :key #'r16-rec-id))
          (a3 (adjoin "ITEM-18" slst :test #'equalp))
          (acc clst))
      (pushnew '(1 2) acc :test-not #'equal)
      (logand #xffffff (+ (length a1) (length a2) (length a3) (length acc) s)))))

;; 7.8 6-list mapl/mapcon + (setf nth) + large-n nthcdr
(let ((l1 (loop for i below 40 collect i))
      (l2 (loop for i below 40 collect (+ i 1)))
      (l3 (loop for i below 40 collect (+ i 2)))
      (l4 (loop for i below 40 collect (+ i 3)))
      (l5 (loop for i below 40 collect (+ i 4)))
      (l6 (loop for i below 40 collect (+ i 5)))
      (mut (loop for i below 64 collect i)))
  (row16 "list16/mapl-mapcon-6lists-setf-nth-and-nthcdr" 350
    (let ((acc 0)
          (fn3 (lambda (a b c) (when (evenp (car a)) (list (+ (car a) (car b) (car c)))))))
      (mapl (lambda (a b c d e f)
              (incf acc (+ (car a) (car b) (car c) (car d) (car e) (car f))))
            l1 l2 l3 l4 l5 l6)
      (let ((mc (mapcon fn3 l1 l2 l3)))
        (setf (nth 40 mut) (+ s 1))
        (let ((tl (nthcdr 50 mut)))
          (logand #xffffff (+ acc (length mc) (nth 40 mut) (car tl))))))))

;;; ============================================================================
;;; 8. CLOS16 — CLOS, MOP, Conditions, Types & Coerce (7 benchmarks)
;;; ============================================================================

(defclass r16-widget ()
  ((x :initarg :x :initform 1 :accessor r16-wx)
   (tag :initform (list 1 2) :reader r16-wtag)
   (shared :allocation :class :initarg :shared :initform 10 :accessor r16-wsh))
  (:default-initargs :x 7))

(defmethod initialize-instance :after ((w r16-widget) &key)
  (incf (r16-wx w)))

(defclass r16-alloc-c ()
  ((x :initarg :x :accessor r16-ax)
   (y :initarg :y :accessor r16-ay)
   (u :accessor r16-au)))

(defmethod slot-unbound (cls (obj r16-alloc-c) (slot (eql 'u)))
  (declare (ignore cls obj slot))
  99)

(defclass r16-h0 () ())
(defclass r16-h1 (r16-h0) ())
(defclass r16-h2 (r16-h1) ())
(defclass r16-h3 (r16-h2) ())
(defclass r16-h4 (r16-h3) ())

(defstruct r16-s0 (a 0))
(defstruct (r16-s1 (:include r16-s0)) (b 1))
(defstruct (r16-s2 (:include r16-s1)) (c 2))
(defstruct (r16-s3 (:include r16-s2)) (d 3))
(defstruct (r16-s4 (:include r16-s3)) (e 4))

(defgeneric r16-apo-gf (a b) (:argument-precedence-order b a))
(defmethod r16-apo-gf ((a r16-h0) (b r16-h2)) 10)
(defmethod r16-apo-gf ((a r16-h2) (b r16-h0)) 20)

(defgeneric r16-msl-sum (x) (:method-combination + :most-specific-last))
(defmethod r16-msl-sum + ((x r16-h0)) 1)
(defmethod r16-msl-sum + ((x r16-h1)) 2)
(defmethod r16-msl-sum + ((x r16-h2)) 4)

(defgeneric r16-msl-list (x) (:method-combination list :most-specific-last))
(defmethod r16-msl-list list ((x r16-h0)) 1)
(defmethod r16-msl-list list ((x r16-h1)) 2)
(defmethod r16-msl-list list ((x r16-h2)) 3)

(defgeneric r16-cnm3 (a b c))
(defmethod r16-cnm3 ((a r16-h0) (b r16-h0) (c integer)) (+ c 1))
(defmethod r16-cnm3 ((a r16-h1) (b r16-h1) (c integer))
  (if (next-method-p) (+ 10 (call-next-method a b (+ c 1))) c))
(defmethod r16-cnm3 ((a r16-h2) (b r16-h2) (c integer))
  (if (next-method-p) (+ 100 (call-next-method)) c))

(define-condition r16-err (error) ((code :initarg :code :reader r16-err-code)))

;; 8.1 make-instance with :default-initargs, non-literal :initform, :after, :allow-other-keys & dynamic class
(let ((cls (find-class 'r16-widget)))
  (row16 "clos16/make-instance-default-nonlit-after-allow-keys" 500
    (let ((w1 (make-instance 'r16-widget :x s :extra 1 :allow-other-keys t))
          (w2 (make-instance cls :shared 10)))
      (logand #xffffff (+ (r16-wx w1) (car (r16-wtag w1)) (r16-wx w2) (r16-wsh w2))))))

;; 8.2 allocate-instance + shared-initialize + slot-unbound protocol
(let ((cls (find-class 'r16-alloc-c)))
  (row16 "clos16/allocate-shared-initialize-and-slot-unbound" 600
    (let ((o (allocate-instance cls)))
      (shared-initialize o t :x s :y (+ s 1))
      (shared-initialize o '(x) :x (+ s 5))
      (logand #xffffff (+ (r16-ax o) (r16-ay o) (r16-au o))))))

;; 8.3 :argument-precedence-order + :most-specific-last (+, list) + 3-arg call-next-method/next-method-p
(let ((o2 (make-instance 'r16-h2)))
  (row16 "clos16/apo-most-specific-last-and-3arg-cnm" 1200
    (let ((r1 (r16-apo-gf o2 o2))
          (r2 (r16-msl-sum o2))
          (r3 (r16-msl-list o2))
          (r4 (r16-cnm3 o2 o2 s)))
      (logand #xffffff (+ r1 r2 (car r3) (length r3) r4)))))

;; 8.4 subtypep on freshly consed float/real intervals, (complex ...), and bignum (integer ...) bounds
(let ((b1 (ash 1 70)) (b2 (ash 1 72)))
  (row16 "clos16/subtypep-dyn-float-complex-and-bignum-intervals" 600
    (let ((acc 0))
      (when (subtypep (list 'double-float 0.0d0 1.0d0) (list 'real -1.0d0 2.0d0)) (incf acc 1))
      (when (subtypep (list 'single-float '(0.0f0) 1.0f0) '(float * 2.0f0)) (incf acc 2))
      (when (subtypep (list 'complex 'double-float) '(complex real)) (incf acc 4))
      (when (subtypep (list 'integer 0 b1) (list 'integer -1 b2)) (incf acc 8))
      (logand #xffffff (+ acc s)))))

;; 8.5 dynamic typep on compound cons/and/or/member, 65-bit signed/unsigned-byte, 5-level struct & CLOS
(let ((specs (vector '(cons (and integer (mod 100)) (or symbol string))
                     '(member :a :b :c :d :e :f)
                     '(signed-byte 64)
                     '(unsigned-byte 64)
                     'r16-s0
                     'r16-h0))
      (cval (cons 42 "ok"))
      (b65 (ash 1 65))
      (st4 (make-r16-s4))
      (cl4 (make-instance 'r16-h4)))
  (row16 "clos16/dyn-typep-cons-member-65bit-and-5level-hier" 1500
    (let ((acc 0))
      (when (typep cval (svref specs 0)) (incf acc 1))
      (when (typep :e (svref specs 1)) (incf acc 2))
      (unless (typep b65 (svref specs 2)) (incf acc 4))
      (unless (typep b65 (svref specs 3)) (incf acc 8))
      (when (typep st4 (svref specs 4)) (incf acc 16))
      (when (typep cl4 (svref specs 5)) (incf acc 32))
      (logand #xffffff (+ acc s)))))

;; 8.6 coerce to s8/s16/u64/c128 vectors, 'character, 'function + class-of & dynamic find-class
(let ((ls8  (loop for i below 32 collect (- i 16)))
      (sv16 (make-array 32 :initial-contents (loop for i below 32 collect (* i 10))))
      (sv64 (make-array 32 :initial-contents (loop for i below 32 collect (+ #x100000000 i))))
      (svc  (make-array 16 :initial-contents (loop for i below 16 collect (complex (float i 1.0d0) -0.5d0))))
      (objs (vector (lambda (x) (+ x s)) #'r16-apo-gf (make-instance 'r16-h2)
                    (make-r16-s4) (make-string-output-stream) #P"/tmp/a.lisp"))
      (cnames #(r16-h0 r16-h2 r16-widget integer)))
  (row16 "clos16/coerce-s8-s16-u64-c128-and-class-of-find-class" 350
    (let ((v1 (coerce ls8 '(vector (signed-byte 8))))
          (v2 (coerce sv16 '(vector (signed-byte 16))))
          (v3 (coerce sv64 '(vector (unsigned-byte 64))))
          (v4 (coerce svc '(vector (complex double-float))))
          (ch (coerce "a" 'character))
          (fn (coerce 'car 'function))
          (acc 0))
      (dotimes (i 6) (when (class-of (svref objs i)) (incf acc 1)))
      (dotimes (i 4) (when (find-class (svref cnames i)) (incf acc 2)))
      (logand #xffffff (+ acc (aref v1 31) (aref v2 31) (logand (aref v3 31) #xff)
                          (truncate (realpart (aref v4 15))) (char-code ch) (if fn 1 0) s)))))

;; 8.7 ignore-errors signaling + find-restart on restart object + restart-case :test/:interactive + invoke-restart-interactively
(row16 "clos16/ignore-errors-signal-and-restart-interactive" 400
  (multiple-value-bind (v err) (ignore-errors (error 'r16-err :code s))
    (declare (ignore v))
    (let ((r (restart-case
                 (let* ((c (make-condition 'r16-err :code s))
                        (rst (find-restart 'r16-use c)))
                   (if (and rst (find-restart rst c))
                       (invoke-restart-interactively rst)
                       0))
               (r16-use (val)
                 :test (lambda (c) (or (null c) (typep c 'r16-err)))
                 :interactive (lambda () (list (+ s 42)))
                 val))))
      (logand #xffffff (+ (if err (r16-err-code err) 0) r)))))

;;; ============================================================================
;;; 9. HASH16 — Hash Tables, Symbols & Packages (8 benchmarks)
;;; ============================================================================

(defstruct r16-hkey (tag "" :type simple-string) (vec nil) (n 0 :type fixnum))

;; 9.1 eql HT (default) with SYMBOL, CHARACTER, and BIGNUM (setf gethash) + remhash
(let ((ht (make-hash-table))
      (syms (make-array 64))
      (chrs (make-array 32))
      (bigs (make-array 32)))
  (dotimes (i 64)
    (let ((sy (intern (format nil "R16-EQL-SYM-~D" i))))
      (setf (svref syms i) sy (gethash sy ht) i)))
  (dotimes (i 32)
    (let ((ch (code-char (+ 65 i)))
          (bg (+ (ash (+ 10 i) 70) i)))
      (setf (svref chrs i) ch (gethash ch ht) (+ i 100)
            (svref bigs i) bg (gethash bg ht) (+ i 200))))
  (row16 "hash16/eql-ht-symbol-char-and-bignum-setf-remhash" 250
    (let ((acc 0))
      (dotimes (i 64)
        (let ((sy (svref syms i)))
          (incf acc (the fixnum (gethash sy ht 0)))
          (setf (gethash sy ht) (+ i s))))
      (dotimes (i 32)
        (let ((ch (svref chrs i)) (bg (svref bigs i)))
          (incf acc (the fixnum (gethash ch ht 0)))
          (setf (gethash bg ht) (+ i s))
          (incf acc (the fixnum (gethash bg ht 0)))))
      (let ((k0 (svref syms (logand s 63))))
        (remhash k0 ht)
        (setf (gethash k0 ht) s))
      (logand #xffffff acc))))

;; 9.2 equalp HT remhash on fixnum/float/wide/displaced strings + wide/displaced string lookup
(let* ((ht (make-hash-table :test 'equalp))
       (wkeys (make-array 32))
       (dkeys (make-array 32))
       (pool (bstr16 "___AlphaBetaGammaDeltaEpsilonZetaEtaThetaIotaKappaLambdaMu___")))
  (dotimes (i 32)
    (let ((wk (wstr16 (concatenate 'string (string (code-char #x03b1)) (format nil "-key-~D" i))))
          (dk (make-array 12 :element-type 'base-char :displaced-to pool :displaced-index-offset (+ 3 (mod i 24)))))
      (setf (svref wkeys i) wk (svref dkeys i) dk
            (gethash wk ht) i
            (gethash dk ht) (+ i 50)
            (gethash (+ i 1000) ht) i
            (gethash (+ (float i 1.0d0) 0.5d0) ht) i)))
  (row16 "hash16/equalp-ht-remhash-and-wide-disp-strings" 250
    (let ((acc 0))
      (dotimes (i 32)
        (incf acc (the fixnum (gethash (svref wkeys i) ht 0)))
        (incf acc (the fixnum (gethash (svref dkeys i) ht 0))))
      (let* ((k (logand s 31))
             (wk (svref wkeys k))
             (fx (+ k 1000))
             (fl (+ (float k 1.0d0) 0.5d0)))
        (remhash wk ht) (setf (gethash wk ht) k)
        (remhash fx ht) (setf (gethash fx ht) k)
        (remhash fl ht) (setf (gethash fl ht) k))
      (logand #xffffff (+ acc s)))))

;; 9.3 eql HT with signed single-float keys (+x vs -x collision stress)
(let ((ht (make-hash-table :test 'eql))
      (keys (make-array 256)))
  (dotimes (i 128)
    (let ((p (float (1+ i) 1.0f0))
          (m (- (float (1+ i) 1.0f0))))
      (setf (svref keys (* i 2)) p (gethash p ht) (1+ i)
            (svref keys (1+ (* i 2))) m (gethash m ht) (+ i 200))))
  (row16 "hash16/eql-ht-signed-sfloat-neg-collision" 250
    (let ((acc 0))
      (dotimes (i 256 acc)
        (incf acc (the fixnum (gethash (svref keys i) ht 0)))))))

;; 9.4 Hash-table growth from default size to 256 with :rehash-size/:rehash-threshold
(let ((syms (make-array 256))
      (strs (make-array 256)))
  (dotimes (i 256)
    (setf (svref syms i) (intern (format nil "R16-GROW-~D" i))
          (svref strs i) (bstr16 (format nil "grow-str-~D" i))))
  (row16 "hash16/ht-growth-default-to-256-rehash-kw" 80
    (let ((h1 (make-hash-table :test 'eq :rehash-size 2.0 :rehash-threshold 0.75))
          (h2 (make-hash-table :test 'equal :rehash-size 2.0 :rehash-threshold 0.75)))
      (dotimes (i 256)
        (setf (gethash (svref syms i) h1) i
              (gethash (svref strs i) h2) i))
      (logand #xffffff (+ (gethash (svref syms (logand s 255)) h1)
                          (gethash (svref strs (logand s 255)) h2)
                          (hash-table-count h1) (hash-table-count h2))))))

;; 9.5 Tombstone accumulation in eq/eql/equal HTs (remhash + miss-lookup + sliding re-insert)
(let ((h-eq (make-hash-table :test 'eq :size 256))
      (h-eql (make-hash-table :test 'eql :size 256))
      (h-eqls (make-hash-table :test 'equal :size 256))
      (syms (make-array 256))
      (strs (make-array 256)))
  (dotimes (i 256)
    (let ((sy (intern (format nil "R16-TOMB-~D" i)))
          (st (bstr16 (format nil "tomb-key-~D" i))))
      (setf (svref syms i) sy (svref strs i) st
            (gethash sy h-eq) i (gethash i h-eql) i (gethash st h-eqls) i)))
  (dotimes (i 180)
    (remhash (svref syms i) h-eq)
    (remhash i h-eql)
    (remhash (svref strs i) h-eqls))
  (row16 "hash16/ht-tombstone-miss-and-sliding-reinsert" 120
    (let ((acc 0))
      (dotimes (i 128)
        (incf acc (the fixnum (gethash (svref syms i) h-eq 1)))
        (incf acc (the fixnum (gethash i h-eql 1)))
        (incf acc (the fixnum (gethash (svref strs i) h-eqls 1))))
      (let ((k (logand s 127)))
        (setf (gethash (svref syms k) h-eq) k
              (gethash k h-eql) k
              (gethash (svref strs k) h-eqls) k)
        (remhash (svref syms k) h-eq)
        (remhash k h-eql)
        (remhash (svref strs k) h-eqls))
      (logand #xffffff (+ acc s)))))

;; 9.6 sxhash on displaced base/wide strings, vectors, chars, and 20-element lists
(let* ((bpool (bstr16 "___displaced-base-string-for-sxhash___"))
       (db (make-array 24 :element-type 'base-char :displaced-to bpool :displaced-index-offset 3))
       (wpool (wstr16 "___displaced-wide-string-for-sxhash___"))
       (dw (make-array 24 :element-type 'character :displaced-to wpool :displaced-index-offset 3))
       (ws (wstr16 "wide-string-sxhash-key"))
       (sv #(1 2 3 4 5))
       (u8 (make-array 16 :element-type '(unsigned-byte 8) :initial-element 7))
       (l20 (loop for i below 20 collect i))
       (items (vector db dw ws #\Z sv u8 l20 db)))
  (row16 "hash16/sxhash-disp-strings-vecs-chars-and-long-list" 2000
    (let ((h 0))
      (dotimes (i 7)
        (setf h (logxor h (sxhash (svref items (logand (+ i s) 7))))))
      (setf *adv-sink* h)
      (logand #xffffff (+ 127 s)))))

;; 9.7 find-package alternating 4+ names/nicknames + package-* designators + rename-package
(let* ((tp (or (find-package "R16-FIND-TMP") (make-package "R16-FIND-TMP" :use nil :nicknames '("R16-FT"))))
       (names (vector "CL" :keyword "CL-USER" "R16-FIND-TMP" "R16-FT" "COMMON-LISP")))
  (row16 "hash16/find-package-alternating-and-rename-package" 1200
    (let ((acc 0))
      (dotimes (i 6)
        (let ((p (find-package (svref names i))))
          (when p (incf acc (length (package-name p))))))
      (when (member "CL" (package-nicknames "COMMON-LISP") :test #'string=) (incf acc 1))
      (when (member (find-package "CL") (package-use-list :cl-user)) (incf acc 2))
      (when (zerop (logand s 31))
        (rename-package tp "R16-FIND-TMP" '("R16-FT")))
      (logand #xffffff (+ acc s)))))

;; 9.8 equal HT with wide/displaced wide strings + equalp HT with structs containing strings & f64 vectors
(let* ((h-eq (make-hash-table :test 'equal))
       (h-ep (make-hash-table :test 'equalp))
       (wpool (wstr16 "____abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ____"))
       (wkeys (make-array 48))
       (skeys (make-array 48)))
  (dotimes (i 48)
    (let ((dw (make-array 16 :element-type 'character :displaced-to wpool :displaced-index-offset (+ 4 (mod i 40))))
          (st (make-r16-hkey :tag (bstr16 (format nil "Tag-~D" i))
                             :vec (make-array 4 :element-type 'double-float :initial-element (float i 1.0d0))
                             :n i)))
      (setf (svref wkeys i) dw (gethash dw h-eq) i
            (svref skeys i) st (gethash st h-ep) (+ i 100))))
  (row16 "hash16/equal-ht-disp-wide-and-equalp-ht-nested-struct" 200
    (let ((acc 0))
      (dotimes (i 48 acc)
        (incf acc (the fixnum (gethash (svref wkeys i) h-eq 0)))
        (incf acc (the fixnum (gethash (svref skeys i) h-ep 0)))))))

;;; ============================================================================
;;; 10. IO16 — Format, Printer, Reader, Streams & Pathnames (7 benchmarks)
;;; ============================================================================

(defclass r16-pr-obj () ((id :initarg :id :reader r16-pr-id)))
(defmethod print-object ((o r16-pr-obj) s)
  (print-unreadable-object (o s :type t :identity t)
    (format s "~D" (r16-pr-id o))))

;; 10.1 write-to-string with print-control keywords (:escape/:length/:level/:gensym/:base)
(let ((lst '(1 2 (3 4 (5 6)) 7 8 9))
      (gs (make-symbol "UNINTERNED")))
  (row16 "io16/write-to-string-print-control-keywords" 1500
    (let ((s1 (write-to-string "hello" :escape nil))
          (s2 (write-to-string lst :length 4 :level 2))
          (s3 (write-to-string gs :gensym nil))
          (s4 (write-to-string (+ 255 s) :base 16 :escape nil)))
      (logand #xffffff (+ (sdigest16 s1) (sdigest16 s2) (sdigest16 s3) (sdigest16 s4))))))

;; 10.2 format ~:{ sublists, ~@{, ~8,'0:X, ~:B, ~P/~:P/~:@P, ~@C, and formatter
(let ((pairs '((a 1) (b 2) (c 3) (d 4)))
      (fmt1 (formatter "~:{~A:~D ~}"))
      (fmt2 (formatter "~2$ ~@C")))
  (row16 "io16/format-sublist-radix-plural-char-and-formatter" 800
    (let ((s1 (format nil "~:{~A=~D; ~}" pairs))
          (s2 (format nil "~@{~A,~}" 'x 'y 'z 'w))
          (s3 (format nil "~8,'0:X ~:B" (+ #x1a2b s) (+ 170 s)))
          (s4 (format nil "~D item~:P, ~D tr~:@P, ~@C" (+ 1 (logand s 1)) (+ 1 (logand s 3)) #\Z))
          (s5 (with-output-to-string (o)
                (funcall fmt1 o pairs)
                (funcall fmt2 o (+ 12.5d0 (* 0.25d0 s)) #\a))))
      (logand #xffffff (+ (sdigest16 s1) (sdigest16 s2) (sdigest16 s3)
                          (sdigest16 s4) (sdigest16 s5))))))

;; 10.3 print-object + print-unreadable-object + *print-circle* t on shared cons/vector DAG
(let* ((objs (loop for i below 8 collect (make-instance 'r16-pr-obj :id i)))
       (sh1 (list 'shared 1 2))
       (sh2 (vector 'v sh1 sh1))
       (dag (list sh1 sh2 (cons sh1 sh2))))
  (row16 "io16/print-unreadable-object-and-print-circle-dag" 600
    (let ((su (with-output-to-string (o) (prin1 objs o)))
          (sc (let ((*print-circle* t)) (write-to-string dag))))
      (logand #xffffff (+ (if (and (> (length su) 20) (char= (char su 0) #\()) 1 0)
                          (sdigest16 sc) s)))))

;; 10.4 read-from-string (:start/:preserve-whitespace t) on escapes/#(...)/#*.../cl:car/|Esc| + read-delimited-list
(let ((buf "___\"a\\\"b\\\\c\" #(1 2 3 4) #*10110011 cl:car |Foo Bar|")
      (dstr "10 20 30 40 50)"))
  (row16 "io16/read-from-string-start-pw-and-delimited-list" 600
    (let ((pos 3) (acc 0))
      (dotimes (i 5)
        (multiple-value-bind (v next) (read-from-string buf nil nil :start pos :preserve-whitespace t)
          (setf pos next)
          (incf acc (cond ((stringp v) (length v))
                          ((vectorp v) (length v))
                          ((symbolp v) (length (symbol-name v)))
                          (t 0)))))
      (with-input-from-string (in dstr)
        (let ((dl (read-delimited-list #\) in)))
          (logand #xffffff (+ acc (length dl) (car dl) s)))))))

;; 10.5 read-char-no-hang / listen / write-char / write-line on compound streams
(defvar *r16-syn-in* nil)
(defvar *r16-syn-out* nil)
(let ((txt "abcdefghijklmnopqrstuvwxyz0123456789"))
  (row16 "io16/listen-rcnh-write-char-line-compound-streams" 500
    (let* ((tw (make-two-way-stream (make-string-input-stream txt) (make-string-output-stream)))
           (*r16-syn-in* (make-string-input-stream txt))
           (si (make-synonym-stream '*r16-syn-in*))
           (cat (make-concatenated-stream (make-string-input-stream "abcd")
                                          (make-string-input-stream "efgh")))
           (b1 (make-string-output-stream))
           (b2 (make-string-output-stream))
           (bc (make-broadcast-stream b1 b2))
           (*r16-syn-out* (make-string-output-stream))
           (so (make-synonym-stream '*r16-syn-out*))
           (acc 0))
      (dolist (st (list tw si cat))
        (dotimes (i 8)
          (when (listen st)
            (let ((ch (read-char-no-hang st nil nil)))
              (when ch
                (incf acc (char-code ch))
                (write-char ch bc))))))
      (write-line "done" bc)
      (write-line "done" so)
      (logand #xffffff (+ acc (length (get-output-stream-string b1))
                          (length (get-output-stream-string b2))
                          (length (get-output-stream-string *r16-syn-out*)) s)))))

;; 10.6 make-pathname :defaults + pathname-name/type on strings + namestring :up + equal/equalp pathnames
(let ((base #P"/usr/local/src/sample.lisp")
      (rel  (make-pathname :directory '(:relative :up "build" "out") :name "app" :type "fasl"))
      (p1   #P"/tmp/dir/file.txt")
      (p2   (make-pathname :directory '(:absolute "tmp" "dir") :name "file" :type "txt")))
  (row16 "io16/make-pathname-defaults-namestring-up-and-eq" 1500
    (let* ((mp (make-pathname :type "fasl" :defaults base))
           (pn (pathname-name "/usr/local/src/foo.lisp"))
           (pt (pathname-type "/usr/local/src/foo.lisp"))
           (ns (namestring rel))
           (ds (directory-namestring rel)))
      (logand #xffffff (+ (sdigest16 (pathname-type mp))
                          (sdigest16 pn) (sdigest16 pt)
                          (sdigest16 ns) (sdigest16 ds)
                          (if (equal p1 p2) 1 0) (if (equalp p1 p2) 2 0) s)))))

;; 10.7 custom copy-readtable + set-macro-character + apply #'write + fresh-line
(let ((rt (copy-readtable nil))
      (expr "[1 2 cl:car \"a\\\"b\" |Esc Sym|]")
      (kw '(:base 16 :escape nil)))
  (set-macro-character #\] (get-macro-character #\)) nil rt)
  (set-macro-character #\[ (lambda (s c) (declare (ignore c)) (read-delimited-list #\] s t)) nil rt)
  (row16 "io16/custom-readtable-macro-apply-write-and-fresh-line" 500
    (let ((form (let ((*readtable* rt)) (read-from-string expr)))
          (out (with-output-to-string (o)
                 (apply #'write (+ 255 s) :stream o kw)
                 (fresh-line o)
                 (write-string "ok" o)
                 (terpri o)
                 (fresh-line o))))
      (logand #xffffff (+ (length form) (sdigest16 out) s)))))

;;; ============================================================================
;;; 11. EVAL16 — Eval, Macroexpand, Compile, Loop & Control (7 benchmarks)
;;; ============================================================================

(defvar *r16-bv* (make-array 32 :element-type 'bit :initial-element 0))
(defvar *r16-sym* (make-symbol "R16-PROP"))
(defvar *r16-arr* (make-array 8 :initial-element 0))
(defvar *r16-vec* (make-array 8 :initial-element 0))
(defvar *r16-lst* (loop for i below 24 collect i))
(defvar *r16-sp1* 1) (defvar *r16-sp2* 2) (defvar *r16-sp3* 3) (defvar *r16-sp4* 4)

;; 11.1 eval of handler-case, ignore-errors, with-output-to-string, and psetf
(let ((f1 '(handler-case (+ 10 20) (error (c) (declare (ignore c)) 0)))
      (f2 '(ignore-errors (+ 30 40)))
      (f3 '(length (with-output-to-string (o) (write-string "ok" o))))
      (f4 '(let ((a 1) (b 2)) (psetf a b b (+ a 10)) (+ a b))))
  (row16 "eval16/eval-handler-case-wots-and-psetf" 300
    (logand #xffffff (+ (eval f1) (eval f2) (eval f3) (eval f4) s))))

;; 11.2 eval of incf/decf/push/pop/multiple-value-setq/nth-value inside evaluated dotimes
(let ((f1 '(let ((tot 0) (acc nil) (q 0) (r 0))
             (dotimes (i 24 (+ tot (length acc) q r))
               (incf tot i)
               (decf tot 1)
               (push i acc)
               (when (> i 12) (pop acc))
               (multiple-value-setq (q r) (floor i 3)))))
      (f2 '(let ((c 0))
             (dotimes (i 24 c)
               (incf c (nth-value 1 (floor i 5)))))))
  (row16 "eval16/eval-loop-incf-push-pop-mvsetq-nthvalue" 250
    (logand #xffffff (+ (eval f1) (eval f2) s))))

;; 11.3 eval of setf on sbit/get/row-major-aref/subseq
(let ((f1 '(dotimes (i 32 (sbit *r16-bv* 31)) (setf (sbit *r16-bv* i) (logand i 1))))
      (f2 '(dotimes (i 16 (get *r16-sym* :k)) (setf (get *r16-sym* :k) i)))
      (f3 '(progn (setf (row-major-aref *r16-arr* 3) 99) (row-major-aref *r16-arr* 3)))
      (f4 '(progn (setf (subseq *r16-vec* 1 4) #(7 8 9)) (svref *r16-vec* 2))))
  (row16 "eval16/eval-setf-sbit-get-rmaref-and-subseq" 250
    (logand #xffffff (+ (eval f1) (eval f2) (eval f3) (eval f4) s))))

;; 11.4 eval of loop downto/by, in..by, on..thereis, and repeat
(let ((f1 '(loop for i from 10 downto 0 by 2 sum i))
      (f2 '(loop for x in *r16-lst* by #'cddr count x))
      (f3 '(car (loop for tail on *r16-lst* thereis (when (eql (car tail) 7) tail))))
      (f4 '(loop repeat 15 sum 3)))
  (row16 "eval16/eval-loop-downto-by-on-thereis-repeat" 300
    (logand #xffffff (+ (eval f1) (eval f2) (eval f3) (eval f4) s))))

;; 11.5 macroexpand-1 on setf/ldb, incf/gethash, pushnew/getf, with-slots, defstruct, do, loop
(let ((forms (vector '(setf (ldb (byte 8 4) x) v)
                     '(incf (gethash k ht 0))
                     '(pushnew x (getf pl :a) :test #'equal)
                     '(with-slots (a b c) obj (+ a b c))
                     '(defstruct r16-tmp-pt (x 0 :type fixnum) (y 0 :type fixnum))
                     '(do ((i 0 (1+ i)) (tot 0 (+ tot i))) ((= i n) tot))
                     '(loop for i below n collect i into a sum i into b finally (return (cons a b))))))
  (row16 "eval16/macroexpand-setf-defstruct-do-loop" 150
    (let ((acc 0))
      (dotimes (i 7 acc)
        (when (consp (macroexpand-1 (svref forms i))) (incf acc 1)))
      (logand #xffffff (+ acc s)))))

;; 11.6 compile varying &key + etypecase lambdas bypassing template cache
(row16 "eval16/compile-varying-key-etypecase-lambda" 25
  (let* ((k (+ 2 (logand s 7)))
         (form `(lambda (x &key (scale ,k) (bias 1))
                  (etypecase x
                    (fixnum (+ (* x scale) bias))
                    (double-float (truncate (+ x 1.0d0)))
                    (cons (car x)))))
         (fn (handler-bind ((warning #'muffle-warning))
               (compile nil form))))
    (logand #xffffff (+ (funcall fn 10) (funcall fn 10 :scale 3 :bias 5)
                        (funcall fn 4.5d0) (funcall fn '(7 . 8))))))

;; 11.7 compiled loop (=..then, on..by, downto, multi-named, always, sparse hash-values) + values-list/rotatef/dbind/progv
(let ((lst (loop for i from 1 to 64 collect i))
      (sht (make-hash-table :test 'eql :size 128))
      (ht2 (make-hash-table :test 'eq))
      (wobj (make-instance 'r16-widget :x 5))
      (cell (cons 1 2))
      (lst6 '(1 2 3 4 5 6))
      (pat '((10 . 20) 30 :k 40 :extra 99))
      (psyms '(*r16-sp1* *r16-sp2* *r16-sp3* *r16-sp4*))
      (pvals '(11 22 33 44)))
  (dotimes (i 128) (setf (gethash i sht) (* i 2)))
  (dotimes (i 96) (remhash i sht))
  (setf (gethash :a ht2) 10 (gethash :b ht2) 20)
  (row16 "eval16/compiled-loop-extra-and-values-list-rotatef-dbind" 250
    (let ((r1 (loop for i below 64 for x = 1 then (+ x i) sum x))
          (r2 (loop for (a b . r) on lst by #'cddr sum (+ a (or b 0))))
          (r3 (loop for i from 64 downto 0 by 2 sum i))
          (r4 (let ((c 0))
                (multiple-value-bind (a b k)
                    (loop initially (incf c)
                          for x in lst
                          collect x into a
                          sum x into b
                          count (evenp x) into k
                          finally (return (values a b k)))
                  (+ c (length a) b k))))
          (r5 (if (loop for x in lst always (plusp x)) 1 0))
          (r6 (loop for v being the hash-values of sht using (hash-key k) sum (+ k v)))
          (r7 (multiple-value-bind (a b c d e f) (values-list lst6) (+ a b c d e f)))
          (r8 (let ((ml (multiple-value-list (floor (+ s 100) 7)))) (+ (car ml) (cadr ml))))
          (r9 (progn (rotatef (gethash :a ht2) (gethash :b ht2) (slot-value wobj 'x))
                     (shiftf (car cell) (cdr cell) s)
                     (+ (gethash :a ht2) (car cell))))
          (r10 (destructuring-bind ((a . b) &optional (c 1) &key (k 2) &allow-other-keys) pat
                 (+ a b c k)))
          (r11 (progv psyms pvals (+ *r16-sp1* *r16-sp4*))))
      (logand #xffffff (+ r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11)))))

;;; ============================================================================
;;; Runner
;;; ============================================================================

(dolist (entry (nreverse *adv-benches*))
  (adv-run (car entry) (cdr entry)))
