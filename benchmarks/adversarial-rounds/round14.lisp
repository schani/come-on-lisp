;;;; Adversarial micro-benchmarks, round 14: COL, SBCL and compiled CLISP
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

(defmacro repeat14 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row14 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat14 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun bstr14 (s)
  (make-array (length s) :element-type 'base-char :initial-contents s))

(defun wstr14 (s)
  (make-array (length s) :element-type 'character :initial-contents s))

(defun fold14 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest14 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest14 (s)
  (let ((h 0))
    (dotimes (i (length s) h)
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP14 — Compiler, IR, Type Propagation & Codegen (9 benchmarks)
;;; ============================================================================

(declaim (notinline r14-cross-call-step r14-ho-apply r14-rest-sum-dx
                    r14-uwp-leaf r14-mv-pair r14-axpy-sbit-mod))

(defun r14-cross-call-step (a b)
  (declare (type fixnum a b))
  (logand #x3ffffff (+ (* a 131) (logxor b (ash a -3)))))

(defun r14-ho-apply (fn n)
  (declare (type function fn) (type fixnum n))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i n acc)
      (setf acc (logand #xffffff (+ acc (the fixnum (funcall fn i))))))))

(defun r14-rest-sum-dx (base &rest args)
  (declare (dynamic-extent args) (type fixnum base))
  (let ((acc base))
    (declare (type fixnum acc))
    (dolist (x args acc)
      (setf acc (logand #xffffff (+ acc (the fixnum x)))))))

(defun r14-uwp-leaf (x)
  (declare (type fixnum x))
  (values (logand #xffffff (+ (* x 7) 13))
          (logand #xffffff (logxor x 99))))

(defun r14-mv-pair (x y)
  (declare (type fixnum x y))
  (values (logand #xffffff (+ x (* y 3)))
          (logand #xffffff (- (* x 5) y))
          (logand #xffffff (logxor x y))))

(defun r14-axpy-sbit-mod (dst src mask alpha n)
  (declare (type (simple-array double-float (*)) dst src)
           (type simple-bit-vector mask)
           (type double-float alpha)
           (type fixnum n))
  (let ((acc 0.0d0)
        (kscale (+ (* alpha 0.75d0) 0.125d0)))
    (declare (type double-float acc kscale))
    (dotimes (i n acc)
      (let* ((sv (aref src i))
             (inv (* (+ alpha 1.5d0) 0.5d0))
             (m (sbit mask (mod i 64))))
        (declare (type double-float sv inv) (type bit m))
        (let ((nv (+ (aref dst i) (* sv (if (= m 1) kscale inv)))))
          (setf (aref dst i) nv)
          (incf acc nv))))))

;; 1.1 Non-tail divide-and-conquer LABELS passing/returning double-float & u64
(row14 "comp14/labels-non-tail-recursive-f64-u64-boxing" 80
  (labels ((split-f64 (a b depth)
             (declare (type double-float a b) (type fixnum depth))
             (if (<= depth 0)
                 (let ((m (* 0.5d0 (+ a b))))
                   (* (- b a) (/ 1.0d0 (+ 1.0d0 (* m m)))))
                 (let ((m (* 0.5d0 (+ a b))))
                   (+ (split-f64 a m (1- depth))
                      (split-f64 m b (1- depth))))))
           (split-u64 (lo hi depth)
             (declare (type (unsigned-byte 64) lo hi) (type fixnum depth))
             (if (<= depth 0)
                 (logand #xffffffffffffffff (+ (* lo 6364136223846793005) hi))
                 (let ((mid (ash (+ lo hi) -1)))
                   (logand #xffffffffffffffff
                           (logxor (split-u64 lo mid (1- depth))
                                   (split-u64 (+ mid 1) hi (1- depth))))))))
    (let ((r1 (split-f64 (float s 1.0d0) (+ (float s 1.0d0) 4.0d0) 9))
          (r2 (split-u64 (+ #x1000000000000000 s) (+ #x1000000000001000 s) 9)))
      (logand #xffffff (+ (fdigest14 r1) (ldb (byte 24 16) r2))))))

;; 1.2 Complex phi accumulator stored into typed array & compared with =
(let ((out-c128 (make-array 512 :element-type '(complex double-float)
                                :initial-element #C(0.0d0 0.0d0)))
      (out-c64  (make-array 512 :element-type '(complex single-float)
                                :initial-element #C(0.0f0 0.0f0)))
      (in-c128  (make-array 512 :element-type '(complex double-float)
                                :initial-element #C(0.0d0 0.0d0))))
  (dotimes (i 512)
    (setf (aref in-c128 i) (complex (* 0.001d0 (1+ (mod i 17)))
                                    (* -0.0005d0 (1+ (mod i 13))))))
  (row14 "comp14/complex-phi-stored-to-array-and-eq-boxing" 300
    (let ((z #C(1.0d0 0.25d0))
          (w #C(0.999d0 0.01d0))
          (z32 #C(1.0f0 -0.25f0))
          (w32 #C(0.998f0 0.01f0))
          (eq-hits 0))
      (declare (type (complex double-float) z w)
               (type (complex single-float) z32 w32)
               (type fixnum eq-hits))
      (dotimes (i 512)
        (setf z (+ (* z w) (aref in-c128 i)))
        (setf (aref out-c128 i) z)
        (when (= z #C(0.0d0 0.0d0)) (incf eq-hits))
        (setf z32 (+ (* z32 w32) #C(0.01f0 -0.005f0)))
        (setf (aref out-c64 i) z32))
      (logand #xffffff (+ eq-hits
                          (fdigest14 (realpart (aref out-c128 (+ 400 (logand s 63)))))
                          (fdigest14 (imagpart (aref out-c64 (+ 400 (logand s 63))))))))))

;; 1.3 6 live unboxed fixnum/i64 variables across a non-inlined call
(row14 "comp14/gp-regalloc-1-callee-i64-cross-call-spill" 120
  (let ((a (+ s 11)) (b (+ s 23)) (c (+ s 37))
        (d (+ s 53)) (e (+ s 71)) (f (+ s 89))
        (acc 0))
    (declare (type fixnum a b c d e f acc))
    (dotimes (i 4000)
      (let ((t1 (r14-cross-call-step a b)))
        (declare (type fixnum t1))
        (setf a (logand #xffffff (+ a c t1))
              b (logand #xffffff (logxor b d i))
              c (logand #xffffff (+ c e 3))
              d (logand #xffffff (+ d f 7))
              e (logand #xffffff (logxor e a 11))
              f (logand #xffffff (+ f b 13))
              acc (logand #xffffff (+ acc a b c d e f)))))
    acc))

;; 1.4 SplitMix64 (multi-use z) + 64-bit LCG using (mod ... #x10000000000000000)
(row14 "comp14/mod-2p64-and-multiuse-masked-u64-prng" 40
  (let ((st1 (logand #xffffffffffffffff (+ #x123456789abcdef0 s)))
        (st2 (logand #xffffffffffffffff (+ #xfedcba9876543210 s)))
        (acc 0))
    (declare (type (unsigned-byte 64) st1 st2 acc))
    (dotimes (i 8000)
      ;; SplitMix64 with multi-use intermediate z
      (setf st1 (logand #xffffffffffffffff (+ st1 #x9e3779b97f4a7c15)))
      (let* ((z1 st1)
             (z2 (logand #xffffffffffffffff (* (logxor z1 (ash z1 -30)) #xbf58476d1ce4e5b9)))
             (z3 (logand #xffffffffffffffff (* (logxor z2 (ash z2 -27)) #x94d049bb133111eb)))
             (z4 (logxor z3 (ash z3 -31))))
        ;; 64-bit LCG via (mod ... 2^64)
        (setf st2 (mod (+ (* st2 6364136223846793005) 1442695040888963407)
                       #x10000000000000000))
        (setf acc (logand #xffffffffffffffff (logxor acc z4 st2)))))
    (ldb (byte 24 20) acc)))

;; 1.5 Normal-exit unwind-protect, multiple-value-prog1, and multiple-value-call
(row14 "comp14/mv-prog1-mv-call-and-uwp-normal-heap-alloc" 80
  (let ((acc 0) (cleanup 0))
    (declare (type fixnum acc cleanup))
    (dotimes (i 2000)
      (multiple-value-bind (a b)
          (unwind-protect (r14-uwp-leaf (+ i s))
            (incf cleanup))
        (declare (type fixnum a b))
        (multiple-value-bind (p q r)
            (multiple-value-prog1 (r14-mv-pair a b)
              (setf acc (logand #xffffff (+ acc a))))
          (declare (type fixnum p q r))
          (let ((s3 (multiple-value-call
                        (lambda (u v w)
                          (declare (type fixnum u v w))
                          (logand #xffffff (+ u v w)))
                      (r14-mv-pair p q))))
            (declare (type fixnum s3))
            (setf acc (logand #xffffff (+ acc r s3)))))))
    (logand #xffffff (+ acc cleanup))))

;; 1.6 Dynamic-extent capturing closure + dynamic-extent &rest helper
(row14 "comp14/dynamic-extent-closure-and-rest-heap-alloc" 80
  (let ((total 0))
    (declare (type fixnum total))
    (dotimes (i 1200)
      (let ((bias (+ s (logand i 31)))
            (hits 0))
        (declare (type fixnum bias hits))
        (flet ((cb (x)
                 (declare (type fixnum x))
                 (incf hits)
                 (logand #xffffff (+ (* x 3) bias))))
          (declare (dynamic-extent #'cb))
          (let ((r1 (r14-ho-apply #'cb 12))
                (r2 (r14-rest-sum-dx bias i (+ i 1) (+ i 2) (+ i 3) (+ i 4))))
            (declare (type fixnum r1 r2))
            (setf total (logand #xffffff (+ total r1 r2 hits)))))))
    total))

;; 1.7 Array loop with runtime N, sbit, mod, and loop-invariant FP expression
(let ((dst (make-array 2048 :element-type 'double-float :initial-element 0.5d0))
      (src (make-array 2048 :element-type 'double-float :initial-element 0.0d0))
      (msk (make-array 64 :element-type 'bit :initial-element 0)))
  (dotimes (i 2048) (setf (aref src i) (* 0.001d0 (1+ (mod i 31)))))
  (dotimes (i 64) (setf (sbit msk i) (if (zerop (mod i 3)) 1 0)))
  (row14 "comp14/array-loop-versioning-runtime-n-and-sbit-mod" 250
    (let ((n (- 2048 (logand s 31))))
      (dotimes (i n) (setf (aref dst i) 0.25d0))
      (fdigest14 (r14-axpy-sbit-mod dst src msk (+ 0.5d0 (* 0.01d0 s)) n)))))

;; 1.8 Runtime double-float & single-float divisor in mod, rem, 2-arg floor, ftruncate
(row14 "comp14/float-rem-mod-and-2arg-floor-dyn-divisor" 80
  (let ((acc 0.0d0)
        (qsum 0)
        (dstep (+ 1.5d0 (* 0.25d0 (logand s 3))))
        (fstep (+ 1.5f0 (* 0.25f0 (logand s 3)))))
    (declare (type double-float acc dstep)
             (type single-float fstep)
             (type fixnum qsum))
    (dotimes (i 2000)
      (let* ((x (- (+ 0.125d0 (* 0.625d0 (float i 1.0d0))) 500.0d0))
             (y (- (+ 0.125f0 (* 0.625f0 (float i 1.0f0))) 400.0f0))
             (m1 (mod x dstep))
             (r1 (rem x dstep))
             (m2 (mod y fstep)))
        (declare (type double-float x m1 r1) (type single-float y m2))
        (multiple-value-bind (q rem2) (floor x dstep)
          (declare (type fixnum q) (type double-float rem2))
          (multiple-value-bind (fq frem) (ftruncate x dstep)
            (declare (type double-float fq frem))
            (setf qsum (logand #xffffff (+ qsum q)))
            (incf acc (+ m1 r1 (float m2 1.0d0) rem2 (* 0.0625d0 fq) frem))))))
    (logand #xffffff (+ qsum (round acc)))))

;; 1.9 Declared (array bit (*)), 4D (array double-float (* * * *)), 64-bit ceiling/round/signum/lognot
(let ((bv (make-array 512 :element-type 'bit :initial-element 0))
      (a4 (make-array '(4 4 4 8) :element-type 'double-float :initial-element 0.0d0)))
  (dotimes (i 512) (setf (bit bv i) (logand (+ i (ash i -2)) 1)))
  (dotimes (i 4)
    (dotimes (j 4)
      (dotimes (k 4)
        (dotimes (l 8)
          (setf (aref a4 i j k l) (* 0.125d0 (+ 1 (* i 17) (* j 7) (* k 3) l)))))))
  (labels ((work-typed (v m shift)
             (declare (type (array bit (*)) v)
                      (type (array double-float (* * * *)) m)
                      (type fixnum shift))
             (let ((bc 0)
                   (ds 0.0d0)
                   (uacc 0)
                   (sacc 0))
               (declare (type fixnum bc)
                        (type double-float ds)
                        (type (unsigned-byte 64) uacc)
                        (type (signed-byte 64) sacc))
               (dotimes (i 512)
                 (incf bc (bit v i)))
               (dotimes (i 4)
                 (dotimes (j 4)
                   (dotimes (k 4)
                     (dotimes (l 8)
                       (incf ds (aref m i j k l))))))
               (dotimes (i 2000)
                 (let ((u (logand #xffffffffffffffff (+ #x4000000000000000 (* i 997) shift)))
                       (sv (- (the (signed-byte 64) (* i 1000003)) 1000000000)))
                   (declare (type (unsigned-byte 64) u)
                            (type (signed-byte 64) sv))
                   (setf uacc (logand #xffffffffffffffff
                                      (logxor uacc
                                              (ceiling u 13)
                                              (round u 17)
                                              (logand #xffffffffffffffff (lognot u)))))
                   (setf sacc (+ (logand #xffffffff sacc)
                                 (round sv 19)
                                 (signum sv)))))
               (logand #xffffff (+ bc (fdigest14 ds) (ldb (byte 20 8) uacc) (logand #xffff sacc))))))
    (row14 "comp14/type-decl-bit-vector-4d-array-and-u64-round" 40
      (work-typed bv a4 s))))

;;; ============================================================================
;;; 2. GC14 — Memory, Write Barriers, Raw Structs & Unwind Runtime (8 benchmarks)
;;; ============================================================================

(defstruct r14-raw-mixed
  (x 0.0d0 :type double-float)
  (y 0.0d0 :type double-float)
  (a nil) (b nil) (c nil) (d nil)
  (e nil) (f nil) (g nil) (h nil))

(defstruct r14-all-raw
  (x 0.0d0 :type double-float)
  (y 0.0d0 :type double-float)
  (z 0.0d0 :type double-float)
  (w 0.0d0 :type double-float))

;; 2.1 Raw-slot defstruct graph (mixed raw+tagged and all-raw) across minor & major GCs
(row14 "gc14/raw-slot-struct-graph-minor-major-gc" 8
  (let ((nodes (make-array 4096))
        (vecs  (make-array 4096)))
    (dotimes (i 4096)
      (setf (svref vecs i)
            (make-r14-all-raw :x (float i 1.0d0) :y (* 0.5d0 i) :z (* 0.25d0 i) :w 1.0d0))
      (setf (svref nodes i)
            (make-r14-raw-mixed :x (float (+ i s) 1.0d0) :y (float (- i s) 1.0d0)
                                :a (svref vecs i) :b i :c (list i) :d (when (> i 0) (svref nodes (1- i)))
                                :e :tag :f (+ i 1) :g (+ i 2) :h (+ i 3))))
    ;; Churn ephemeral garbage to drive minor/major GC over the raw-slot graph
    (let ((churn 0))
      (dotimes (r 24)
        (let ((tmp nil))
          (dotimes (j 4000)
            (push (cons j r) tmp))
          (setf churn (logand #xffffff (+ churn (car (car tmp)))))))
      (logand #xffffff (+ churn
                          (fdigest14 (r14-raw-mixed-x (svref nodes (+ 2000 s))))
                          (fdigest14 (r14-all-raw-y (r14-raw-mixed-a (svref nodes (+ 3000 s))))))))))

;; 2.2 >1024 dirty old-gen pages (mutating 1 element per page across ~1,536 pages of unboxed f64)
(let ((big-f64 (make-array (* 1536 2048) :element-type 'double-float :initial-element 1.0d0)))
  (row14 "gc14/over-1024-dirty-old-pages-mprotect-cliff" 6
    (let ((acc 0.0d0))
      (declare (type double-float acc))
      (dotimes (round 6)
        ;; Mutate 1 element on each of 1,536 distinct 16KB pages (2048 doubles/page)
        (dotimes (p 1536)
          (let ((idx (+ (* p 2048) (logand (+ s round) 7))))
            (setf (aref big-f64 idx) (+ (aref big-f64 idx) 0.125d0))))
        ;; Allocate ~6MB ephemeral conses to trigger minor GC after dirtying all 1,536 pages
        (let ((lst nil))
          (dotimes (j 120000)
            (push j lst))
          (incf acc (aref big-f64 (* (logand (+ s round) 511) 2048))
                )))
      (fdigest14 acc))))

;; 2.3 Smooth live heap growth triggering heap growth / double-evacuation
(row14 "gc14/heap-growth-cached-tospace-double-evac" 4
  (let ((buckets (make-array 64 :initial-element nil))
        (acc 0))
    (dotimes (step 48)
      (let ((chunk nil))
        (dotimes (j 4000)
          (push (cons (+ j step) (cons step s)) chunk))
        (setf (svref buckets (mod step 64)) chunk))
      (let ((h (svref buckets (mod step 64))))
        (setf acc (logand #xffffff (+ acc (caar h))))))
    acc))

;; 2.4 Ephemeral allocation immediately after live set forces heap growth
(row14 "gc14/post-growth-disabled-nursery-l3-thrash" 6
  (let ((live (make-array 64)))
    (dotimes (i 64)
      (setf (svref live i) (make-array 8192 :element-type '(unsigned-byte 64) :initial-element (+ i s))))
    (let ((acc 0))
      (dotimes (r 20)
        (dotimes (j 25000)
          (let ((pair (cons j (cons r s))))
            (setf acc (logand #xffffff (+ acc (car pair) (cadr pair)))))))
      (logand #xffffff (+ acc (aref (svref live (logand s 63)) 100))))))

;; 2.5 Retaining ~12MB of live 64KB unboxed byte/double buffers across periodic major GCs
(let ((bufs (make-array 192)))
  (dotimes (i 192)
    (setf (svref bufs i)
          (if (evenp i)
              (make-array 65536 :element-type '(unsigned-byte 8) :initial-element (logand i 255))
              (make-array 8192 :element-type 'double-float :initial-element (float i 1.0d0)))))
  (row14 "gc14/large-unboxed-buffers-major-gc-copy" 4
    (let ((acc 0))
      ;; Allocate medium-lived data that forces major GCs while 12MB of 64KB buffers stay live
      (dotimes (r 8)
        (let ((ring (make-array 512)))
          (dotimes (j 512)
            (setf (svref ring j) (make-array 256 :initial-element (+ j r s))))
          (setf acc (logand #xffffff (+ acc (svref (svref ring 17) 3))))))
      (logand #xffffff (+ acc (aref (svref bufs (ash (logand s 31) 1)) 100)
                          (fdigest14 (aref (svref bufs (1+ (ash (logand s 31) 1))) 100)))))))

;; 2.6 Surviving graph of small leaf objects (strings, 1-limb bignums, ratios, tiny u16/c64 vecs)
(row14 "gc14/small-leaf-objects-u16-c64-bignum-string-gc" 6
  (let ((bag (make-array 8192)))
    (dotimes (i 8192)
      (setf (svref bag i)
            (case (logand i 3)
              (0 (make-string 12 :initial-element (code-char (+ 65 (mod (+ i s) 26)))))
              (1 (+ (ash 1 63) i s))
              (2 (/ (+ (* i 2) 1) (+ (* i 3) 7)))
              (3 (make-array 4 :element-type '(unsigned-byte 16) :initial-element (logand (+ i s) #xffff))))))
    (let ((acc 0))
      (dotimes (r 16)
        (let ((tmp nil))
          (dotimes (j 4000) (push (cons j r) tmp))
          (setf acc (logand #xffffff (+ acc (caar tmp))))))
      (let ((k0 (ash (logand s 63) 2)))
        (logand #xffffff (+ acc
                            (char-code (char (svref bag k0) 0))
                            (ldb (byte 16 0) (svref bag (+ k0 1)))
                            (numerator (svref bag (+ k0 2)))
                            (aref (svref bag (+ k0 3)) 0)))))))

;; 2.7 Tiny typed raw vector allocation loop (4-f64, 8-u8, 16-bit)
(row14 "gc14/tiny-typed-vec-alloc-c-trampoline-memset" 40
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 1200)
      (let ((vf (make-array 4 :element-type 'double-float :initial-element 0.0d0))
            (vb (make-array 8 :element-type '(unsigned-byte 8) :initial-element 0))
            (vt (make-array 16 :element-type 'bit :initial-element 0)))
        (setf (aref vf 0) (float (+ i s) 1.0d0)
              (aref vb 3) (logand (+ i s) 255)
              (sbit vt 5) (logand i 1))
        (setf acc (logand #xffffff (+ acc (aref vb 3) (sbit vt 5) (truncate (aref vf 0)))))))
    acc))

;; 2.8 Throwing 4 multiple values across 6 nested unwind-protect + special binding frames
(defvar *r14-dyn-a* 0)
(defvar *r14-dyn-b* 0)
(defun r14-uwp-throw-depth (d val)
  (declare (type fixnum d val))
  (if (<= d 0)
      (throw 'r14-uwp-tag (values val (+ val 1) (+ val 2) (+ val 3)))
      (let ((*r14-dyn-a* (+ *r14-dyn-a* d))
            (*r14-dyn-b* (+ *r14-dyn-b* 1)))
        (unwind-protect
             (r14-uwp-throw-depth (1- d) (+ val *r14-dyn-a*))
          (incf *r14-dyn-b*)))))

(row14 "gc14/deep-uwp-mv-throw-enter-lisp-trampoline" 40
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 400)
      (multiple-value-bind (a b c d)
          (catch 'r14-uwp-tag (r14-uwp-throw-depth 6 (+ i s)))
        (declare (type fixnum a b c d))
        (setf acc (logand #xffffff (+ acc a b c d)))))
    acc))

;;; ============================================================================
;;; 3. ARR14 — Arrays & Bit-Vectors (8 benchmarks)
;;; ============================================================================

;; 3.1 make-array bit + fill-pointer-only (non-adj) + adj with non-zero initial-element
(row14 "arr14/make-array-bit-and-fp-only-and-adj-ie" 40
  (let ((acc 0))
    (dotimes (i 600)
      (let ((a (make-array 128 :element-type 'bit :initial-element (logand i 1)))
            (b (make-array 64 :element-type 'double-float :fill-pointer 0))
            (c (make-array 64 :element-type 'double-float
                              :adjustable t :fill-pointer t :initial-element 1.5d0)))
        (vector-push (float (+ i s) 1.0d0) b)
        (setf acc (logand #xffffff (+ acc (sbit a 63) (length b) (truncate (aref c 10)))))))
    acc))

;; 3.2 vector-push-extend growing adjustable base-char/character strings + narrow/disp vectors
(row14 "arr14/vpe-grow-adjustable-strings-and-narrow-disp" 30
  (let ((acc 0))
    (dotimes (r 80)
      (let ((sb (make-array 8 :element-type 'base-char :adjustable t :fill-pointer 0))
            (sw (make-array 8 :element-type 'character :adjustable t :fill-pointer 0))
            (sn (make-array 8 :element-type '(unsigned-byte 15) :adjustable t :fill-pointer 0))
            (backing (make-array 128 :element-type '(unsigned-byte 16) :initial-element 0)))
        (let ((disp (make-array 64 :element-type '(unsigned-byte 16)
                                   :displaced-to backing :displaced-index-offset 16 :fill-pointer 0)))
          (dotimes (i 96)
            (vector-push-extend (code-char (+ 65 (mod (+ i s) 26))) sb)
            (vector-push-extend (code-char (+ 945 (mod (+ i s) 24))) sw)
            (vector-push-extend (logand (+ (* i 7) s) #x7fff) sn))
          (dotimes (i 48)
            (vector-push (logand (+ (* i 11) s) #xffff) disp))
          (let ((popped (vector-pop disp)))
            (setf acc (logand #xffffff (+ acc (char-code (char sb 50))
                                          (char-code (char sw 50))
                                          (aref sn 50) popped)))))))
    acc))

;; 3.3 adjust-array: non-adj 1D bit-vec & 2D f64, adj 2D bit, 4-arg :fill-pointer
(row14 "arr14/adjust-array-nonadj-2d-bit-fp-only-and-ic" 25
  (let ((acc 0))
    (dotimes (r 60)
      (let* ((b1 (make-array 64 :element-type 'bit :initial-element 1))
             (b2 (adjust-array b1 96 :initial-element 0))
             (m1 (make-array '(4 6) :element-type 'double-float :initial-element 2.0d0))
             (m2 (adjust-array m1 '(6 8) :initial-element 0.5d0))
             (ab (make-array '(4 8) :element-type 'bit :adjustable t :initial-element 1))
             (ab2 (adjust-array ab '(6 12) :initial-element 0))
             (fv (make-array 32 :element-type 'fixnum :adjustable t :fill-pointer 10 :initial-element (+ r s)))
             (fv2 (adjust-array fv 48 :fill-pointer 20)))
        (setf acc (logand #xffffff (+ acc (bit b2 10) (bit b2 80)
                                      (truncate (aref m2 2 2)) (truncate (* 2 (aref m2 5 7)))
                                      (bit ab2 1 1) (bit ab2 5 11)
                                      (length fv2) (aref fv2 5))))))
    acc))

;; 3.4 5D aref/(setf aref) and 0D + 5D bit/sbit
(let ((a5 (make-array '(2 3 3 4 4) :element-type 'double-float :initial-element 0.0d0))
      (b5 (make-array '(2 3 3 4 4) :element-type 'bit :initial-element 0))
      (b0 (make-array nil :element-type 'bit :initial-element 1)))
  (row14 "arr14/5d-aref-setf-and-0d-5d-bit-sbit" 60
    (let ((ds 0.0d0) (bc 0))
      (dotimes (i 2)
        (dotimes (j 3)
          (dotimes (k 3)
            (dotimes (l 4)
              (dotimes (m 4)
                (let ((v (float (+ i (* j 2) (* k 3) l m s) 1.0d0))
                      (bv (logand (+ i j k l m s) 1)))
                  (setf (aref a5 i j k l m) v)
                  (setf (bit b5 i j k l m) bv)
                  (setf (sbit (make-array 1 :element-type 'bit :initial-element bv) 0) bv)
                  (setf (bit b0) (logxor (bit b0) bv))
                  (incf ds (aref a5 i j k l m))
                  (incf bc (+ (bit b5 i j k l m) (bit b0)))))))))
      (logand #xffffff (+ bc (fdigest14 ds))))))

;; 3.5 2D make-array (f32/s32/u64) + sv :initial-contents from vector + 4D :initial-contents
(let ((src-vec (make-array 16 :initial-contents '(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16)))
      (ic4 '((((1 2) (3 4)) ((5 6) (7 8))) (((9 10) (11 12)) ((13 14) (15 16))))))
  (row14 "arr14/make-array-2d-f32-i32-u64-and-4d-init-contents" 30
    (let ((acc 0))
      (dotimes (r 80)
        (let ((mf (make-array '(8 8) :element-type 'single-float :initial-element 1.5f0))
              (mi (make-array '(8 8) :element-type '(signed-byte 32) :initial-element (+ r s)))
              (mu (make-array '(8 8) :element-type '(unsigned-byte 64) :initial-element (+ #x100000000 r s)))
              (sv (make-array 16 :initial-contents src-vec))
              (a4 (make-array '(2 2 2 2) :initial-contents ic4)))
          (setf acc (logand #xffffff (+ acc (truncate (aref mf 3 3))
                                        (aref mi 4 4) (ldb (byte 16 0) (aref mu 5 5))
                                        (svref sv 7) (aref a4 1 1 0 1))))))
      acc)))

;; 3.6 Bit ops on unaligned displaced bit-vectors & non-overlapping slices of one backing vector
(let ((backing (make-array 4096 :element-type 'bit :initial-element 0)))
  (dotimes (i 4096) (setf (sbit backing i) (logand (+ i (ash i -3) (ash i -5)) 1)))
  (let ((sa (make-array 1024 :element-type 'bit :displaced-to backing :displaced-index-offset 13))
        (sb (make-array 1024 :element-type 'bit :displaced-to backing :displaced-index-offset 1107))
        (sc (make-array 1024 :element-type 'bit :displaced-to backing :displaced-index-offset 2201))
        (sm (make-array 1024 :element-type 'bit :initial-element 1)))
    (row14 "arr14/bit-ops-unaligned-displaced-and-overlap-alloc" 400
      (bit-andc2 sa sb sc)
      (bit-orc1 sc sm sb)
      (bit-xor sm sa sc)
      (bit-nand sb sc sc)
      (logand #xffffff (+ (bit sc (logand s 511))
                          (* 3 (bit sc (+ 512 (logand s 511))))
                          (* 7 (bit sb (logand s 511))))))))

;; 3.7 Depth-3 displaced array chain (slice of slice) + narrow array-element-type
(let* ((base (make-array 2048 :element-type 'double-float :initial-element 0.0d0))
       (d1 (make-array 1536 :element-type 'double-float :displaced-to base :displaced-index-offset 128))
       (d2 (make-array 1024 :element-type 'double-float :displaced-to d1 :displaced-index-offset 128))
       (d3 (make-array 512  :element-type 'double-float :displaced-to d2 :displaced-index-offset 128))
       (narrow7 (make-array 64 :element-type '(unsigned-byte 7) :initial-element 3))
       (narrow15 (make-array 64 :element-type '(unsigned-byte 15) :initial-element 5)))
  (dotimes (i 2048) (setf (aref base i) (* 0.25d0 (1+ (mod i 97)))))
  (row14 "arr14/3level-displaced-chain-and-narrow-elem-type" 150
    (let ((ds 0.0d0) (et-ok 0))
      (dotimes (i 512)
        (let ((v (+ (aref d3 i) 0.125d0)))
          (setf (aref d3 i) v)
          (incf ds v)))
      (dotimes (i 64)
        (when (subtypep (array-element-type narrow7) 'integer) (incf et-ok))
        (when (subtypep (array-element-type narrow15) 'integer) (incf et-ok)))
      (logand #xffffff (+ et-ok (fdigest14 ds))))))

;; 3.8 vector-pop on typed f64, c128, u2, and high-u64 vectors
(let ((vf (make-array 256 :element-type 'double-float :fill-pointer 0))
      (vc (make-array 256 :element-type '(complex double-float) :fill-pointer 0))
      (vu2 (make-array 256 :element-type '(unsigned-byte 2) :fill-pointer 0))
      (vu64 (make-array 256 :element-type '(unsigned-byte 64) :fill-pointer 0)))
  (row14 "arr14/vector-pop-c128-u2-high-i64-and-f64-boxing" 150
    (setf (fill-pointer vf) 0 (fill-pointer vc) 0
          (fill-pointer vu2) 0 (fill-pointer vu64) 0)
    (dotimes (i 256)
      (vector-push (* 0.5d0 (+ i s)) vf)
      (vector-push (complex (float i 1.0d0) (- (float s 1.0d0))) vc)
      (vector-push (logand (+ i s) 3) vu2)
      (vector-push (+ #x8000000000000000 (* i 97) s) vu64))
    (let ((df 0.0d0) (dc 0.0d0) (du2 0) (du64 0))
      (declare (type double-float df dc) (type fixnum du2))
      (dotimes (i 256)
        (incf df (the double-float (vector-pop vf)))
        (let ((z (vector-pop vc)))
          (incf dc (+ (realpart z) (imagpart z))))
        (incf du2 (the fixnum (vector-pop vu2)))
        (setf du64 (logand #xffffff (+ du64 (ldb (byte 16 40) (vector-pop vu64))))))
      (logand #xffffff (+ du2 du64 (fdigest14 df) (fdigest14 dc))))))

;;; ============================================================================
;;; 4. STR14 — Strings & Characters (8 benchmarks)
;;; ============================================================================

;; 4.1 string< / string> / string/= on unequal strings with long common prefixes (aligned & misaligned)
(let* ((pref (make-string 180 :element-type 'base-char :initial-element #\a))
       (sa (bstr14 (concatenate 'string pref "xyz12345")))
       (sb (bstr14 (concatenate 'string pref "xyz12349")))
       (sc (bstr14 (concatenate 'string "Q" pref "xyz12349")))
       (wa (wstr14 (concatenate 'string pref "xyz12345")))
       (wb (wstr14 (concatenate 'string pref "xyz12349"))))
  (row14 "str14/string-order-long-common-prefix-double-scan" 100
    (let ((acc 0))
      (dotimes (i 200)
        (let ((p1 (string< sa sb))
              (p2 (string> sb sa))
              (p3 (string/= sa sc :start1 0 :start2 1))
              (p4 (string< wa wb)))
          (setf acc (logand #xffffff (+ acc (or p1 0) (or p2 0) (or p3 0) (or p4 0))))))
      acc)))

;; 4.2 string-upcase/downcase/capitalize with :start/:end on base-strings & trailing non-ASCII
(let ((ascii-long (bstr14 "the quick brown fox jumps over the lazy dog 0123456789 the quick brown fox jumps over the lazy dog"))
      (late-uni (wstr14 (concatenate 'string
                                     "the quick brown fox jumps over the lazy dog and runs away swiftly "
                                     (string (code-char #x00e9))))))
  (row14 "str14/string-case-subrange-widening-and-late-nonascii" 80
    (let ((acc 0))
      (dotimes (i 200)
        (let* ((st (logand (+ i s) 15))
               (en (+ st 40))
               (u1 (string-upcase ascii-long :start st :end en))
               (d1 (string-downcase u1 :start st :end en))
               (c1 (string-capitalize ascii-long :start st :end en))
               (u2 (string-upcase late-uni)))
          (setf acc (logand #xffffff (+ acc (char-code (char u1 st))
                                        (char-code (char d1 st))
                                        (char-code (char c1 st))
                                        (char-code (char u2 (- (length u2) 1))))))))
      acc)))

;; 4.3 Subrange string=/string-equal on displaced & adjustable strings + 10-char literal
(let* ((backing (bstr14 "alpha/beta/gamma/delta/epsilon/zeta/eta/theta/iota/kappa"))
       (disp1 (make-array 24 :element-type 'base-char :displaced-to backing :displaced-index-offset 6))
       (disp2 (make-array 24 :element-type 'base-char :displaced-to backing :displaced-index-offset 6))
       (adj1 (make-array 24 :element-type 'base-char :adjustable t :fill-pointer 24
                            :initial-contents "BETA/GAMMA/DELTA/EPSILON"))
       (lit-cand (bstr14 "content-type"))
       (lit-ci (bstr14 "HTTP")))
  (row14 "str14/string-equal-subrange-disp-adj-and-literal8" 200
    (let ((hits 0))
      (dotimes (i 400)
        (when (string= disp1 disp2 :start1 0 :end1 20 :start2 0 :end2 20) (incf hits))
        (when (string-equal disp1 adj1 :start1 0 :end1 20 :start2 0 :end2 20) (incf hits))
        (when (string= lit-cand "content-type") (incf hits))
        (when (string-equal lit-ci "http") (incf hits)))
      hits)))

;; 4.4 string-trim with constant >3-char punctuation bag (code >= 60) & dynamic unicode list bag
(let ((s-punct (bstr14 "  ([,;:  hello-world-payload-data-12345  ;:,])  "))
      (s-uni (wstr14 (concatenate 'string
                                  (string (code-char #x3000)) "  payload-unicode-item  "
                                  (string (code-char #x3000)))))
      (uni-bag (list #\Space #\Tab #\Newline #\, #\; (code-char #x3000))))
  (row14 "str14/string-trim-const-punct-bitref-and-dyn-unicode-list" 100
    (let ((acc 0))
      (dotimes (i 250)
        (let ((t1 (string-trim " ,.;:()[]{}" s-punct))
              (t2 (string-left-trim " ,.;:()[]{}" s-punct))
              (t3 (string-trim uni-bag s-uni)))
          (setf acc (logand #xffffff (+ acc (length t1) (length t2) (length t3)
                                        (char-code (char t1 0)) (char-code (char t3 0)))))))
      acc)))

;; 4.5 parse-integer on space-padded decimal, signed hex, and wide string with :junk-allowed t
(let ((s-pad (bstr14 "   987654321   "))
      (s-hex (bstr14 "-1a2b3c4d5e6f"))
      (s-wjunk (wstr14 "  -4829103xyz")))
  (row14 "str14/parse-integer-padded-double-try-signed-hex-and-wide-junk" 150
    (let ((acc 0))
      (dotimes (i 300)
        (multiple-value-bind (v1 p1) (parse-integer s-pad)
          (multiple-value-bind (v2 p2) (parse-integer s-hex :radix 16)
            (multiple-value-bind (v3 p3) (parse-integer s-wjunk :junk-allowed t)
              (setf acc (logand #xffffff (+ acc (logand v1 #xffff) p1
                                            (ldb (byte 16 12) (abs v2)) p2
                                            (logand (abs v3) #xffff) p3)))))))
      acc)))

;; 4.6 Character predicates & case conversion on high Unicode (>= #x600)
(let ((hi-str (make-array 64 :element-type 'character)))
  (dotimes (i 64)
    ;; Mix Greek Extended (#x1f00..), Fullwidth Latin (#xff21..#xff5a), and CJK (#x4e00..)
    (setf (char hi-str i)
          (code-char (case (logand i 3)
                       (0 (+ #x1f00 (mod i 16)))
                       (1 (+ #xff21 (mod i 26)))
                       (2 (+ #xff41 (mod i 26)))
                       (3 (+ #x4e00 (mod i 32)))))))
  (row14 "str14/char-predicates-and-case-high-unicode" 120
    (let ((acc 0))
      (dotimes (r 20)
        (dotimes (i 64)
          (let ((c (char hi-str i)))
            (when (alpha-char-p c) (incf acc))
            (when (upper-case-p c) (incf acc 2))
            (when (both-case-p c) (incf acc 4))
            (let ((u (char-upcase c))
                  (d (char-downcase c)))
              (when (char-equal u d) (incf acc))
              (setf acc (logand #xffffff (+ acc (char-code u) (char-code d))))))))
      acc)))

;; 4.7 Higher-order char-equal / char-not-equal / char-lessp and digit-char-p
(let ((s1 (bstr14 "AbCdEfGhIjKlMnOpQrStUvWxYz0123456789AbCdEfGhIjKlMnOpQrStUvWxYz"))
      (s2 (bstr14 "abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"))
      (f-eq #'char-equal)
      (f-ne #'char-not-equal)
      (f-lt #'char-lessp)
      (f-dig #'digit-char-p))
  (row14 "str14/char-ho-cmp-not-equal-and-digit-char-p" 80
    (let ((acc 0))
      (dotimes (r 25)
        (let ((d (count-if f-dig s1))
              (mm (or (mismatch s1 s2 :test f-eq) 0)))
          (incf acc (+ d mm)))
        (dotimes (i 50)
          (let ((c1 (char s1 i))
                (c2 (char s2 (+ i 1)))
                (c3 (char s1 (+ i 2))))
            (when (funcall f-eq c1 (char s2 i)) (incf acc))
            (when (funcall f-ne c1 c2 c3) (incf acc))
            (when (funcall f-lt c1 c2) (incf acc)))))
      (logand #xffffff acc))))

;; 4.8 character coercion on displaced/adjustable 1-char strings + make-string with runtime size & dynamic :element-type
(let* ((backing (bstr14 "ABCDEFGHIJKLMNOPQRSTUVWXYZ"))
       (d1 (make-array 1 :element-type 'base-char :displaced-to backing :displaced-index-offset 5))
       (a1 (make-array 1 :element-type 'character :adjustable t :fill-pointer 1 :initial-element #\Z)))
  (row14 "str14/char-coercion-disp-and-make-string-dyn-et-size" 80
    (let ((acc 0)
          (et1 'base-char)
          (et2 'character))
      (dotimes (i 400)
        (let* ((n (+ 20 (logand (+ i s) 31)))
               (c1 (character d1))
               (c2 (character a1))
               (ms1 (make-string n :element-type et1 :initial-element c1))
               (ms2 (make-string n :element-type et2 :initial-element c2)))
          (setf acc (logand #xffffff (+ acc (char-code (char ms1 0))
                                        (char-code (char ms2 (1- n))))))))
      acc)))

;;; ============================================================================
;;; 5. NUM14 — Numerics, Complex, Rounding, Byte Fields & Bignums (7 benchmarks)
;;; ============================================================================

;; 5.1 3-argument float/ratio order comparisons & equality (<= 0.0d0 x 1.0d0, < a b c, = a b c)
(row14 "num14/3arg-float-order-cmp-and-eq" 150
  (let ((hits 0))
    (declare (type fixnum hits))
    (dotimes (i 2000)
      (let ((x (* 0.0005d0 (float (+ i s) 1.0d0)))
            (y (* 0.0005f0 (float (+ i s) 1.0f0))))
        (declare (type double-float x) (type single-float y))
        (when (<= 0.0d0 x 0.75d0) (incf hits))
        (when (< -1.0d0 x 0.5d0 2.0d0) (incf hits))
        (when (<= 0.0f0 y 0.75f0) (incf hits))
        (when (= x x (+ x 0.0d0)) (incf hits))
        (when (> 2.0d0 x 0.1d0) (incf hits))))
    hits))

;; 5.2 Dynamic bytespec & high position (>= 32) ldb / ldb-test / mask-field / dpb / deposit-field
(row14 "num14/dyn-bytespec-high-pos-ldb-dpb" 80
  (let ((acc 0))
    (dotimes (i 2000)
      (let* ((pos (+ 32 (logand (+ i s) 15)))
             (sz  (+ 12 (logand i 15)))
             (bs  (byte sz pos))
             (x   (+ (ash (+ i 17) 36) (* i 131) s))
             (v1  (ldb bs x))
             (v2  (dpb (logxor v1 #x55) bs x))
             (v3  (mask-field bs v2))
             (v4  (deposit-field v3 (byte 16 (+ 34 (logand i 7))) x)))
        (when (ldb-test bs v4) (incf acc))
        (setf acc (logand #xffffff (+ acc (ldb (byte 20 32) v4) (logand v1 #xffff))))))
    acc))

;; 5.3 scale-float with dynamic exponent k and large exponents (|k| > 500)
(row14 "num14/scale-float-dyn-k-and-large-exp" 120
  (let ((acc 0.0d0))
    (declare (type double-float acc))
    (dotimes (i 2000)
      (let* ((k (- (logand (+ i s) 31) 16))
             (x (+ 1.25d0 (* 0.001d0 (float i 1.0d0))))
             (y (scale-float x k))
             (big (scale-float x 600))
             (back (scale-float big -600))
             (sf (scale-float 1.5f0 k)))
        (declare (type fixnum k) (type double-float x y big back) (type single-float sf))
        (incf acc (+ (* 0.0001d0 y) back (float sf 1.0d0)))))
    (fdigest14 acc)))

;; 5.4 (complex single-float) trig/hyperbolic & mixed-type 2-arg atan
(row14 "num14/complex-sfloat-trig-and-2arg-atan-mixed" 40
  (let ((acc 0.0d0))
    (dotimes (i 600)
      (let* ((re (+ 0.1f0 (* 0.001f0 (float (+ i s) 1.0f0))))
             (im (- 0.2f0 (* 0.0005f0 (float i 1.0f0))))
             (z (complex re im))
             (s1 (sin z))
             (c1 (cos z))
             (sh (sinh z))
             (ch (cosh z))
             (a1 (atan (float re 1.0d0) (+ 1 (logand i 15))))
             (a2 (atan re (+ 1.0d0 (* 0.01d0 i)))))
        (incf acc (+ (float (+ (realpart s1) (imagpart c1) (realpart sh) (imagpart ch)) 1.0d0)
                     a1 a2))))
    (fdigest14 acc)))

(declaim (notinline r14-fold-cpx))
(defun r14-fold-cpx (p)
  (logand #xffffff (+ (fold14 (realpart p)) (fold14 (imagpart p)))))

;; 5.5 (complex fixnum)/(complex ratio) add/sub and Gaussian (expt #c(a b) 72)
(row14 "num14/complex-rational-add-sub-and-big-expt" 40
  (let ((acc 0))
    (dotimes (i 300)
      (let* ((z1 (complex (+ i s 1) (- i 50)))
             (z2 (complex (+ (* i 2) 3) (+ s 7)))
             (z3 (+ z1 z2))
             (z4 (- z3 z2))
             (r1 (complex (/ (+ i 1) 7) (/ (+ s 3) 11)))
             (r2 (complex (/ (+ i 5) 13) (/ (+ s 1) 5)))
             (r3 (+ r1 r2))
             (r4 (- r3 r1)))
        (setf acc (logand #xffffff (+ acc (realpart z4) (imagpart z4)
                                      (numerator (realpart r4)) (denominator (imagpart r4)))))))
    (dotimes (i 25)
      (let ((p (expt (complex (+ 2 (logand (+ i s) 3)) (+ 1 (logand i 3))) 72)))
        (setf acc (logand #xffffff (+ acc (r14-fold-cpx p))))))
    acc))

;; 5.6 realpart, imagpart, conjugate, complex constructor & (float x 1.0d0) on ratios/ints
(row14 "num14/conjugate-imagpart-realpart-and-float-dfloat-proto" 100
  (let ((acc 0.0d0)
        (rats (make-array 64)))
    (dotimes (i 64)
      (setf (svref rats i) (/ (+ (* i 17) 3) (+ (* i 13) 7))))
    (dotimes (i 1500)
      (let* ((r (svref rats (logand (+ i s) 63)))
             (df (float r 1.0d0))
             (di (float (+ i s) 1.0d0))
             (z (complex df (* -0.5d0 di)))
             (zc (conjugate z)))
        (incf acc (+ (realpart zc) (imagpart zc) (realpart df) (imagpart df)))))
    (fdigest14 acc)))

;; 5.7 Large bignum isqrt (> 8064 bits) and 1-arg / 3-arg bignum gcd & lcm
(let ((big1 (+ (ash 1 9000) (* 123456789 (ash 1 4500)) 987654321))
      (b-a (+ (ash 1 180) 12345678901234567))
      (b-b (+ (ash 1 170) 98765432109876543))
      (b-c (+ (ash 1 160) 55555555555555555)))
  (row14 "num14/bignum-isqrt-large-and-3arg-gcd-lcm" 15
    (let ((acc 0))
      (dotimes (i 6)
        (let ((sq (isqrt (+ big1 (* i 1000003) s))))
          (setf acc (logand #xffffff (+ acc (fold14 sq))))))
      (dotimes (i 200)
        (let* ((a (+ b-a (* i 97) s))
               (b (+ b-b (* i 53)))
               (c (+ b-c (* i 29)))
               (g1 (gcd a))
               (l1 (lcm b))
               (g3 (gcd a b c))
               (l3 (lcm (+ #x10000000000000000 i s) (+ #x10000000000000003 (* i 3)) (+ #x10000000000000007 (* i 5)))))
          (setf acc (logand #xffffff (+ acc (fold14 g1) (fold14 l1) (fold14 g3) (fold14 l3))))))
      acc)))

;;; ============================================================================
;;; 6. SEQ14 — Sequences (8 benchmarks)
;;; ============================================================================

;; 6.1 search with :from-end t (base-string, u8, list) & typed numeric vector with :test #'=
(let* ((hay-str (bstr14 (concatenate 'string
                                     "alpha-beta-gamma-delta-epsilon-zeta-eta-theta-"
                                     "needle-here-and-more-padding-text-0123456789-"
                                     "alpha-beta-gamma-delta-epsilon-needle-here-end")))
       (pat-str (bstr14 "needle-here"))
       (hay-u8 (make-array 256 :element-type '(unsigned-byte 8) :initial-element 1))
       (pat-u8 (make-array 6 :element-type '(unsigned-byte 8) :initial-contents '(9 8 7 6 5 4)))
       (hay-f64 (make-array 256 :element-type 'double-float :initial-element 0.0d0))
       (pat-f64 (make-array 4 :element-type 'double-float :initial-contents '(10.0d0 20.0d0 30.0d0 40.0d0)))
       (hay-lst (loop for i below 120 collect (mod i 25)))
       (pat-lst '(10 11 12 13)))
  (dotimes (i 256)
    (setf (aref hay-u8 i) (mod (* i 7) 100)
          (aref hay-f64 i) (float (mod i 50) 1.0d0)))
  (dotimes (j 6) (setf (aref hay-u8 (+ 180 j)) (aref pat-u8 j)))
  (dotimes (j 4) (setf (aref hay-f64 (+ 190 j)) (aref pat-f64 j)))
  (row14 "seq14/search-from-end-and-numeric-eq-typed" 40
    (let ((acc 0))
      (dotimes (i 40)
        (setf acc (logand #xffffff
                          (+ acc
                             (or (search pat-str hay-str :from-end t) 0)
                             (or (search pat-u8 hay-u8 :from-end t) 0)
                             (or (search pat-f64 hay-f64 :test #'=) 0)
                             (or (search pat-lst hay-lst :from-end t) 0)))))
      acc)))

;; 6.2 mismatch on displaced vectors, c128 vectors, u2 vectors, and typed f64 with :test #'=
(let* ((base-f64 (make-array 512 :element-type 'double-float :initial-element 0.0d0))
       (disp-a (make-array 256 :element-type 'double-float :displaced-to base-f64 :displaced-index-offset 16))
       (disp-b (make-array 256 :element-type 'double-float :displaced-to base-f64 :displaced-index-offset 16))
       (vc1 (make-array 128 :element-type '(complex double-float) :initial-element #C(1.0d0 2.0d0)))
       (vc2 (make-array 128 :element-type '(complex double-float) :initial-element #C(1.0d0 2.0d0)))
       (vu1 (make-array 256 :element-type '(unsigned-byte 2) :initial-element 2))
       (vu2 (make-array 256 :element-type '(unsigned-byte 2) :initial-element 2)))
  (dotimes (i 512) (setf (aref base-f64 i) (* 0.5d0 i)))
  (setf (aref vc2 110) #C(1.0d0 3.0d0)
        (aref vu2 220) 1)
  (row14 "seq14/mismatch-displaced-c128-and-numeric-eq" 25
    (let ((acc 0))
      (dotimes (i 60)
        (setf acc (logand #xffffff
                          (+ acc
                             (or (mismatch disp-a disp-b) 256)
                             (or (mismatch disp-a disp-b :test #'=) 256)
                             (or (mismatch vc1 vc2) 0)
                             (or (mismatch vu1 vu2) 0)))))
      acc)))

;; 6.3 remove-if-not / delete-if-not on u64, s64, c128, and c64 vectors
(let ((vu64 (make-array 256 :element-type '(unsigned-byte 64) :initial-element 0))
      (vs64 (make-array 256 :element-type '(signed-byte 64) :initial-element 0))
      (vc128 (make-array 128 :element-type '(complex double-float) :initial-element #C(0.0d0 0.0d0)))
      (vc64 (make-array 128 :element-type '(complex single-float) :initial-element #C(0.0f0 0.0f0))))
  (dotimes (i 256)
    (setf (aref vu64 i) (+ #x1000000000000000 (* i 97))
          (aref vs64 i) (- (* i 1000000007) 128000000000)))
  (dotimes (i 128)
    (setf (aref vc128 i) (complex (float (- i 64) 1.0d0) (float i 1.0d0))
          (aref vc64 i) (complex (float (- i 64) 1.0f0) (float i 1.0f0))))
  (row14 "seq14/remove-delete-if-not-u64-s64-c128" 60
    (let* ((r1 (remove-if-not (lambda (x) (zerop (logand x 1))) vu64))
           (r2 (delete-if-not #'plusp (copy-seq vs64)))
           (r3 (remove-if-not (lambda (z) (> (realpart z) 0.0d0)) vc128))
           (r4 (remove-if-not (lambda (z) (> (realpart z) 0.0f0)) vc64)))
      (logand #xffffff (+ (length r1) (length r2) (length r3) (length r4)
                          (ldb (byte 12 0) (aref r1 (logand s 31)))
                          (logand #xfff (aref r2 (logand s 31))))))))

;; 6.4 Non-destructive substitute on vectors, plus :key, :test #'equal, and :test-not
(let ((vf (make-array 256 :element-type 'double-float :initial-element 0.0d0))
      (vs (make-array 128))
      (vp (make-array 128)))
  (dotimes (i 256) (setf (aref vf i) (float (mod i 8) 1.0d0)))
  (dotimes (i 128)
    (setf (svref vs i) (if (zerop (mod i 5)) "hit" "miss")
          (svref vp i) (cons (mod i 7) i)))
  (row14 "seq14/substitute-vec-key-equal-and-test-not" 80
    (let* ((a (substitute 9.5d0 3.0d0 vf))
           (b (substitute "REPL" "hit" vs :test #'equal))
           (c (substitute '(:x . 0) 2 vp :key #'car))
           (d (substitute 0.0d0 3.0d0 vf :test-not #'=)))
      (logand #xffffff (+ (truncate (aref a 3)) (length (svref b 5))
                          (if (eq (car (svref c 2)) :x) 1 0)
                          (truncate (aref d 3)))))))

;; 6.5 replace cross-type (sv <-> u64/c128/bit) and narrow adjustable vector
(let ((sv-u64 (make-array 256 :initial-element 0))
      (vu64 (make-array 256 :element-type '(unsigned-byte 64) :initial-element 0))
      (sv-c128 (make-array 128 :initial-element #C(0.0d0 0.0d0)))
      (vc128 (make-array 128 :element-type '(complex double-float) :initial-element #C(1.0d0 2.0d0)))
      (adj-n (make-array 256 :element-type '(unsigned-byte 15) :adjustable t :fill-pointer 256 :initial-element 1))
      (src-n (make-array 256 :element-type '(unsigned-byte 15) :initial-element 7)))
  (dotimes (i 256)
    (setf (svref sv-u64 i) (+ #x2000000000000000 (* i 17))
          (aref src-n i) (logand (* i 13) #x7fff)))
  (dotimes (i 128)
    (setf (svref sv-c128 i) (complex (float i 1.0d0) (float (- i) 1.0d0))))
  (row14 "seq14/replace-cross-type-u64-c128-and-narrow-adj" 120
    (replace vu64 sv-u64)
    (replace sv-u64 vu64 :start1 16 :end1 240 :start2 16 :end2 240)
    (replace vc128 sv-c128)
    (replace adj-n src-n)
    (logand #xffffff (+ (ldb (byte 16 0) (aref vu64 (+ 16 s)))
                        (fdigest14 (realpart (aref vc128 (logand s 63))))
                        (aref adj-n (+ 16 s))))))

;; 6.6 concatenate to 'list & typed vectors, plus make-sequence with constant type spec
(let ((v1 (make-array 64 :element-type 'double-float :initial-element 1.25d0))
      (v2 (make-array 64 :element-type 'double-float :initial-element 2.5d0))
      (b1 (make-array 64 :element-type '(unsigned-byte 8) :initial-element 7))
      (b2 (make-array 64 :element-type '(unsigned-byte 8) :initial-element 11)))
  (row14 "seq14/concatenate-list-typed-and-make-sequence" 100
    (let* ((l1 (concatenate 'list b1 b2))
           (vf (concatenate '(vector double-float) v1 v2))
           (vb (make-sequence '(vector (unsigned-byte 8)) 128 :initial-element (logand s 255)))
           (vd (make-sequence '(vector double-float) 64 :initial-element 0.5d0)))
      (logand #xffffff (+ (length l1) (car l1) (truncate (aref vf 100))
                          (aref vb 50) (truncate (* 2 (aref vd 10))))))))

;; 6.7 stable-sort with :key on vectors/lists, custom pred on strings & c128
(let ((base-pairs (coerce (loop for i below 96 collect (cons (mod (* i 37) 96) i)) 'vector))
      (base-str (bstr14 "zyxwvutsrqponmlkjihgfedcbaZYXWVUTSRQPONMLKJIHGFEDCBA9876543210"))
      (base-c128 (make-array 64 :element-type '(complex double-float) :initial-element #C(0.0d0 0.0d0))))
  (dotimes (i 64)
    (setf (aref base-c128 i) (complex (float (mod (* i 29) 64) 1.0d0) (float i 1.0d0))))
  (row14 "seq14/stable-sort-key-and-custom-pred-str-c128" 40
    (let* ((v1 (stable-sort (copy-seq base-pairs) #'< :key #'car))
           (l1 (stable-sort (loop for i below 64 collect (cons (mod (* i 23) 64) i)) #'< :key #'car))
           (s1 (stable-sort (copy-seq base-str) (lambda (a b) (char> a b))))
           (c1 (stable-sort (copy-seq base-c128) (lambda (a b) (< (realpart a) (realpart b))))))
      (logand #xffffff (+ (cdr (svref v1 (logand s 63)))
                          (cdr (nth (logand s 31) l1))
                          (char-code (char s1 (logand s 31)))
                          (truncate (imagpart (aref c1 (logand s 63)))))))))

;; 6.8 remove-duplicates on sparse fixnum list & custom :test / :test-not list
(let ((sparse-list (loop for i below 120 collect (* (mod i 40) 1000003)))
      (pair-list (loop for i below 40 collect (cons (mod i 12) i))))
  (row14 "seq14/remove-duplicates-sparse-fixnum-and-custom-test" 50
    (let* ((r1 (remove-duplicates sparse-list))
           (r2 (remove-duplicates pair-list :test (lambda (a b) (= (car a) (car b)))))
           (r3 (remove-duplicates (subseq sparse-list 0 36) :test-not #'/=)))
      (logand #xffffff (+ (length r1) (* 7 (length r2)) (* 13 (length r3))
                          (logand #xffff (car r1)) (cdr (car r2)))))))

;;; ============================================================================
;;; 7. LIST14 — Lists (7 benchmarks)
;;; ============================================================================

;; 7.1 adjoin early-hit on long list (O(1) vs O(N) proper-list tail walk) + :test #'equal :key #'car
(let ((long-list (loop for i below 400 collect i))
      (alist-eq (loop for i below 64 collect (cons (format nil "k~D" i) i))))
  (row14 "list14/adjoin-early-hit-proper-check-and-key-test" 200
    (let ((acc 0))
      (dotimes (i 120)
        (let ((r1 (adjoin (logand i 3) long-list))
              (r2 (adjoin '("k3" . 99) alist-eq :test #'equal :key #'car)))
          (setf acc (logand #xffffff (+ acc (car r1) (cdar r2))))))
      acc)))

;; 7.2 subsetp with small list1 against medium list2 & :test #'equal / :key
(let ((small1 '("k5" "k19" "k31"))
      (big2 (loop for i below 64 collect (format nil "k~D" i)))
      (al1 (loop for i below 12 collect (cons i (* i 2))))
      (al2 (loop for i below 14 collect (cons i (* i 3)))))
  (row14 "list14/subsetp-kw-small-list1-and-sparse-strings" 60
    (let ((hits 0))
      (dotimes (i 80)
        (when (subsetp small1 big2 :test #'equal) (incf hits))
        (when (subsetp al1 al2 :key #'car) (incf hits))
        (when (subsetp '(1 3 5) '(1 2 3 4 5 6 7 8 9 10) :test-not #'/=) (incf hits)))
      hits)))

;; 7.3 subst / nsubst / subst-if-not / nsubst-if-not with :key and :test #'equal
(let ((template '((("a" . 1) ("b" . 2)) (("c" . 3) ("a" . 4)) (("d" . 5) ("b" . 6)))))
  (row14 "list14/subst-nsubst-key-equal-and-test-not" 80
    (let ((acc 0))
      (dotimes (i 30)
        (let* ((t1 (subst '("Z" . 9) "a" template :test #'equal :key (lambda (x) (if (consp x) (car x) x))))
               (t2 (nsubst 99 2 (copy-tree template)))
               (t3 (subst-if-not 0 (lambda (x) (not (and (integerp x) (= x 4)))) template))
               (t4 (nsubst-if-not 7 (lambda (x) (not (and (integerp x) (= x 5)))) (copy-tree template))))
          (setf acc (logand #xffffff (+ acc (cdar (car t1)) (cdadr (car t2))
                                        (cdadr (cadr t3)) (cdar (caddr t4)))))))
      acc)))

;; 7.4 6-list mapcar / mapc / maplist / mapcon with dynamic function variable
(let ((l1 (loop for i below 64 collect (+ i 1)))
      (l2 (loop for i below 64 collect (+ i 2)))
      (l3 (loop for i below 64 collect (+ i 3)))
      (l4 (loop for i below 64 collect (+ i 4)))
      (l5 (loop for i below 64 collect (+ i 5)))
      (l6 (loop for i below 64 collect (+ i 6)))
      (f6 (lambda (a b c d e f) (+ a b c d e f)))
      (fl (lambda (a b) (list (+ (car a) (car b))))))
  (row14 "list14/mapcar-mapc-6lists-and-maplist-mapcon-dyn" 80
    (let ((acc 0))
      (let ((r1 (mapcar f6 l1 l2 l3 l4 l5 l6)))
        (mapc (lambda (a b c d e f) (incf acc (+ a b c d e f))) l1 l2 l3 l4 l5 l6)
        (let ((r2 (maplist (lambda (a b) (+ (car a) (car b))) l1 l2))
              (r3 (mapcon fl l1 l2)))
          (setf acc (logand #xffffff (+ acc (car r1) (car r2) (car r3) (length r3))))))
      acc)))

;; 7.5 member / assoc / rassoc with literal lambda & user-defined :key / :test
(defun r14-key-fn (x) (if (consp x) (car x) x))
(let ((lst (loop for i below 64 collect (cons i (* i 7))))
      (alst (loop for i below 64 collect (cons (cons i (+ i 1)) (* i 11)))))
  (row14 "list14/member-assoc-lambda-and-user-key-test" 120
    (let ((acc 0))
      (dotimes (i 64)
        (let* ((target (logand (+ i s) 63))
               (m1 (member target lst :key (lambda (x) (car x))))
               (m2 (member target lst :key #'r14-key-fn :test (lambda (a b) (= a b))))
               (a1 (assoc target alst :key (lambda (k) (car k))))
               (r1 (rassoc (* target 11) alst :test (lambda (a b) (= a b)))))
          (setf acc (logand #xffffff (+ acc (cdar m1) (cdar m2) (cdr a1) (caar r1))))))
      acc)))

;; 7.6 ldiff, tailp, nbutlast (n=1 and n=5), and pairlis
(let* ((base (loop for i below 80 collect i))
       (tail (nthcdr 60 base))
       (ks (loop for i below 32 collect i))
       (vs (loop for i below 32 collect (* i 3))))
  (row14 "list14/ldiff-tailp-nbutlast-and-pairlis" 120
    (let ((acc 0))
      (dotimes (i 30)
        (let* ((d1 (ldiff base tail))
               (tp (if (tailp tail base) 1 0))
               (nb1 (nbutlast (copy-list base)))
               (nb5 (nbutlast (copy-list base) 5))
               (pl (pairlis ks vs)))
          (setf acc (logand #xffffff (+ acc (length d1) tp (length nb1) (length nb5) (cdar pl))))))
      acc)))

;; 7.7 Deep copy-tree, (setf nth), and (last list 0) / (last list 12)
(let ((deep-tree (labels ((mk (d v)
                            (if (<= d 0) v (cons (mk (1- d) v) (mk (1- d) (+ v 1))))))
                   (mk 7 1)))
      (work-list (loop for i below 96 collect i)))
  (row14 "list14/copy-tree-deep-setf-nth-and-last-n" 100
    (let ((cp (copy-tree deep-tree))
          (acc 0))
      (dotimes (i 64)
        (let ((idx (logand (+ i s) 63)))
          (setf (nth idx work-list) (+ idx s))
          (incf acc (nth idx work-list))))
      (dotimes (i 60)
        (let ((l0 (last work-list 0))
              (l12 (last work-list 12)))
          (incf acc (+ (if (null l0) 1 0) (car l12)))))
      (logand #xffffff (+ acc (do ((x cp (car x))) ((atom x) x)))))))

;;; ============================================================================
;;; 8. CLOS14 — CLOS, Method Combinations, Conditions & Types (7 benchmarks)
;;; ============================================================================

(eval-when (:compile-toplevel :load-toplevel :execute)
  (define-method-combination r14-sum-comb ()
    ((primary () :required t))
    `(let ((acc 0))
       ,@(mapcar (lambda (m) `(incf acc (call-method ,m))) primary)
       acc)))

(defclass r14-base ()
  ((x :initarg :x :initform 1 :accessor r14-x)
   (y :initarg :y :initform 2 :accessor r14-y)))

(defclass r14-sub (r14-base)
  ((z :initarg :z :initform 3 :accessor r14-z)))

(defclass r14-sub2 (r14-sub)
  ((w :initarg :w :initform 4 :accessor r14-w)))

(defgeneric r14-mc-plus (obj &key bias)
  (:method-combination +))
(defmethod r14-mc-plus + ((o r14-base) &key (bias 0)) (+ (r14-x o) bias))
(defmethod r14-mc-plus + ((o r14-sub) &key (bias 0)) (+ (r14-y o) (* bias 2)))
(defmethod r14-mc-plus + ((o r14-sub2) &key (bias 0))
  (declare (ignore bias))
  (+ (r14-z o) (r14-w o)))

(defgeneric r14-mc-long (obj)
  (:method-combination r14-sum-comb))
(defmethod r14-mc-long ((o r14-base)) (r14-x o))
(defmethod r14-mc-long ((o r14-sub)) (* 2 (r14-y o)))
(defmethod r14-mc-long ((o r14-sub2)) (* 3 (r14-z o)))

;; 8.1 Non-standard method combination (+ with &key) & long-form define-method-combination
(let ((o1 (make-instance 'r14-sub2 :x 5 :y 7 :z 11 :w 13)))
  (row14 "clos14/non-standard-mc-key-and-long-form-dmc" 60
    (let ((acc 0))
      (dotimes (i 500)
        (setf acc (logand #xffffff (+ acc
                                      (r14-mc-plus o1 :bias (logand (+ i s) 15))
                                      (r14-mc-long o1)))))
      acc)))

(defgeneric r14-key-ba (obj &key scale offset))
(defmethod r14-key-ba :before ((o r14-base) &key (scale 1) (offset 0))
  (declare (ignore offset))
  (setf (r14-x o) (logand #xfff (+ (r14-x o) scale))))
(defmethod r14-key-ba ((o r14-sub) &key (scale 1) (offset 0))
  (+ (* (r14-x o) scale) (r14-y o) offset))
(defmethod r14-key-ba :after ((o r14-sub) &key (scale 1) (offset 0))
  (declare (ignore scale))
  (setf (r14-y o) (logand #xfff (+ (r14-y o) offset 1))))

;; 8.2 Generic function with &key + :before / :after checked effective method
(let ((o2 (make-instance 'r14-sub :x 3 :y 5 :z 7)))
  (row14 "clos14/gf-key-before-after-checked-emf" 60
    (let ((acc 0))
      (dotimes (i 500)
        (setf acc (logand #xffffff (+ acc (r14-key-ba o2 :scale 2 :offset (logand (+ i s) 7))))))
      acc)))

;; 8.3 Dynamic subtypep on freshly consed compound specs (and, not, cons, simple-array, complex)
(let ((ets '(double-float single-float (unsigned-byte 8) fixnum bit character)))
  (row14 "clos14/subtypep-dynamic-and-not-cons-array" 40
    (let ((acc 0))
      (dotimes (i 100)
        (let* ((et (nth (mod (+ i s) 6) ets))
               (t1 (list 'simple-array et '(*)))
               (t2 (list 'array et '(*)))
               (t3 (list 'and 'integer (list 'not (list 'eql 0))))
               (t4 (list 'cons et 'list))
               (t5 (list 'complex 'double-float)))
          (when (subtypep t1 t2) (incf acc))
          (when (subtypep t3 'rational) (incf acc 2))
          (when (subtypep t4 'cons) (incf acc 4))
          (when (subtypep t5 'number) (incf acc 8))
          (unless (subtypep t2 t1) (incf acc 16))))
      acc)))

;; 8.4 Muffled warn, multi-clause restart-case, with-simple-restart, and compute-restarts
(define-condition r14-warn (warning) ((code :initarg :code :reader r14-warn-code)))
(row14 "clos14/warn-muffled-and-multi-clause-restart-case" 40
  (let ((acc 0))
    (dotimes (i 250)
      (handler-bind ((r14-warn (lambda (c)
                                 (incf acc (r14-warn-code c))
                                 (muffle-warning c))))
        (warn 'r14-warn :code (logand (+ i s) 31)))
      (let ((v (restart-case
                   (with-simple-restart (r14-skip "skip")
                     (if (zerop (logand i 7))
                         (invoke-restart 'r14-use (+ i 3))
                         (+ i (length (compute-restarts)))))
                 (r14-use (x) (+ x 10))
                 (r14-alt (x) (+ x 20))
                 (r14-zero () 0))))
        ;; Normalize compute-restarts length across impls by masking out only deterministic branches
        (setf acc (logand #xffffff (+ acc (if (zerop (logand i 7)) v (logand i 31)))))))
    acc))

;; 8.5 Multi-clause handler-case & :no-error clause
(define-condition r14-err-a (error) ((v :initarg :v :reader r14-err-v)))
(define-condition r14-err-b (error) ((v :initarg :v :reader r14-err-v)))
(row14 "clos14/handler-case-multi-clause-and-no-error" 60
  (let ((acc 0))
    (dotimes (i 400)
      (let ((r1 (handler-case
                    (if (zerop (logand i 15))
                        (error 'r14-err-a :v (+ i s))
                        (values (+ i 1) (+ i 2)))
                  (r14-err-a (e) (r14-err-v e))
                  (r14-err-b (e) (* 2 (r14-err-v e)))
                  (simple-error () 0)
                  (:no-error (a b) (+ a b)))))
        (setf acc (logand #xffffff (+ acc r1)))))
    acc))

;; 8.6 reinitialize-instance with :after method & dynamic keyword initargs
(defclass r14-reinit ()
  ((a :initarg :a :initform 0 :accessor r14-ri-a)
   (b :initarg :b :initform 0 :accessor r14-ri-b)
   (gen :initform 0 :accessor r14-ri-gen)))

(defmethod reinitialize-instance :after ((o r14-reinit) &key)
  (incf (r14-ri-gen o)))

(let ((ri (make-instance 'r14-reinit :a 1 :b 2)))
  (row14 "clos14/reinitialize-instance-after-and-dyn-keys" 40
    (let ((acc 0))
      (dotimes (i 400)
        (reinitialize-instance ri :a (+ i s) :b (* i 3))
        (setf acc (logand #xffffff (+ acc (r14-ri-a ri) (r14-ri-b ri) (r14-ri-gen ri)))))
      acc)))

;; 8.7 type-of, slot-exists-p (CLOS + struct), and dynamic coerce to (complex double-float)/double-float/list
(defstruct r14-se-st (a 1) (b 2) (c 3) (d 4))
(let ((obj (make-instance 'r14-sub2 :x 1 :y 2 :z 3 :w 4))
      (st  (make-r14-se-st))
      (vec (make-array 8 :element-type 'double-float :initial-element 1.0d0))
      (tc1 '(complex double-float))
      (tc2 '(complex single-float))
      (tc3 'double-float)
      (tc4 'list))
  (row14 "clos14/type-of-and-slot-exists-p-and-dyn-coerce-complex" 80
    (let ((acc 0))
      (dotimes (i 300)
        (let ((t1 (type-of (+ i 100)))
              (t2 (type-of vec))
              (t3 (type-of obj)))
          (when (typep (+ i 100) t1) (incf acc))
          (when (typep vec t2) (incf acc))
          (when (typep obj t3) (incf acc)))
        (when (slot-exists-p obj 'z) (incf acc))
        (unless (slot-exists-p obj 'missing-slot) (incf acc))
        (when (slot-exists-p st 'c) (incf acc))
        (let ((c1 (coerce (+ i s) tc1))
              (c2 (coerce (+ i 1) tc2))
              (d1 (coerce (+ i 2) tc3))
              (l1 (coerce vec tc4)))
          (setf acc (logand #xffffff (+ acc (truncate (realpart c1))
                                        (truncate (realpart c2))
                                        (truncate d1) (length l1))))))
      acc)))

;;; ============================================================================
;;; 9. HASH14 — Hash Tables, Plists, Symbols & Packages (7 benchmarks)
;;; ============================================================================

;; 9.1 Property lists: get, (setf get), remprop, getf, remf, get-properties
(let ((syms (make-array 16)))
  (dotimes (i 16) (setf (svref syms i) (make-symbol (format nil "P~D" i))))
  (row14 "hash14/get-setf-get-remprop-getf-remf-plist" 80
    (let ((acc 0)
          (pl nil))
      (dotimes (i 250)
        (let ((sym (svref syms (logand i 15))))
          (setf (get sym :a) (+ i s)
                (get sym :b) (* i 3)
                (get sym :c) (+ i 7))
          (incf acc (+ (get sym :a 0) (get sym :b 0) (get sym :c 0)))
          (when (zerop (logand i 3))
            (remprop sym :b))
          (setf pl (list :k1 i :k2 (+ i 1) :k3 (+ i 2) :k4 (+ i 3)))
          (incf acc (+ (getf pl :k3 0) (getf pl :k4 0)))
          (remf pl :k2)
          (multiple-value-bind (ind val tail) (get-properties pl '(:k2 :k3))
            (declare (ignore tail))
            (when ind (incf acc val)))))
      (logand #xffffff acc))))

;; 9.2 EQUAL hash table with 3-element cons lists, nested pairs, and long (>128) displaced strings
(let* ((ht (make-hash-table :test 'equal :size 256))
       (base (make-string 400 :element-type 'base-char :initial-element #\x))
       (list-keys (make-array 64))
       (str-keys (make-array 64)))
  (dotimes (i 400) (setf (char base i) (code-char (+ 65 (mod (* i 7) 26)))))
  (dotimes (i 64)
    (setf (svref list-keys i) (list (cons i (+ i 1)) (list 'tag i) (* i 3))
          (svref str-keys i) (make-array 160 :element-type 'base-char
                                             :displaced-to base :displaced-index-offset (* i 3)))
    (setf (gethash (svref list-keys i) ht) (+ i 100)
          (gethash (svref str-keys i) ht) (+ i 200)))
  (row14 "hash14/equal-ht-deep-cons-and-long-disp-string" 80
    (let ((acc 0))
      (dotimes (i 256)
        (let ((idx (logand (+ i s) 63)))
          (incf acc (gethash (svref list-keys idx) ht 0))
          (incf acc (gethash (svref str-keys idx) ht 0))))
      (logand #xffffff acc))))

;; 9.3 EQUALP hash table with f64/f32 vector keys, 1D adjustable/displaced strings, and complex keys
(let* ((ht (make-hash-table :test 'equalp :size 256))
       (f64-keys (make-array 48))
       (f32-keys (make-array 48))
       (adj-keys (make-array 48))
       (cpx-keys (make-array 48)))
  (dotimes (i 48)
    (let ((vf (make-array 8 :element-type 'double-float :initial-element (float i 1.0d0)))
          (vs (make-array 8 :element-type 'single-float :initial-element (float i 1.0f0)))
          (as (make-array 12 :element-type 'base-char :adjustable t :fill-pointer 12
                             :initial-contents (format nil "Key-~4,'0D-end" i)))
          (cx (complex (float i 1.0d0) (float (+ i 1) 1.0d0))))
      (setf (svref f64-keys i) vf (svref f32-keys i) vs
            (svref adj-keys i) as (svref cpx-keys i) cx
            (gethash vf ht) (+ i 1)
            (gethash vs ht) (+ i 100)
            (gethash as ht) (+ i 200)
            (gethash cx ht) (+ i 300))))
  (row14 "hash14/equalp-ht-f64-f32-1d-adj-and-mixed-num" 60
    (let ((acc 0))
      (dotimes (i 192)
        (let ((idx (mod (+ i s) 48)))
          (incf acc (gethash (svref f64-keys idx) ht 0))
          (incf acc (gethash (svref f32-keys idx) ht 0))
          (incf acc (gethash (svref adj-keys idx) ht 0))
          (incf acc (gethash (svref cpx-keys idx) ht 0))))
      (logand #xffffff acc))))

;; 9.4 sxhash on nested cons trees, pathnames, CLOS instances, packages, and ratios
(let ((tree1 '((a . (1 2 3)) (b . (4 5 (6 7))) (c . "hello")))
      (tree2 (copy-tree '((a . (1 2 3)) (b . (4 5 (6 7))) (c . "hello"))))
      (pn1 (make-pathname :directory '(:relative "src" "core") :name "hash" :type "lisp"))
      (pn2 (make-pathname :directory '(:relative "src" "core") :name "hash" :type "lisp"))
      (obj (make-instance 'r14-sub2 :x 1 :y 2 :z 3 :w 4))
      (pkg (find-package :cl-user))
      (rat 1234567/9876543))
  (row14 "hash14/sxhash-nested-cons-pathname-clos-and-ratio" 120
    (let ((ok 0))
      (dotimes (i 300)
        (let ((h1 (sxhash tree1)) (h2 (sxhash tree2))
              (hp1 (sxhash pn1))  (hp2 (sxhash pn2))
              (ho (sxhash obj))   (hpk (sxhash pkg))
              (hr (sxhash rat)))
          (when (and (>= h1 0) (= h1 h2)) (incf ok))
          (when (and (>= hp1 0) (= hp1 hp2)) (incf ok))
          (when (and (>= ho 0) (>= hpk 0) (>= hr 0)) (incf ok))))
      ok)))

;; 9.5 maphash with deletion + with-hash-table-iterator + rehash-size/threshold churn
(row14 "hash14/maphash-remhash-and-ht-iterator-churn" 40
  (let ((ht (make-hash-table :test 'eql :size 64 :rehash-size 1.5 :rehash-threshold 0.75))
        (acc 0))
    (dotimes (round 12)
      (dotimes (i 180)
        (setf (gethash (+ (* round 31) i) ht) (+ i s)))
      (maphash (lambda (k v)
                 (incf acc v)
                 (when (zerop (logand k 1)) (remhash k ht)))
               ht)
      (with-hash-table-iterator (next ht)
        (loop
          (multiple-value-bind (more k v) (next)
            (unless more (return))
            (setf acc (logand #xffffff (+ acc k v)))))))
    acc))

;; 9.6 find-all-symbols, do-all-symbols, and apropos-list over dedicated test packages
(let* ((p1 (or (find-package "R14-SYM-PKG-A") (make-package "R14-SYM-PKG-A" :use nil)))
       (p2 (or (find-package "R14-SYM-PKG-B") (make-package "R14-SYM-PKG-B" :use nil))))
  (dotimes (i 60)
    (let ((nm (format nil "R14UNIQUE-~2,'0D" i)))
      (intern nm p1)
      (when (evenp i) (intern nm p2))))
  (row14 "hash14/find-all-symbols-do-all-symbols-and-apropos" 12
    (let ((acc 0))
      (dotimes (i 10)
        (let ((found (find-all-symbols (format nil "R14UNIQUE-~2,'0D" (mod (+ i s) 60)))))
          (incf acc (length found))))
      (let ((ap (apropos-list "R14UNIQUE-2")))
        (incf acc (length ap)))
      (let ((cnt 0))
        (do-all-symbols (sym)
          (when (or (eq (symbol-package sym) p1) (eq (symbol-package sym) p2))
            (incf cnt)))
        (logand #xffffff (+ acc cnt))))))

;; 9.7 shadow, unexport, export, gentemp, and make-symbol on wide/displaced ASCII strings
(let* ((backing (wstr14 "ALPHA-BETA-GAMMA-DELTA-EPSILON-ZETA"))
       (disp-w (make-array 10 :element-type 'character :displaced-to backing :displaced-index-offset 6))
       (wide-a (wstr14 "SYMNAME-ASCII-WIDE")))
  (row14 "hash14/pkg-shadow-unexport-gentemp-and-wide-make-symbol" 30
    (let ((pkg (make-package (format nil "R14-TMP-PKG-~D" s) :use nil))
          (acc 0))
      (unwind-protect
           (progn
             (dotimes (i 40)
               (let ((sym (gentemp "R14T-" pkg)))
                 (export sym pkg)
                 (unexport sym pkg)
                 (incf acc (length (symbol-name sym)))))
             (dotimes (i 24)
               (let ((nm (format nil "SH-~D" i)))
                 (shadow nm pkg)
                 (incf acc (length (package-shadowing-symbols pkg)))))
             (dotimes (i 120)
               (let ((s1 (make-symbol disp-w))
                     (s2 (make-symbol wide-a)))
                 (setf acc (logand #xffffff (+ acc (length (symbol-name s1))
                                               (length (symbol-name s2))))))))
        (delete-package pkg))
      acc)))

;;; ============================================================================
;;; 10. IO14 — Format, Pretty-Printer, Reader, Streams & Pathnames (7 benchmarks)
;;; ============================================================================

;; 10.1 format ~R (English cardinal/ordinal, Roman) and ~? indirect formatting
(row14 "io14/format-roman-english-and-indirect-tilde-q" 30
  (let ((acc 0))
    (dotimes (i 60)
      (let* ((n (+ 1 (* i 37) s))
             (s1 (format nil "~R / ~:R / ~@R / ~:@R" n (+ 1 (mod n 99)) (+ 1 (mod n 1999)) (+ 1 (mod n 999))))
             (s2 (format nil "[~?]" "~A=~D,~X" (list "val" n n))))
        (setf acc (logand #xffffff (+ acc (sdigest14 (subseq s1 (position #\/ s1)))
                                      (if (> (length s1) 12) 1 0) (sdigest14 s2))))))
    acc))

;; 10.2 Dynamic long (>128 char) format control string & formatter fallback with ~R / ~F / ~T
(let ((long-ctrl (concatenate 'string
                              "header-record-payload-alpha-beta-gamma-delta-epsilon-zeta-eta-theta-"
                              "iota-kappa-lambda-mu-nu-xi-omicron-pi-rho-sigma: id=~D name=~A val=~,2F tag=~X"))
      (fmt-fn (formatter "item=~D (~@R) score=~,3F~24Ttag=~A")))
  (row14 "io14/format-dynamic-long-ctrl-and-formatter-fallback" 30
    (let ((acc 0))
      (dotimes (i 120)
        (let ((s1 (format nil long-ctrl (+ i s) "rec" (* 1.25d0 i) (+ i 100)))
              (s2 (with-output-to-string (out)
                    (funcall fmt-fn out (+ i 1) (+ 1 (mod (+ i s) 399)) (* 0.125d0 i) :ok))))
          (setf acc (logand #xffffff (+ acc (sdigest14 s1) (sdigest14 s2))))))
      acc)))

;; 10.3 pprint-fill, pprint-linear, pprint-tabular, and *print-pretty* T
(let ((items (loop for i below 24 collect (list i (* i i)))))
  (row14 "io14/pprint-fill-linear-tabular-and-print-pretty" 20
    (let ((acc 0))
      (dotimes (i 15)
        (let* ((*print-pretty* t)
               (*print-right-margin* 50)
               (s1 (with-output-to-string (out) (pprint-fill out items)))
               (s2 (with-output-to-string (out) (pprint-linear out (subseq items 0 10))))
               (s3 (with-output-to-string (out) (pprint-tabular out (subseq items 0 12) t nil 10))))
          ;; Read back printed lists to guarantee 100% identical checksums across COL/SBCL/CLISP
          (let ((r1 (read-from-string s1))
                (r2 (read-from-string s2))
                (r3 (read-from-string s3)))
            (setf acc (logand #xffffff (+ acc (length r1) (length r2) (length r3)
                                          (second (nth 10 r1)) (second (nth 5 r2))))))))
      acc)))

;; 10.4 write-to-string with :case :downcase/:capitalize, 2D array printing, and :level/:length
(let ((mat (make-array '(4 6) :initial-contents
                       '((1 2 3 4 5 6) (7 8 9 10 11 12) (13 14 15 16 17 18) (19 20 21 22 23 24))))
      (syms '(ALPHA-BETA GAMMA-DELTA EPSILON-ZETA THETA-IOTA))
      (tree '(a (b (c (d e f))) g h i j)))
  (row14 "io14/write-to-string-case-downcase-2d-array-and-level" 30
    (let ((acc 0)
          (c-down :downcase)
          (c-cap :capitalize))
      (dotimes (i 80)
        (let ((s1 (write-to-string mat))
              (s2 (write-to-string syms :case c-down))
              (s3 (write-to-string syms :case c-cap))
              (s4 (write-to-string tree :level 2 :length 3)))
          (setf acc (logand #xffffff (+ acc (sdigest14 s1) (sdigest14 s2)
                                        (sdigest14 s3) (sdigest14 s4))))))
      acc)))

;; 10.5 read-from-string on #2A, #S, #36R / #2R, and backquote forms
(defstruct r14-rd-pt (x 0) (y 0) (z 0))
(let ((s-a "#2A((1 2 3 4) (5 6 7 8) (9 10 11 12))")
      (s-s "#S(R14-RD-PT :X 11 :Y 22 :Z 33)")
      (s-r "(#2r10110101 #8r76543 #16r1a2b3c #36rZ9K)")
      (s-bq "`(let ((a ,x)) (list ,@ys (+ a ,z)))"))
  (row14 "io14/read-sharp-a-sharp-s-sharp-r-and-backquote" 30
    (let ((acc 0))
      (dotimes (i 80)
        (let ((a (read-from-string s-a))
              (p (read-from-string s-s))
              (r (read-from-string s-r))
              (q (read-from-string s-bq)))
          (setf acc (logand #xffffff (+ acc (aref a 2 3)
                                        (r14-rd-pt-x p) (r14-rd-pt-y p) (r14-rd-pt-z p)
                                        (first r) (fourth r)
                                        (if (consp q) 1 0))))))
      acc)))

;; 10.6 read-line on concatenated/echo/wide string-input streams, dynamic peek-char, fill-pointer output string
(let ((chunk1 (bstr14 (format nil "line-one-alpha~%line-two-beta~%line-three-gamma~%")))
      (chunk2 (bstr14 (format nil "line-four-delta~%line-five-epsilon~%")))
      (wlines (wstr14 (format nil "wide-αβγ-one~%wide-δεζ-two~%wide-ηθι-three~%")))
      (outbuf (make-array 64 :element-type 'character :adjustable t :fill-pointer 0)))
  (row14 "io14/read-line-compound-wide-and-fillptr-output-str" 40
    (let ((acc 0)
          (pt-skip t))
      (dotimes (i 40)
        (let* ((s1 (make-string-input-stream chunk1))
               (s2 (make-string-input-stream chunk2))
               (cs (make-concatenated-stream s1 s2))
               (ws (make-string-input-stream wlines)))
          (setf (fill-pointer outbuf) 0)
          (with-output-to-string (out outbuf)
            (loop for line = (read-line cs nil nil)
                  while line
                  do (write-string line out) (write-char #\| out))
            (loop
              (let ((ch (peek-char pt-skip ws nil nil)))
                (unless ch (return))
                (let ((wl (read-line ws nil nil)))
                  (write-string wl out) (write-char #\; out)))))
          (setf acc (logand #xffffff (+ acc (sdigest14 outbuf))))))
      acc)))

;; 10.7 merge-pathnames, enough-namestring, and multi-star wild physical translate-pathname
(let ((def-pn (make-pathname :directory '(:absolute "tmp" "work" "proj")))
      (rel-pn (make-pathname :directory '(:relative "sub" "mod") :name "util" :type "lisp"))
      (full-pn (make-pathname :directory '(:absolute "tmp" "work" "proj" "src" "core") :name "foo" :type "lisp"))
      (from-w (pathname "/src/**/mod-*-v*.lisp"))
      (to-w   (pathname "/out/**/bin-*-r*.fasl"))
      (src-p  (pathname "/src/a/b/mod-alpha-v42.lisp")))
  (row14 "io14/pathname-merge-enough-and-wild-phys-translate" 40
    (let ((acc 0))
      (dotimes (i 100)
        (let ((m (merge-pathnames rel-pn def-pn))
              (e (enough-namestring full-pn def-pn))
              (tr (translate-pathname src-p from-w to-w)))
          (setf acc (logand #xffffff (+ acc (sdigest14 (namestring m))
                                        (sdigest14 e)
                                        (sdigest14 (namestring tr)))))))
      acc)))

;;; ============================================================================
;;; 11. EVAL14 — Eval, Compile, Loop & Control Macros (7 benchmarks)
;;; ============================================================================

;; 11.1 eval of tagbody/go, do/do*, and labels loops
(row14 "eval14/eval-tagbody-do-and-labels-feval-interp" 20
  (let ((acc 0))
    (dotimes (i 12)
      (let* ((k0 (+ 10 (logand (+ i s) 7)))
             (r1 (eval `(let ((sum 0) (j 0))
                          (tagbody
                           lp (when (>= j ,k0) (go done))
                              (setq sum (+ sum j) j (+ j 1))
                              (go lp)
                           done)
                          sum)))
             (r2 (eval `(do ((j 0 (+ j 1))
                             (sum 0 (+ sum (* j 3))))
                            ((>= j ,k0) sum))))
             (r3 (eval `(labels ((tri (n acc)
                                   (if (<= n 0) acc (tri (- n 1) (+ acc n)))))
                          (tri ,k0 0)))))
        (setf acc (logand #xffffff (+ acc r1 r2 r3)))))
    acc))

;; 11.2 eval of small macrolet & symbol-macrolet forms
(row14 "eval14/eval-macrolet-and-symbol-macrolet-jit-overhead" 20
  (let ((acc 0))
    (dotimes (i 15)
      (let* ((a (+ i s 3))
             (r1 (eval `(macrolet ((add3 (x y z) `(+ ,x ,y ,z)))
                          (add3 ,a ,(+ a 1) ,(+ a 2)))))
             (r2 (eval `(symbol-macrolet ((v (+ ,a 7)))
                          (* v 3)))))
        (setf acc (logand #xffffff (+ acc r1 r2)))))
    acc))

;; 11.3 eval of destructuring-bind (&key/&optional), multiple-value-setq/list/call, nth-value
(row14 "eval14/eval-dbind-key-mv-setq-and-mv-call" 20
  (let ((acc 0))
    (dotimes (i 20)
      (let* ((a (+ i s 5))
             (r1 (eval `(destructuring-bind (x &optional (y 10) &key (z 3)) '(,a 4 :z 7)
                          (+ x y z))))
             (r2 (eval `(let ((p 0) (q 0))
                          (multiple-value-setq (p q) (floor ,(+ a 50) 7))
                          (+ p q (nth-value 1 (truncate ,(+ a 33) 5))))))
             (r3 (eval `(multiple-value-call #'+ (values ,a 2) (values 3 4 5))))
             (r4 (eval `(length (multiple-value-list (values 1 2 3 4 5))))))
        (setf acc (logand #xffffff (+ acc r1 r2 r3 r4)))))
    acc))

;; 11.4 compile of non-trivial lambdas with labels, handler-case, and destructuring-bind &key
(row14 "eval14/compile-labels-handler-case-and-dbind-key" 10
  (let ((acc 0))
    (dotimes (i 8)
      (let ((fn (compile nil
                         `(lambda (n lst)
                            (labels ((even-p (k) (if (zerop k) t (odd-p (1- k))))
                                     (odd-p (k) (if (zerop k) nil (even-p (1- k)))))
                              (handler-case
                                  (destructuring-bind (a &key (b 1) (c 2)) lst
                                    (+ a b c (if (even-p n) ,(+ i 1) ,(+ i 2))))
                                (error () 0)))))))
        (setf acc (logand #xffffff (+ acc (funcall fn (+ 10 (logand i 7)) (list (+ i s) :b 4 :c 6)))))))
    acc))

;; 11.5 Compiled loop: destructuring (for (a (b . c)) in xs), nconc/append into, and repeat
(let ((nested (loop for i below 64 collect (list i (cons (+ i 1) (+ i 2)))))
      (chunks (loop for i below 64 collect (list i (+ i 1)))))
  (row14 "eval14/compiled-loop-destructuring-nconc-and-repeat" 80
    (let ((r1 (loop for (a (b . c)) in nested
                    sum (+ a b c) into tot
                    append (list a b) into ap
                    nconc (list c) into nc
                    finally (return (+ tot (length ap) (length nc) (car nc)))))
          (r2 (let ((u 0))
                (loop repeat 256 do (setf u (logand #xffffff (+ (* u 3) 1 s))))
                u))
          (r3 (length (loop for ch in chunks nconc (copy-list ch)))))
      (logand #xffffff (+ r1 r2 r3)))))

;; 11.6 Compiled loop: float from/below/by + sum/maximize/minimize + hash-values + present/external-symbols
(let* ((pkg (or (find-package "R14-LOOP-PKG") (make-package "R14-LOOP-PKG" :use nil)))
       (ht (make-hash-table :test 'eql :size 128)))
  (dotimes (i 64)
    (let ((sym (intern (format nil "L~D" i) pkg)))
      (when (evenp i) (export sym pkg)))
    (setf (gethash i ht) (* i 3)))
  (row14 "eval14/compiled-loop-f64-multi-accum-and-pkg-iter" 80
    (let ((fsum (loop for x of-type double-float from 0.0d0 below 200.0d0 by 0.5d0
                      sum x into tot of-type double-float
                      maximize x into mx of-type double-float
                      minimize x into mn of-type double-float
                      finally (return (+ tot mx mn))))
          (hsum (loop for v being the hash-values of ht using (hash-key k)
                      sum (+ k v)))
          (pcnt (loop for sym being the present-symbols of pkg count sym))
          (ecnt (loop for sym being the external-symbols of pkg count sym)))
      (logand #xffffff (+ (fdigest14 fsum) hsum pcnt ecnt)))))

;; 11.7 Compiled dynamic nth-value (large form & idx >= 8), multiple-value-list, 4-place psetf, pushnew
(defun r14-10vals (x)
  (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4)
          (+ x 5) (+ x 6) (+ x 7) (+ x 8) (+ x 9)))

(let ((long-set (loop for i below 120 collect i)))
  (row14 "eval14/compiled-nth-value-dyn-mv-list-psetf-pushnew" 80
    (let ((acc 0) (p1 1) (p2 2) (p3 3) (p4 4) (bag (copy-list long-set)))
      (dotimes (i 120)
        (let* ((idx (+ 8 (logand i 1)))
               (v1 (nth-value idx (r14-10vals (+ i s))))
               (vl (multiple-value-list (r14-10vals (+ i 1)))))
          (psetf p1 (+ p2 1) p2 (+ p3 2) p3 (+ p4 3) p4 (logand #xfff (+ p1 i)))
          (pushnew (logand i 3) bag :test #'=)
          (setf acc (logand #xffffff (+ acc v1 (nth 8 vl) p1 p4 (car bag))))))
      acc)))

;;; ============================================================================
;;; Runner
;;; ============================================================================

(dolist (entry (nreverse *adv-benches*))
  (adv-run (car entry) (cdr entry)))
