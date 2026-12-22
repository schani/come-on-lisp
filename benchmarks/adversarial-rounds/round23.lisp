;;;; Adversarial micro-benchmarks, round 23: COL, SBCL and compiled CLISP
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

(defmacro repeat23 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row23 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat23 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun fdigest23 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest23 (s)
  (let ((h 0))
    (dotimes (i (length s) (logand h #xffffff))
      (setf h (logand #x1fffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP23 — Compiler Frontend, Optimizer, Regalloc & ARM64 Codegen (15 rows)
;;; ============================================================================

(declaim (inline comp23-aux-step (setf comp23-slot)))
(defun comp23-aux-step (x &aux (d (+ x 1)) (q (* d 3)))
  (declare (type fixnum x d q))
  (logxor q (ash x -1)))
(defun (setf comp23-slot) (v vec)
  (declare (type fixnum v) (type (simple-array fixnum (*)) vec))
  (setf (aref vec 0) v))

(declaim (notinline comp23-dx-wsum))
(defun comp23-dx-wsum (w &rest xs)
  (declare (dynamic-extent xs) (type fixnum w))
  (let ((s 0))
    (declare (type fixnum s))
    (dolist (x xs s)
      (declare (type fixnum x))
      (setf s (logand (+ s (* w x)) #x3fffffff)))))

;; 1. [BUG] setq and the secondary-value leak
(defbench "comp23/setq-and-the-secondary-value-leak-bug"
  (let ((acc 0) (y 0))
    (declare (type fixnum acc y))
    (dotimes (i 200000 (logand (+ acc y) #x3fffffff))
      (declare (type fixnum i))
      (multiple-value-bind (a b) (setq y (values i (+ i 7)))
        (declare (type fixnum a))
        (incf acc (the fixnum (if b (+ a 1000) a))))
      (let ((x (if (evenp i) (values i (+ i 3)) (values (+ i 1) (+ i 5)))))
        (multiple-value-bind (p q) (the fixnum x)
          (declare (type fixnum p))
          (incf acc (the fixnum (if q (+ p 2000) p))))))))

;; 2. nonneg-float decl, the, and branch sqrt cliff
(defbench "comp23/nonneg-float-decl-the-and-branch-sqrt-cliff"
  (labels ((sqrt-decl (x)
             (declare (type (double-float 0.0d0) x))
             (sqrt x))
           (sqrt-the (x)
             (declare (type double-float x))
             (sqrt (the (double-float 0.0d0) x)))
           (sqrt-guarded (x)
             (declare (type double-float x))
             (if (>= x 0.0d0) (sqrt x) 0.0d0)))
    (let* ((n 4096)
           (v (make-array n :element-type 'double-float))
           (sum 0.0d0))
      (declare (type (simple-array double-float (*)) v)
               (type double-float sum))
      (dotimes (i n)
        (setf (aref v i) (+ 1.0d0 (* 0.25d0 (float i 1.0d0)))))
      (dotimes (r 20)
        (declare (ignore r))
        (dotimes (i n)
          (let ((x (aref v i)))
            (declare (type double-float x))
            (incf sum (+ (the double-float (sqrt-decl x))
                         (the double-float (sqrt-the x))
                         (the double-float (sqrt-guarded x)))))))
      (logand (truncate sum) #x3fffffff))))

;; 3. shorthand type declarations ignored
(defbench "comp23/shorthand-type-declarations-ignored"
  (let ((a (make-array 2048 :element-type 'double-float :initial-element 1.25d0))
        (b (make-array 2048 :element-type 'double-float :initial-element 0.75d0))
        (m (make-array 2048 :element-type 'bit :initial-element 1))
        (u 1)
        (s 0.0d0))
    (declare ((simple-array double-float (*)) a b)
             (simple-bit-vector m)
             ((unsigned-byte 64) u)
             ((double-float) s))
    (dotimes (r 40)
      (declare (ignore r))
      (dotimes (i 2048)
        (declare ((integer 0 2048) i))
        (when (= (sbit m i) 1)
          (incf s (* (aref a i) (aref b i)))
          (setf u (logand #xffffffffffffffff (+ (* u 6364136223846793005) (1+ i)))))))
    (logand (logxor (truncate s) (logand u #x3fffffff)) #x3fffffff)))

;; 4. let* drops free type decls and lambda elision
(defbench "comp23/let-star-drops-free-type-decls-and-lambda-elision"
  (flet ((kernel (a b n)
           (let* ((lim n)
                  (step (lambda (x y)
                          (declare (type double-float x y))
                          (+ (* x y) (- x y))))
                  (acc 0.0d0))
             (declare (type (simple-array double-float (*)) a b)
                      (type fixnum n lim)
                      (type double-float acc))
             (dotimes (i lim acc)
               (declare (type fixnum i))
               (incf acc (the double-float (funcall step (aref a i) (aref b i))))))))
    (let ((a (make-array 2048 :element-type 'double-float :initial-element 1.5d0))
          (b (make-array 2048 :element-type 'double-float :initial-element 0.5d0))
          (tot 0.0d0))
      (dotimes (r 40)
        (declare (ignore r))
        (incf tot (the double-float (kernel a b 2048))))
      (logand (truncate tot) #x3fffffff))))

;; 5. symbol-macrolet drops type decls and blocks flet lifting
(defbench "comp23/symbol-macrolet-drops-type-decls-and-blocks-flet-lifting"
  (let* ((n 2048)
         (v (make-array n))
         (idx 0)
         (sum 0.0d0))
    (declare (type simple-vector v) (type fixnum idx) (type double-float sum))
    (dotimes (i n) (setf (svref v i) (+ 1.0d0 (* 0.125d0 (float i 1.0d0)))))
    (symbol-macrolet ((cur (svref v idx)))
      (declare (type double-float cur))
      (labels ((accum (k acc)
                 (declare (type fixnum k) (type double-float acc))
                 (if (>= k n)
                     acc
                     (progn
                       (setf idx k)
                       (accum (1+ k) (+ acc (* cur cur) cur))))))
        (dotimes (r 40)
          (declare (ignore r))
          (incf sum (the double-float (accum 0 0.0d0))))))
    (logand (truncate sum) #x3fffffff)))

;; 6. row-major-aref and (setf row-major-aref) on simple 2D/3D arrays
(defbench "comp23/row-major-aref-and-aset-on-simple-2d-3d-arrays"
  (flet ((pass-2d (m)
           (declare (type (simple-array double-float (64 64)) m))
           (let ((s 0.0d0))
             (declare (type double-float s))
             (dotimes (i 4096 s)
               (declare (type fixnum i))
               (let ((v (+ (row-major-aref m i) 0.25d0)))
                 (declare (type double-float v))
                 (setf (row-major-aref m i) v)
                 (incf s v)))))
         (pass-3d (c)
           (declare (type (simple-array (unsigned-byte 32) (8 16 16)) c))
           (let ((s 0))
             (declare (type fixnum s))
             (dotimes (i 2048 s)
               (declare (type fixnum i))
               (let ((v (logand (+ (row-major-aref c i) i) #xffffffff)))
                 (setf (row-major-aref c i) v)
                 (setf s (logand (+ s v) #x3fffffff)))))))
    (let ((m (make-array '(64 64) :element-type 'double-float :initial-element 1.0d0))
          (c (make-array '(8 16 16) :element-type '(unsigned-byte 32) :initial-element 3))
          (acc 0))
      (declare (type fixnum acc))
      (dotimes (r 30 (logand acc #x3fffffff))
        (declare (ignore r))
        (setf acc (logand (+ acc (truncate (the double-float (pass-2d m)))
                             (the fixnum (pass-3d c)))
                          #x3fffffff))))))

;; 7. single-value constant div floor/truncate/ceiling/round SDIV
(defbench "comp23/single-value-const-div-floor-truncate-ceiling-round-sdiv"
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (r 25 (logand acc #x3fffffff))
      (declare (ignore r))
      (dotimes (i 20000)
        (declare (type fixnum i))
        (let* ((x (- (the fixnum (* i 37)) 370000))
               (a (floor x 8))
               (b (truncate x 16))
               (c (truncate x 10))
               (d (floor x 3))
               (e (ceiling x 7))
               (f (round x 10)))
          (declare (type fixnum x a b c d e f))
          (setf acc (logand (+ acc a b c d e f) #x3fffffff)))))))

;; 8. self-TCO invariant param self-phi blocks LICM and versioning
(defbench "comp23/self-tco-invariant-param-self-phi-blocks-licm-and-versioning"
  (labels ((dot-rec (a b i n alpha acc)
             (declare (type (simple-array double-float (2048)) a b)
                      (type (integer 0 2048) i n)
                      (type double-float alpha acc))
             (if (>= i n)
                 acc
                 (dot-rec a b (1+ i) n alpha
                          (+ acc (* alpha (aref a i) (aref b i)))))))
    (let ((a (make-array 2048 :element-type 'double-float :initial-element 1.5d0))
          (b (make-array 2048 :element-type 'double-float :initial-element 0.75d0))
          (sum 0.0d0))
      (declare (type (simple-array double-float (2048)) a b)
               (type double-float sum))
      (dotimes (r 80 (logand (truncate sum) #x3fffffff))
        (declare (ignore r))
        (incf sum (the double-float (dot-rec a b 0 2048 0.5d0 0.0d0)))))))

;; 9. shrinking ash/truncate loop and u64 self-edge phi boxing
(defbench "comp23/shrinking-ash-truncate-loop-and-u64-self-edge-phi-boxing"
  (let ((bits-sum 0)
        (dec-sum 0)
        (uacc 1))
    (declare (type fixnum bits-sum dec-sum))
    (dotimes (i 120000)
      (declare (type (integer 0 120000) i))
      (do ((x (+ i 1) (ash x -1)))
          ((zerop x))
        (incf bits-sum (logand x 1)))
      (do ((y (+ i 1) (truncate y 10)))
          ((zerop y))
        (incf dec-sum (rem y 10)))
      (when (evenp i)
        (setf uacc (logand #xffffffffffffffff (+ (* uacc 2862933555777941757) (+ i 3037000493)))))
      (when (= (logand i 31) 31)
        (setf uacc (logxor uacc i))))
    (logand (+ bits-sum dec-sum (logand uacc #x3fffffff)) #x3fffffff)))

;; 10. char-equal / char-lessp case-insensitive predicates not inlined
(defbench "comp23/char-equal-lessp-case-insensitive-preds-not-inlined"
  (let* ((n 4096)
         (s1 (make-string n :element-type 'base-char))
         (s2 (make-string n :element-type 'base-char))
         (acc 0))
    (declare (type simple-base-string s1 s2) (type fixnum acc))
    (dotimes (i n)
      (setf (schar s1 i) (code-char (+ (if (evenp i) 65 97) (mod i 26)))
            (schar s2 i) (code-char (+ (if (evenp i) 97 65) (mod (+ i (logand i 3)) 26)))))
    (dotimes (r 40 (logand acc #x3fffffff))
      (declare (ignore r))
      (dotimes (i n)
        (let ((c1 (schar s1 i)) (c2 (schar s2 i)))
          (declare (type character c1 c2))
          (when (char-equal c1 c2) (incf acc 1))
          (when (char-lessp c1 c2) (incf acc 3))
          (when (char-not-greaterp #\a c1 #\m) (incf acc 5)))))))

;; 11. two-arg float log and real conjugate unspecialized
(defbench "comp23/two-arg-float-log-and-real-conjugate-unspecialized"
  (let ((sd 0.0d0) (sf 0.0f0))
    (declare (type double-float sd) (type single-float sf))
    (dotimes (r 15)
      (declare (ignore r))
      (dotimes (i 4096)
        (declare (type fixnum i))
        (let ((x (+ 1.0d0 (* 0.25d0 (float i 1.0d0))))
              (y (+ 1.0f0 (* 0.25f0 (float i 1.0f0)))))
          (declare (type double-float x) (type single-float y))
          (incf sd (+ (the double-float (log x 2.0d0))
                      (the double-float (log x 10.0d0))
                      (the double-float (conjugate x))))
          (incf sf (+ (the single-float (log y 2.0f0))
                      (the single-float (conjugate y)))))))
    (logand (+ (truncate sd) (truncate sf)) #x3fffffff)))

;; 12. fixnum clamp min/max bounds drop and isqrt/u8 store
(defbench "comp23/fixnum-clamp-min-max-bounds-drop-and-isqrt-u8-store"
  (flet ((clamp-pass (src dst n)
           (declare (type (simple-array fixnum (*)) src)
                    (type (simple-array (unsigned-byte 8) (*)) dst)
                    (type fixnum n))
           (let ((acc 0))
             (declare (type fixnum acc))
             (dotimes (i n acc)
               (declare (type fixnum i))
               (let* ((x (aref src i))
                      (nn (max x 0))
                      (clamped (min nn 255)))
                 (declare (type fixnum x nn clamped))
                 (setf (aref dst i) clamped)
                 (setf acc (logand (+ acc (the fixnum (isqrt nn)) clamped) #x3fffffff)))))))
    (let* ((n 4096)
           (src (make-array n :element-type 'fixnum))
           (dst (make-array n :element-type '(unsigned-byte 8) :initial-element 0))
           (acc 0))
      (dotimes (i n) (setf (aref src i) (- (* i 17) 10000)))
      (dotimes (r 40 (logand acc #x3fffffff))
        (declare (ignore r))
        (setf acc (logand (+ acc (the fixnum (clamp-pass src dst n))) #x3fffffff))))))

;; 13. inline &aux / (setf f) defun and direct vararg lambda closures
(defbench "comp23/inline-aux-setf-defun-and-direct-vararg-lambda-closures"
  (let ((buf (make-array 4 :element-type 'fixnum :initial-element 0))
        (acc 0))
    (declare (type (simple-array fixnum (*)) buf) (type fixnum acc))
    (dotimes (i 120000 (logand (+ acc (aref buf 0)) #x3fffffff))
      (declare (type fixnum i))
      (let ((a (comp23-aux-step i))
            (b ((lambda (x &optional (k 5))
                  (declare (type fixnum x k))
                  (+ (* x k) 1))
                i))
            (c ((lambda (x &aux (t1 (+ x 3)) (t2 (* t1 7)))
                  (declare (type fixnum x t1 t2))
                  (logxor t2 x))
                i)))
        (declare (type fixnum a b c))
        (setf (comp23-slot buf) (logand (+ a b c) #x3fffffff))
        (setf acc (logand (+ acc (aref buf 0)) #x3fffffff))))))

;; 14. dynamic-extent &rest defun heap consing
(defbench "comp23/dynamic-extent-rest-defun-heap-consing"
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 120000 (logand acc #x3fffffff))
      (declare (type fixnum i))
      (setf acc (logand (+ acc (the fixnum (comp23-dx-wsum 3 i (+ i 1) (+ i 2) (+ i 3) (+ i 4))))
                        #x3fffffff)))))

;; 15. GVN subword/bitops, f32 fold, fcmp select, and (null p) :list -> :cons rplaca
(defbench "comp23/gvn-subword-bitops-f32-fold-fcmp-select-and-list-rplaca"
  (let* ((n 2048)
         (u16 (make-array n :element-type '(unsigned-byte 16)))
         (fa (make-array n :element-type 'double-float))
         (lst (loop for i below n collect i))
         (acc 0)
         (fcnt 0))
    (declare (type (simple-array (unsigned-byte 16) (*)) u16)
             (type (simple-array double-float (*)) fa)
             (type list lst)
             (type fixnum acc fcnt))
    (dotimes (i n)
      (setf (aref u16 i) (logand (+ (* i 257) 13) #xffff)
            (aref fa i) (if (zerop (logand (logxor i (ash i -3)) 1)) 0.75d0 -0.25d0)))
    (dotimes (r 40)
      (declare (ignore r))
      (dotimes (i n)
        (let* ((a (+ (aref u16 i) (aref u16 i) (aref u16 i)))
               (b (+ (logcount a) (logcount a) (integer-length a) (integer-length a)))
               (c (+ (isqrt a) (isqrt a))))
          (declare (type fixnum a b c))
          (setf acc (logand (+ acc a b c) #x3fffffff)))
        (when (> (aref fa i) 0.0d0)
          (incf fcnt)))
      (do ((p lst (cdr p)))
          ((null p))
        (declare (type list p))
        (rplaca p (logand (+ (the fixnum (car p)) 1) #x3ffff))))
    (logand (+ acc fcnt (the fixnum (car lst))) #x3fffffff)))

;;; ============================================================================
;;; 2. GC23 — Runtime, GC, Trampolines, OS & Time (12 rows)
;;; ============================================================================

(defun r23-churn (n)
  (let ((g 0))
    (dotimes (j n g)
      (let ((v (make-array 2048 :element-type '(unsigned-byte 64) :initial-element j)))
        (incf g (logand #xff (aref v 0)))))))

(declaim (notinline r23-add15))
(defun r23-add15 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)
  (+ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15))

(let* ((alpha (code-char #x03B1))
       (sv-wn (let ((v (make-array (* 1024 1024) :initial-element 0)))
                (dotimes (i (length v)) (setf (svref v i) (logand i 255)))
                (r23-churn 1200) (setq *adv-sink* v) v))
       (sv-wo (let ((v (make-array (* 1024 1024) :initial-element 0)))
                (dotimes (i (length v)) (setf (svref v i) (logand i 255))) v))
       (strs-wo (let ((v (make-array 256)))
                  (dotimes (i 256) (setf (svref v i) (copy-seq "old-gen-str-to-widen-2026")))
                  (r23-churn 1200) (setq *adv-sink* (cons sv-wo v)) v))
       (wo-idx 0)
       (tbl-bstr (let ((v (make-array 131072)))
                   (dotimes (i 131072) (setf (svref v i) (copy-seq "old-dict-entry-0123456789")))
                   (r23-churn 1200) (setq *adv-sink* v) v))
       (bstr-epoch 0)
       (recent-alist-pair
         (let ((alist nil) (targets (make-array 2048)))
           (dotimes (i 32768)
             (let ((st (copy-seq "recent-alist-key-0123456")))
               (when (< i 2048) (setf (svref targets i) st))
               (push (cons st i) alist)))
           (r23-churn 320)
           (setq *adv-sink* alist)
           (cons alist targets)))
       (recent-epoch 0)
       (sv-48a (let ((v (make-array (* 3 1024 1024) :initial-element 0)))
                 (dotimes (i (length v)) (setf (svref v i) (logand i 255))) v))
       (sv-48b (let ((v (make-array (* 3 1024 1024) :initial-element 0)))
                 (dotimes (i (length v)) (setf (svref v i) (logand i 255)))
                 (r23-churn 2200) (setq *adv-sink* (cons sv-48a v)) v))
       (arrs-4k (let ((v (make-array 12288)))
                  (dotimes (i 12288)
                    (setf (svref v i) (make-array 512 :element-type 'double-float :initial-element (float i 1.0d0))))
                  (r23-churn 2200) (setq *adv-sink* v) v))
       (uts-stride (let ((b (encode-universal-time 0 0 12 15 7 2021 0)))
                     (vector b (+ b 67108864) (+ b (* 2 67108864)) (+ b (* 3 67108864)))))
       (uts-160 (let ((b (encode-universal-time 0 0 12 1 1 2022 0)) (v (make-array 160)))
                  (dotimes (i 160 v) (setf (svref v i) (+ b (* i 604800))))))
       (lst18 (loop for i from 1 to 18 collect i))
       (tail3 (list 13 14 15)))

  ;; 16.
  (row23 "gc23/widen-nursery-reprotects-512-dirty-old-pages" 16
    (let ((st (copy-seq "short-nursery-str")) (pad (cons s (+ s 1))))
      (do ((i 0 (+ i 2048))) ((>= i (* 1024 1024)))
        (setf (svref sv-wn i) pad))
      (setf (char st 0) alpha)
      (logand #xffffff (+ (char-code (char st 0)) (car (svref sv-wn 0))))))

  ;; 17.
  (row23 "gc23/widen-old-reprotects-512-dirty-old-pages" 16
    (let ((st (svref strs-wo (mod wo-idx 256))))
      (incf wo-idx)
      (do ((i 0 (+ i 2048))) ((>= i (* 1024 1024)))
        (setf (svref sv-wo i) s))
      (setf (char st 0) alpha)
      (logand #xffffff (+ (char-code (char st 0)) (svref sv-wo 0)))))

  ;; 18.
  (defbench "gc23/widen-old-bstr-bloom-saturated-131k-table"
    (let ((base (* (mod bstr-epoch 16) 256)) (acc 0))
      (incf bstr-epoch)
      (dotimes (k 256)
        (let ((st (svref tbl-bstr (+ base k))))
          (setf (char st 0) alpha)
          (incf acc (char-code (char st 0)))))
      (logand #xffffff acc)))

  ;; 19.
  (defbench "gc23/widen-recent-promoted-bstr-bloom-saturated-alist"
    (let ((base (* (mod recent-epoch 8) 256))
          (targets (cdr recent-alist-pair))
          (alist (car recent-alist-pair))
          (acc 0))
      (incf recent-epoch)
      (dotimes (k 256)
        (let ((st (svref targets (+ base k))))
          (setf (char st 0) alpha)
          (incf acc (char-code (char st 0)))))
      (incf acc (cdr (car alist)))
      (logand #xffffff acc)))

  ;; 20.
  (row23 "gc23/old-48mb-sv-fixnum-mut-past-1024-grace-cap" 2
    (let ((sum 0) (len (* 3 1024 1024)))
      (declare (fixnum sum len))
      (do ((i 0 (+ i 2048))) ((>= i len))
        (let ((v1 (logand (+ (svref sv-48a i) 1) 255))
              (v2 (logand (+ (svref sv-48b i) 1) 255)))
          (setf (svref sv-48a i) v1
                (svref sv-48b i) v2)
          (incf sum (+ v1 v2))))
      (incf sum (r23-churn 2100))
      (logand #xffffff (+ sum s))))

  ;; 21.
  (row23 "gc23/old-48mb-many-4kb-raw-f64-arrays-past-1024-cap" 2
    (let ((sum 0.0d0) (g 0))
      (declare (double-float sum) (fixnum g))
      (dotimes (i 12288)
        (let ((a (svref arrs-4k i)))
          (declare (type (simple-array double-float (*)) a))
          (let ((v (+ (aref a 0) 0.25d0)))
            (setf (aref a 0) v)
            (incf sum v))))
      (setq g (r23-churn 2100))
      (logand #xffffff (+ g (truncate sum) s))))

  ;; 22.
  (row23 "gc23/tz-cache-direct-map-collide-2.13yr-stride" 250
    (let ((acc 0))
      (dotimes (j 4)
        (let ((u (+ (svref uts-stride j) (* s 17))))
          (multiple-value-bind (sec min hr day mo yr dow) (decode-universal-time u)
            (let ((e (encode-universal-time sec min hr day mo yr)))
              (incf acc (+ dow (logand #xffff e)))))))
      (logand #xffffff acc)))

  ;; 23.
  (row23 "gc23/tz-cache-160-weekly-dates-capacity-thrash" 12
    (let ((acc 0))
      (dotimes (i 160)
        (let ((u (+ (svref uts-160 i) s)))
          (multiple-value-bind (sec min hr day mo yr dow) (decode-universal-time u)
            (let ((e (encode-universal-time sec min hr day mo yr)))
              (incf acc (+ dow (logand #xffff e)))))))
      (logand #xffffff acc)))

  ;; 24.
  (row23 "gc23/user-homedir-pathname-getenv-reparse" 500
    (let ((acc s))
      (dotimes (j 20)
        (when (pathnamep (user-homedir-pathname)) (incf acc 1)))
      (logand #xffffff acc)))

  ;; 25.
  (row23 "gc23/apply-values-18args-vec-and-rest-double-alloc" 1000
    (let ((acc s))
      (declare (fixnum acc))
      (dotimes (j 50)
        (multiple-value-bind (a b c d) (apply #'values lst18)
          (incf acc (+ a b c d))))
      (logand #xffffff acc)))

  ;; 26.
  (row23 "gc23/apply-12leading-plus-tail-rest-vec-trampoline" 1000
    (let ((acc 0) (f #'r23-add15))
      (declare (fixnum acc))
      (dotimes (j 50)
        (incf acc (apply f s (+ j 1) (+ j 2) (+ j 3) (+ j 4) (+ j 5)
                         (+ j 6) (+ j 7) (+ j 8) (+ j 9) (+ j 10) (+ j 11) tail3)))
      (logand #xffffff acc)))

  ;; 27.
  (row23 "gc23/apply-max-min-logior-18args-vec-trampoline" 500
    (let ((acc 0))
      (declare (fixnum acc))
      (dotimes (j 50)
        (let ((v (+ s j)))
          (incf acc (+ (apply #'max v lst18)
                       (apply #'min v lst18)
                       (apply #'logior v lst18)))))
      (logand #xffffff acc))))

;;; ============================================================================
;;; 3. NUM23 — Numerics & Bignums (16 rows)
;;; ============================================================================

;; 28.
(defbench "num23/one-arg-logops-and-comparisons"
  (let ((fxv (make-array 64))
        (dfv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref fxv i) (+ 1000 (* i 37)))
      (setf (svref dfv i) (+ 1.25d0 (* i 0.5d0))))
    (dotimes (k 40000 acc)
      (let* ((s (logand k 63))
             (n (svref fxv s))
             (d (svref dfv s))
             (v (+ (logand n) (logior n) (logxor n) (logeqv n)))
             (b (+ (if (< d) 1 0) (if (<= d) 2 0)
                   (if (> d) 4 0) (if (>= d) 8 0)
                   (if (= n) 16 0) (if (/= n) 32 0))))
        (setf acc (logand #x3fffffff (+ (* 31 acc) v b)))))))

;; 29.
(defbench "num23/byte-const-size-dyn-pos-ge64"
  (let ((bnv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref bnv i)
            (logxor (ash (+ 1000003 (* i 919)) 180)
                    (ash (+ 500009 (* i 313)) 90)
                    (+ 7777 (* i 17)))))
    (dotimes (k 30000 acc)
      (let* ((s (logand k 63))
             (x (svref bnv s))
             (p1 (+ 64 s))
             (p2 (+ 112 (ash s 1)))
             (bs1 (byte 16 p1))
             (bs2 (byte 24 p2))
             (bs3 (byte 8 (+ 70 s))))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc)
                             (ldb bs1 x)
                             (logand #xffff (ldb bs2 x))
                             (if (ldb-test bs3 x) 7 3)
                             (byte-position bs1)
                             (byte-size bs2))))))))

;; 30.
(defbench "num23/one-arg-gcd-lcm"
  (let ((fxv (make-array 64))
        (bnv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref fxv i) (if (evenp i) (- (+ 100000 (* i 7919))) (+ 100000 (* i 7919))))
      (setf (svref bnv i) (let ((b (+ (ash 1 70) (* i 123456789012345))))
                            (if (evenp i) (- b) b))))
    (dotimes (k 40000 acc)
      (let* ((s (logand k 63))
             (a (svref fxv s))
             (b (svref bnv s))
             (g1 (gcd a))
             (l1 (lcm a))
             (g2 (gcd b))
             (l2 (lcm b)))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc) (logand #xffff g1) (logand #xffff l1)
                             (ldb (byte 12 0) g2) (ldb (byte 12 60) l2))))))))

;; 31.
(defbench "num23/bignum-ratio-1arg-ffloor-fceil-ftrunc-fround"
  (let ((rv (make-array 64))
        (b96 (ash 1 96))
        (b94 (ash 1 94))
        (acc 0))
    (dotimes (i 64)
      (let* ((d (+ b96 (+ (* i 1000003) 7)))
             (n (+ (* (+ 5 (logand i 7)) d) (+ b94 (+ (* i 999983) 1)))))
        (setf (svref rv i) (if (evenp i) (/ n d) (/ (- n) d)))))
    (dotimes (k 8000 acc)
      (let ((r (svref rv (logand k 63))))
        (multiple-value-bind (q1 r1) (ffloor r)
          (multiple-value-bind (q2 r2) (fceiling r)
            (multiple-value-bind (q3 r3) (ftruncate r)
              (multiple-value-bind (q4 r4) (fround r)
                (setf acc (logand #x3fffffff
                                  (+ (* 31 acc)
                                     (truncate q1) (truncate q2)
                                     (truncate q3) (truncate q4)
                                     (logand #xff (numerator r1))
                                     (logand #xff (numerator r2))
                                     (logand #xff (numerator r3))
                                     (logand #xff (numerator r4)))))))))))))

;; 32.
(defbench "num23/bignum-16limb-1arg-floor-ceil-trunc-round"
  (let ((bnv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (let ((b (logxor (ash (+ 100003 (* i 97)) 960)
                       (ash (+ 500009 (* i 31)) 480)
                       (+ 12345 (* i 19)))))
        (setf (svref bnv i) (if (evenp i) b (- b)))))
    (dotimes (k 25000 acc)
      (let ((x (svref bnv (logand k 63))))
        (multiple-value-bind (q1 r1) (floor x)
          (multiple-value-bind (q2 r2) (ceiling x)
            (multiple-value-bind (q3 r3) (truncate x)
              (multiple-value-bind (q4 r4) (round x)
                (setf acc (logand #x3fffffff
                                  (+ (* 31 acc)
                                     (ldb (byte 10 0) q1)
                                     (ldb (byte 10 100) q2)
                                     (ldb (byte 10 500) q3)
                                     (ldb (byte 10 900) q4)
                                     r1 r2 r3 r4)))))))))))

;; 33.
(defbench "num23/bignum-ratio-1arg-floor-ceil-trunc-round"
  (let ((rv (make-array 64))
        (b96 (ash 1 96))
        (b94 (ash 1 94))
        (acc 0))
    (dotimes (i 64)
      (let* ((d (+ b96 (+ (* i 1000003) 7)))
             (n (+ (* (+ 5 (logand i 7)) d) (+ b94 (+ (* i 999983) 1)))))
        (setf (svref rv i) (if (evenp i) (/ n d) (/ (- n) d)))))
    (dotimes (k 8000 acc)
      (let ((r (svref rv (logand k 63))))
        (multiple-value-bind (q1 r1) (floor r)
          (multiple-value-bind (q2 r2) (ceiling r)
            (multiple-value-bind (q3 r3) (truncate r)
              (multiple-value-bind (q4 r4) (round r)
                (setf acc (logand #x3fffffff
                                  (+ (* 31 acc) q1 q2 q3 q4
                                     (logand #xff (numerator r1))
                                     (logand #xff (numerator r2))
                                     (logand #xff (numerator r3))
                                     (logand #xff (numerator r4)))))))))))))

;; 34.
(defbench "num23/expt-small-int-base-mid-pow-20to128"
  (let ((acc 0))
    (dotimes (k 8000 acc)
      (let* ((e (+ 20 (logand k 63)))
             (e2 (+ 65 (logand k 63)))
             (p1 (expt 10 e))
             (p2 (expt 3 e2))
             (p3 (expt -6 e))
             (p4 (expt 5 e2)))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc)
                             (integer-length p1)
                             (ldb (byte 12 40) p1)
                             (ldb (byte 12 80) p2)
                             (if (minusp p3) 1 0)
                             (ldb (byte 12 60) p4))))))))

;; 35.
(defbench "num23/one-arg-plus-and-star"
  (let ((fxv (make-array 64))
        (dfv (make-array 64))
        (sfv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref fxv i) (+ 17 (* i 13)))
      (setf (svref dfv i) (+ 1.5d0 (* i 0.25d0)))
      (setf (svref sfv i) (+ 2.5f0 (* i 0.25f0))))
    (dotimes (k 40000 acc)
      (let* ((s (logand k 63))
             (x (svref fxv s))
             (d (svref dfv s))
             (f (svref sfv s))
             (a (+ x)) (b (* x))
             (c (+ d)) (e (* d))
             (g (+ f)) (h (* f)))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc) a b
                             (truncate (+ c e))
                             (truncate (+ g h)))))))))

;; 36.
(defbench "num23/floor-ceil-trunc-round-2arg-mixed-fx-sf-df"
  (let ((fxv (make-array 64))
        (dfv (make-array 64))
        (sfv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref fxv i) (+ 100 (* i 7)))
      (setf (svref dfv i) (+ 2.25d0 (* (logand i 7) 0.5d0)))
      (setf (svref sfv i) (+ 2.5f0 (* (logand i 7) 0.25f0))))
    (dotimes (k 25000 acc)
      (let* ((s (logand k 63))
             (fx (svref fxv s))
             (df (svref dfv s))
             (sf (svref sfv s))
             (d (+ 1 (logand s 3))))
        (multiple-value-bind (q1 r1) (floor fx df)
          (multiple-value-bind (q2 r2) (ceiling fx sf)
            (multiple-value-bind (q3 r3) (truncate sf d)
              (multiple-value-bind (q4 r4) (round fx df)
                (setf acc (logand #x3fffffff
                                  (+ (* 31 acc) q1 q2 q3 q4
                                     (round (* 4.0d0 r1))
                                     (round (* 4.0f0 r2))
                                     (round (* 4.0f0 r3))
                                     (round (* 4.0d0 r4)))))))))))))

;; 37.
(defbench "num23/min-max-2arg-bignum-ratio-mixed-float"
  (let ((bn1 (make-array 64))
        (bn2 (make-array 64))
        (rv1 (make-array 64))
        (rv2 (make-array 64))
        (dfv (make-array 64))
        (sfv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref bn1 i) (+ (ash 1 80) (* i 1000003)))
      (setf (svref bn2 i) (+ (ash 1 80) (* (- 63 i) 1000003)))
      (setf (svref rv1 i) (/ (+ 5 (* i 3)) 11))
      (setf (svref rv2 i) (/ (+ 7 (* (- 63 i) 3)) 13))
      (setf (svref dfv i) (+ 1.5d0 (* i 0.25d0)))
      (setf (svref sfv i) (+ 1.5f0 (* (- 63 i) 0.25f0))))
    (dotimes (k 25000 acc)
      (let* ((s (logand k 63))
             (m1 (min (svref bn1 s) (svref bn2 s)))
             (m2 (max (svref bn1 s) (svref bn2 s)))
             (m3 (min (svref rv1 s) (svref rv2 s)))
             (m4 (max (svref dfv s) (svref sfv s)))
             (m5 (min (svref dfv s) s)))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc)
                             (ldb (byte 12 0) m1)
                             (ldb (byte 12 0) m2)
                             (numerator m3)
                             (truncate (* 4.0d0 m4))
                             (truncate (* 4.0d0 m5)))))))))

;; 38.
(defbench "num23/expt-bignum-float-and-neg-real-ratio-pow"
  (let ((bnv (make-array 64))
        (nrv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref bnv i) (+ (ash 1 70) (* i 1000003)))
      (setf (svref nrv i) (- (/ (+ 5 (* i 2)) 7))))
    (dotimes (k 4000 acc)
      (let* ((s (logand k 63))
             (b (svref bnv s))
             (nr (svref nrv s))
             (r1 (expt b 0.25d0))
             (r2 (expt b 1/3))
             (r3 (expt (- -20 s) 1/3))
             (r4 (expt nr 2/3)))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc)
                             (fdigest23 r1) (fdigest23 r2)
                             (fdigest23 (realpart r3)) (fdigest23 (imagpart r3))
                             (fdigest23 (realpart r4)) (fdigest23 (imagpart r4)))))))))

;; 39.
(defbench "num23/expt-float-large-int-pow"
  (let ((sfv (make-array 64))
        (dfv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref sfv i) (+ 1.0005f0 (* i 0.0001f0)))
      (setf (svref dfv i) (+ 1.00005d0 (* i 0.00001d0))))
    (flet ((fdig44 (x)
             (let ((d (float x 1d0)))
               (if (zerop d) 0
                   (multiple-value-bind (m e sign) (integer-decode-float d)
                     (logand #xffffff (+ (if (minusp sign) 1 0)
                                         (* 7 (logand #xfff (+ e 2048)))
                                         (ash m -44))))))))
      (dotimes (k 12000 acc)
        (let* ((s (logand k 63))
               (e1 (+ 100 s))
               (e2 (+ 2100 s))
               (r1 (expt (svref sfv s) e1))
               (r2 (expt (svref dfv s) e2))
               (r3 (expt (svref sfv s) (- e1))))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (fdig44 r1) (fdig44 r2) (fdig44 r3)))))))))

;; 40.
(defbench "num23/apply-cmp-ratio-and-bignum-lists"
  (let ((rlists (make-array 64))
        (blists (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref rlists i)
            (loop for j from 0 below 6
                  collect (/ (+ 1 (* i 3) (* j 5)) (+ 7 (logand (+ i j) 3)))))
      (setf (svref blists i)
            (loop for j from 0 below 6
                  collect (+ (ash 1 90) (* i 1000000) (* j 777777)))))
    (dotimes (k 20000 acc)
      (let* ((s (logand k 63))
             (rl (svref rlists s))
             (bl (svref blists s)))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc)
                             (if (apply #'< rl) 1 0)
                             (if (apply #'<= rl) 2 0)
                             (if (apply #'< bl) 4 0)
                             (if (apply #'<= bl) 8 0))))))))

;; 41.
(defbench "num23/atan-2arg-mixed-rat-bignum-float"
  (let ((dfv (make-array 64))
        (sfv (make-array 64))
        (rv (make-array 64))
        (bnv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref dfv i) (+ 1.1d0 (* i 0.3d0)))
      (setf (svref sfv i) (+ 0.7f0 (* i 0.25f0)))
      (setf (svref rv i) (/ (+ 5 (* i 3)) (+ 4 (logand i 7))))
      (setf (svref bnv i) (+ (ash 1 70) (* i (ash 1 60)))))
    (dotimes (k 6000 acc)
      (let* ((s (logand k 63))
             (df (svref dfv s))
             (sf (svref sfv s))
             (rt (svref rv s))
             (bn (svref bnv s))
             (a1 (atan df rt))
             (a2 (atan rt df))
             (a3 (atan sf rt))
             (a4 (atan bn df))
             (a5 (atan bn (+ bn (ash 1 68)))))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc)
                             (fdigest23 a1) (fdigest23 a2) (fdigest23 a3)
                             (fdigest23 a4) (fdigest23 a5))))))))

;; 42.
(defbench "num23/rem-mod-mixed-float-fixnum-and-sfloat"
  (let ((dfv (make-array 64))
        (sfv (make-array 64))
        (fxv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref dfv i) (+ 100.375d0 (* i 7.125d0)))
      (setf (svref sfv i) (+ 50.25f0 (* i 3.5f0)))
      (setf (svref fxv i) (+ 3 (logand i 7))))
    (dotimes (k 25000 acc)
      (let* ((s (logand k 63))
             (df (svref dfv s))
             (sf (svref sfv s))
             (fx (svref fxv s))
             (r1 (mod fx df))
             (r2 (rem fx sf))
             (r3 (mod sf fx))
             (r4 (rem sf fx)))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc)
                             (round (* 4.0d0 r1))
                             (round (* 4.0f0 r2))
                             (round (* 4.0f0 r3))
                             (round (* 4.0f0 r4)))))))))

;; 43.
(defbench "num23/complex-bignum-mixed-arith"
  (let ((c128v (make-array 64))
        (c64v (make-array 64))
        (bnv (make-array 64))
        (acc 0))
    (dotimes (i 64)
      (setf (svref c128v i) (complex (+ 1.5d0 (* i 0.25d0)) (- 2.25d0 (* i 0.125d0))))
      (setf (svref c64v i) (complex (+ 1.25f0 (* i 0.25f0)) (+ 0.5f0 (* i 0.125f0))))
      (setf (svref bnv i) (+ (ash 1 70) (* i 1000003))))
    (dotimes (k 30000 acc)
      (let* ((s (logand k 63))
             (z1 (svref c128v s))
             (z2 (svref c64v s))
             (b (svref bnv s))
             (a (+ z1 b))
             (c (- z1 b))
             (m (* z1 b))
             (d (/ z1 b))
             (e (* b z2)))
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc)
                             (if (plusp (realpart a)) 1 2)
                             (if (minusp (realpart c)) 4 8)
                             (if (plusp (realpart m)) 16 32)
                             (if (plusp (realpart d)) 64 128)
                             (if (plusp (imagpart e)) 256 512)
                             (if (= (logand k 7) (logand (ash k -6) 7))
                                 (+ (fdigest23 (realpart a)) (fdigest23 (imagpart m))
                                    (fdigest23 (realpart d)) (fdigest23 (realpart e)))
                                 0))))))))

;;; ============================================================================
;;; 4. ARR23 & STR23 — Arrays, Bit-Vectors, Strings & Characters (15 rows)
;;; ============================================================================

(let* ((uaet-nil-specs (vector '(not t) '(not (or t nil)) nil))
       (uaet-sp (vector '(and (integer 0 255) (not (integer 128 255)))
                        '(and (or (unsigned-byte 8) (unsigned-byte 16)) (unsigned-byte 16))
                        '(and (member 0 1 2 3) (unsigned-byte 8))
                        '(and character (not (eql #\a)))))
       (v31 (make-array 32 :element-type '(unsigned-byte 31) :initial-element 0))
       (m63 (make-array '(4 8) :element-type '(unsigned-byte 63) :initial-element 0))
       (big63 #x5000000000000001)
       (m31 (make-array '(4 8) :element-type '(unsigned-byte 31) :initial-element 0))
       (mc128 (make-array '(4 8) :element-type '(complex double-float) :initial-element #C(1.0d0 2.0d0)))
       (df-base64 (make-array 64 :element-type 'double-float :initial-element 3.0d0))
       (df-d1 (make-array 48 :element-type 'double-float :displaced-to df-base64 :displaced-index-offset 4))
       (df-d2 (make-array 32 :element-type 'double-float :displaced-to df-d1 :displaced-index-offset 4))
       (b16k-1 (make-string 16384 :element-type 'base-char :initial-element #\a))
       (b16k-2 (make-string 16384 :element-type 'base-char :initial-element #\a))
       (w4k-1 (concatenate 'string (string (code-char #x03B1)) (make-string 4095 :element-type 'base-char :initial-element #\a)))
       (w4k-2 (concatenate 'string (string (code-char #x03B1)) (make-string 4095 :element-type 'base-char :initial-element #\a)))
       (hof-vf (make-array 32 :element-type 'double-float :initial-element 2.5d0))
       (hof-vu (make-array 32 :element-type '(unsigned-byte 2) :initial-element 3))
       (hof-vc (make-array 32 :element-type '(complex double-float) :initial-element #C(1.0d0 2.0d0)))
       (hof-m2 (make-array '(8 8) :element-type '(unsigned-byte 16) :initial-element 99))
       (hof-dm (make-array 32 :element-type '(unsigned-byte 16) :displaced-to hof-m2 :displaced-index-offset 5))
       (hof-rma-fns (vector #'row-major-aref))
       (ic-u2 (make-array 256 :element-type '(unsigned-byte 2) :initial-element 3))
       (ic-fa (make-array 256 :element-type 'double-float :adjustable t :initial-element 2.5d0))
       (ic-ca (make-array 128 :element-type '(complex double-float) :adjustable t :initial-element #C(1.5d0 -2.5d0)))
       (a0-u15 (make-array nil :element-type '(unsigned-byte 15) :initial-element 123))
       (a0-c128 (make-array nil :element-type '(complex double-float) :initial-element #C(1.0d0 2.0d0)))
       (a0-m2 (make-array '(4 4) :element-type 'double-float :initial-element 3.5d0))
       (a0-disp (make-array nil :element-type 'double-float :displaced-to a0-m2 :displaced-index-offset 5))
       (bv-a (make-array 256 :element-type 'bit :initial-element 1))
       (bv-b (let ((v (make-array 256 :element-type 'bit :initial-element 0)))
               (dotimes (k 256 v) (setf (sbit v k) (logand k 1)))))
       (bv-c (make-array 256 :element-type 'bit :initial-element 0))
       (cmp-syms (vector 'alpha 'beta 'token 'omega))
       (cmp-w (concatenate 'string (string (code-char #x3B1)) "xxxtokenyyy"))
       (cmp-adj (let ((a (make-array 12 :element-type 'character :adjustable t :initial-element #\x)))
                  (replace a "xxxtokenyyyy") a))
       (cmp-d2a (make-array 5 :element-type 'character :displaced-to cmp-adj :displaced-index-offset 3))
       (ic-bs (make-string 256 :element-type 'base-char :initial-element #\x))
       (ic-u8 (make-array 256 :element-type '(unsigned-byte 8) :initial-element 77))
       (ic-fl (loop for k below 128 collect (float k 1d0)))
       (tail-lo (make-string 2039 :element-type 'base-char :initial-element #\a))
       (tail-hi (make-string 2039 :element-type 'base-char :initial-element #\A))
       (ci-b1 (concatenate 'string "aaaaaaaa" (string (code-char #xE9)) tail-lo))
       (ci-b2 (let ((x (concatenate 'string "AAAAAAAA" (string (code-char #xC9)) tail-hi)))
                (setf (char x 2047) #\B) x))
       (ci-w1 (concatenate 'string "aaaaaaaa" (string (code-char #x3B1)) tail-lo))
       (ci-w2 (let ((x (concatenate 'string "AAAAAAAA" (string (code-char #x391)) tail-hi)))
                (setf (char x 2047) #\B) x))
       (vpp-v1 (make-array 32 :element-type 'double-float :adjustable t :fill-pointer 0))
       (vpp-v2 (make-array 32 :element-type '(unsigned-byte 16) :adjustable t :fill-pointer 0))
       (vpp-fns (vector #'vector-push #'vector-push-extend #'vector-pop))
       (hi35-w1 (let ((x (make-string 56 :element-type 'character :initial-element #\a)))
                  (setf (char x 35) (code-char #x1E00)) x))
       (hi35-w2 (let ((x (make-string 56 :element-type 'character :initial-element #\A)))
                  (setf (char x 35) (code-char #x1E01) (char x 47) #\B) x))
       (a8 (make-array '(2 2 2 2 2 2 2 2) :element-type '(unsigned-byte 8) :initial-element 5))
       (a8-fns (vector #'array-in-bounds-p #'array-row-major-index)))

  ;; 44. [BUG]
  (row23 "arr23/uaet-not-t-empty-type-bug" 1000
    (let ((sum 0))
      (dotimes (i 3 (+ sum (logand s 0)))
        (when (null (upgraded-array-element-type (svref uaet-nil-specs i)))
          (incf sum 1)))))

  ;; 45.
  (row23 "arr23/uaet-and-or-not-range-member-subtypep-fallback" 2000
    (if (upgraded-array-element-type (svref uaet-sp (logand s 3))) 1 0))

  ;; 46.
  (row23 "arr23/narrow-u31-u63-1d-2d-aref-and-setf-aref" 40000
    (let ((r (logand s 3)) (c (logand s 7)) (k (logand s 31)))
      (setf (aref v31 k) (+ #x10000000 s)
            (aref m63 r c) (+ big63 s))
      (logand #xffffff (+ (logand #xff (aref v31 k)) (logand #xff (aref m63 r c))))))

  ;; 47.
  (row23 "arr23/row-major-aref-setf-narrow-u31-u63-c128-disp2" 40000
    (let ((k (logand s 31)))
      (setf (row-major-aref m31 k) (+ #x10000 s)
            (row-major-aref m63 k) (+ big63 s)
            (row-major-aref mc128 k) (complex (float k 1d0) 1.0d0)
            (row-major-aref df-d2 k) (float k 1d0))
      (logand #xffffff (+ (logand #xff (row-major-aref m31 k))
                          (logand #xff (row-major-aref m63 k))
                          (truncate (realpart (row-major-aref mc128 k)))
                          (truncate (row-major-aref df-d2 k))))))

  ;; 48.
  (row23 "str23/string-eq-large-16kb-base-and-4k-wide" 5000
    (+ (if (string= b16k-1 b16k-2) 1 0) (if (string= w4k-1 w4k-2) 2 0) (logand s 0)))

  ;; 49.
  (row23 "arr23/hof-row-major-aref-typed-and-displaced" 60000
    (let ((k (logand s 31)) (frma (svref hof-rma-fns 0)))
      (logand #xffffff (+ (truncate (funcall frma hof-vf k))
                          (funcall frma hof-vu k)
                          (truncate (realpart (funcall frma hof-vc k)))
                          (funcall frma hof-dm k)))))

  ;; 50.
  (row23 "arr23/make-array-ic-u2-copy-and-adj-f64-c128-source" 1500
    (let ((a (make-array 256 :element-type '(unsigned-byte 2) :initial-contents ic-u2))
          (b (make-array 256 :element-type 'double-float :initial-contents ic-fa))
          (c (make-array 128 :element-type '(complex double-float) :initial-contents ic-ca)))
      (logand #xffffff (+ (aref a 255) (truncate (aref b 255)) (truncate (realpart (aref c 127))) (logand s 0)))))

  ;; 51.
  (row23 "arr23/zero-dim-narrow-u15-c128-and-disp-to-2d-access" 60000
    (let ((v (logand s 1023)))
      (setf (aref a0-u15) v
            (aref a0-disp) (float v 1d0)
            (row-major-aref a0-c128 0) (complex (float v 1d0) 1.0d0))
      (logand #xffffff (+ (aref a0-u15)
                          (truncate (aref a0-disp))
                          (truncate (realpart (row-major-aref a0-c128 0)))
                          (if (array-in-bounds-p a0-disp) 1 0)
                          (array-row-major-index a0-u15)))))

  ;; 52.
  (row23 "arr23/bit-ops-small-128-256-sbv-all-ops" 60000
    (bit-and bv-a bv-b bv-c) (bit-ior bv-a bv-c bv-c) (bit-xor bv-b bv-c bv-c)
    (bit-andc1 bv-a bv-b bv-c) (bit-andc2 bv-b bv-a bv-c) (bit-orc1 bv-a bv-b bv-c) (bit-orc2 bv-b bv-a bv-c)
    (bit-eqv bv-a bv-b bv-c) (bit-nand bv-a bv-b bv-c) (bit-nor bv-a bv-b bv-c) (bit-not bv-c t)
    (sbit bv-c (logand s 255)))

  ;; 53.
  (row23 "str23/string-cmp-symbol-wide-subrange-and-disp-to-adj-lit" 50000
    (let ((sym (svref cmp-syms (logand s 3))))
      (logand #xffffff (+ (or (string< sym "M") 0)
                          (or (string-lessp sym "m") 0)
                          (if (string= cmp-w "token" :start1 4 :end1 9) 1 0)
                          (if (string-equal sym "TOK" :start1 0 :end1 3) 2 0)
                          (if (string= cmp-d2a "token") 4 0)
                          (or (string< cmp-d2a "toz") 0)))))

  ;; 54.
  (row23 "arr23/make-array-ic-char-from-bstr-u16-from-u8-f64-from-list" 2500
    (let ((c (make-array 256 :element-type 'character :initial-contents ic-bs))
          (u (make-array 256 :element-type '(unsigned-byte 16) :initial-contents ic-u8))
          (f (make-array 128 :element-type 'double-float :initial-contents ic-fl)))
      (logand #xffffff (+ (char-code (char c 255)) (aref u 255) (truncate (aref f 127)) (logand s 0)))))

  ;; 55.
  (row23 "str23/string-ci-2kb-interior-nonascii-scalar-tail" 3000
    (logand #xffffff (+ (if (string-equal ci-b1 ci-b2) 1 0)
                        (or (string-lessp ci-b1 ci-b2) 0)
                        (if (string-equal ci-w1 ci-w2) 2 0)
                        (or (string-lessp ci-w1 ci-w2) 0)
                        (logand s 0))))

  ;; 56.
  (row23 "arr23/hof-vector-push-pop-vpe-typed" 50000
    (let ((fvp (svref vpp-fns 0)) (fvpe (svref vpp-fns 1)) (fvpop (svref vpp-fns 2)))
      (funcall fvp 2.5d0 vpp-v1)
      (funcall fvpe (logand s 255) vpp-v2)
      (logand #xffffff (+ (truncate (funcall fvpop vpp-v1)) (funcall fvpop vpp-v2)))))

  ;; 57.
  (row23 "str23/string-order-subrange-high-uni-at-35-double-scan" 50000
    (logand #xffffff (+ (or (string-lessp hi35-w1 hi35-w2 :start1 0 :end1 48 :start2 0 :end2 48) 0)
                        (or (string-not-greaterp hi35-w1 hi35-w2 :start1 0 :end1 48 :start2 0 :end2 48) 0)
                        (or (string-not-equal hi35-w1 hi35-w2 :start1 0 :end1 48 :start2 0 :end2 48) 0)
                        (logand s 0))))

  ;; 58.
  (row23 "arr23/hof-8d-inbounds-and-rmi" 80000
    (let ((b (logand s 1)) (fib (svref a8-fns 0)) (frmi (svref a8-fns 1)))
      (logand #xffffff (+ (if (funcall fib a8 b 1 0 b 1 0 b 1) 1 0)
                          (funcall frmi a8 b 1 0 b 1 0 b 1))))))

;;; ============================================================================
;;; 5. SEQ23 & LIST23 — Sequences & Lists (16 rows)
;;; ============================================================================

(let* ((u2-512 (let ((v (make-array 512 :element-type '(unsigned-byte 2) :initial-element 0)))
                 (dotimes (i 512 v) (setf (aref v i) (logand i 3)))))
       (f32-a (make-array 512 :element-type 'single-float :initial-element 1.0f0))
       (f32-b (make-array 512 :element-type 'single-float :initial-element 2.0f0))
       (f32-c (make-array 512 :element-type 'single-float :initial-element 3.0f0))
       (s32-a (let ((v (make-array 512 :element-type '(signed-byte 32) :initial-element 0)))
                (dotimes (i 512 v) (setf (aref v i) i))))
       (s32-b (let ((v (make-array 512 :element-type '(signed-byte 32) :initial-element 0)))
                (dotimes (i 512 v) (setf (aref v i) (+ i 1)))))
       (s32-c (let ((v (make-array 512 :element-type '(signed-byte 32) :initial-element 0)))
                (dotimes (i 512 v) (setf (aref v i) (+ i 2)))))
       (s32-d (let ((v (make-array 512 :element-type '(signed-byte 32) :initial-element 0)))
                (dotimes (i 512 v) (setf (aref v i) (+ i 3)))))
       (s32-out (make-array 512 :element-type '(signed-byte 32) :initial-element 0))
       (s32-neg (let ((v (make-array 512 :element-type '(signed-byte 32) :initial-element 0)))
                  (dotimes (i 512 v) (setf (aref v i) (- i 500)))))
       (s32-pat (subseq s32-neg 480 488))
       (u16-src (let ((v (make-array 512 :element-type '(unsigned-byte 16) :initial-element 0)))
                  (dotimes (i 512 v) (setf (aref v i) (+ 100 i)))))
       (u16-dst (make-array 512 :element-type '(unsigned-byte 16) :initial-element 0))
       (u8-a (let ((v (make-array 512 :element-type '(unsigned-byte 8) :initial-element 0)))
               (dotimes (i 512 v) (setf (aref v i) (logand i 255)))))
       (u8-b (let ((v (make-array 512 :element-type '(unsigned-byte 8) :initial-element 0)))
               (dotimes (i 512 v) (setf (aref v i) (logand (+ i 17) 255)))))
       (u8-c (let ((v (make-array 512 :element-type '(unsigned-byte 8) :initial-element 0)))
               (dotimes (i 512 v) (setf (aref v i) (logand (+ i 37) 255)))))
       (u8-d (let ((v (make-array 512 :element-type '(unsigned-byte 8) :initial-element 0)))
               (dotimes (i 512 v) (setf (aref v i) (logand (+ i 73) 255)))))
       (u8-out (make-array 512 :element-type '(unsigned-byte 8) :initial-element 0))
       (bstr-a (make-string 512 :element-type 'base-char :initial-element #\a))
       (bstr-b (make-string 512 :element-type 'base-char :initial-element #\b))
       (bstr-c (make-string 512 :element-type 'base-char :initial-element #\c))
       (f64-a (make-array 512 :element-type 'double-float :initial-element 1.25d0))
       (f64-b (make-array 512 :element-type 'double-float :initial-element 2.5d0))
       (f64-c (make-array 512 :element-type 'double-float :initial-element 0.75d0))
       (f64-out (make-array 512 :element-type 'double-float :initial-element 0.0d0))
       (f64-raw1 (let ((v (make-array 520 :element-type 'double-float :initial-element 0.0d0)))
                   (dotimes (i 520 v) (setf (aref v i) (float (+ i 1) 1d0)))))
       (f64-raw2 (let ((v (make-array 520 :element-type 'double-float :initial-element 0.0d0)))
                   (dotimes (i 520 v) (setf (aref v i) (float (+ i 2) 1d0)))))
       (disp-f64-1 (make-array 512 :element-type 'double-float :displaced-to f64-raw1 :displaced-index-offset 4))
       (disp-f64-2 (make-array 512 :element-type 'double-float :displaced-to f64-raw2 :displaced-index-offset 4))
       (fp-f64 (make-array 512 :element-type 'double-float :fill-pointer 512 :initial-element 1.5d0))
       (f64-neg (let ((v (make-array 512 :element-type 'double-float :initial-element 0.0d0)))
                  (dotimes (i 512 v) (setf (aref v i) (float (- i 500) 1d0)))))
       (sv-strs-m (let ((v (make-array 512)))
                    (dotimes (i 512 v) (setf (svref v i) (format nil "Key~D" (logand i 31))))))
       (sv-strs (let ((v (make-array 512)))
                  (dotimes (i 512 v) (setf (svref v i) (format nil "Item~D" i)))))
       (sv-pat (subseq sv-strs 490 496))
       (str-lst (loop for i below 256 collect (format nil "K~D" (logand i 31))))
       (lst10 (list 10 20 30 40 50 60 70 80 90 100))
       (tail2 (list 9 10))
       (sym-l '(alpha beta gamma delta epsilon zeta eta theta))
       (al8 '((a . 1) (b . 2) (c . 3) (d . 4) (e . 5) (f . 6) (g . 7) (h . 8))))

  ;; 59.
  (row23 "seq23/subseq-u2-unaligned" 2500
    (let* ((st (+ 9 (logand s 3)))
           (sub (subseq u2-512 st (+ st 380))))
      (+ (aref sub 0) (aref sub 190) (aref sub 379))))

  ;; 60.
  (row23 "seq23/every-3seq-4seq-f32-s32-bstr" 300
    (+ (if (every #'< f32-a f32-b f32-c) 1 0)
       (if (every #'< s32-a s32-b s32-c s32-d) 2 0)
       (if (every #'char<= bstr-a bstr-b bstr-c) 4 0)))

  ;; 61.
  (row23 "list23/list-star-multi-arg" 50000
    (let ((r (list* s 2 3 4 5 6 7 8 tail2)))
      (+ (car r) (cadddr r))))

  ;; 62.
  (row23 "list23/member-assoc-local-const-sym-lists" 60000
    (let ((sym (if (evenp s) 'eta 'theta))
          (ak (if (evenp s) 'g 'h)))
      (+ (length (member sym sym-l))
         (cdr (assoc ak al8)))))

  ;; 63.
  (row23 "seq23/map-into-3src-4src-typed-f64-s32-u8" 300
    (map-into f64-out #'+ f64-a f64-b f64-c)
    (map-into s32-out #'+ s32-a s32-b s32-c)
    (map-into u8-out #'logxor u8-a u8-b u8-c u8-d)
    (+ (truncate (aref f64-out s)) (aref s32-out s) (aref u8-out s)))

  ;; 64.
  (row23 "seq23/some-every-2seq-cross-type-and-disp-fp" 300
    (let ((f (lambda (x) (> x 0.0d0))))
      (+ (if (some #'> s32-a f64-raw2) 1 0)
         (if (every #'plusp fp-f64) 2 0)
         (if (every f f64-a) 4 0)
         (if (every #'< disp-f64-1 disp-f64-2) 8 0))))

  ;; 65.
  (row23 "seq23/count-sv-string-equal-and-test-not-keyed" 250
    (+ (count "key7" sv-strs-m :test #'string-equal)
       (count (logand s 15) s32-neg :key #'abs :test-not #'=)))

  ;; 66.
  (row23 "seq23/search-sv-string-eq-and-keyed-s32" 250
    (+ (or (search sv-pat sv-strs :test #'string=) 0)
       (or (search s32-pat s32-neg :key #'abs) 0)))

  ;; 67.
  (row23 "seq23/substitute-list-string-equal-and-equalp" 300
    (let ((r1 (substitute "HIT" "k7" str-lst :test #'string-equal))
          (r2 (substitute "HIT" "k7" str-lst :test #'equalp)))
      (+ (length (nth 7 r1)) (length (nth 7 r2)))))

  ;; 68.
  (row23 "seq23/replace-cross-int-s32-u16-u8" 4000
    (replace s32-out u16-src)
    (replace u16-dst u8-a)
    (+ (aref s32-out s) (aref u16-dst s)))

  ;; 69.
  (row23 "seq23/elt-list-const-index-and-typed-vec" 60000
    (+ (elt lst10 5) (elt lst10 8) (elt s32-a s)))

  ;; 70.
  (row23 "seq23/find-pos-sv-string-eq-and-f64-key-abs" 250
    (let ((p1 (position "Item490" sv-strs :test #'string=))
          (f1 (find "item490" sv-strs :test #'string-equal))
          (p2 (position (float (+ 1 (logand s 7)) 1d0) f64-neg :key #'abs)))
      (+ (or p1 0) (if f1 (length f1) 0) (or p2 0))))

  ;; 71.
  (row23 "list23/setf-nth-and-setf-cxr" 60000
    (setf (nth 4 lst10) s)
    (setf (seventh lst10) (logand s 31))
    (setf (cadddr lst10) (logand s 15))
    (+ (nth 4 lst10) (seventh lst10) (cadddr lst10))))

;; 72. (own small let for type propagation)
(let ((f64-a (make-array 512 :element-type 'double-float :initial-element 1.25d0))
      (f64-b (make-array 512 :element-type 'double-float :initial-element 2.5d0))
      (f64-c (make-array 512 :element-type 'double-float :initial-element 0.75d0)))
  (row23 "seq23/map-nil-3seq-f64" 500
    (let ((acc 0.0d0))
      (map nil (lambda (x y z) (incf acc (+ x y z))) f64-a f64-b f64-c)
      (truncate acc))))

;; 73.
(let ((bstr-a (make-string 512 :element-type 'base-char :initial-element #\a))
      (bstr-b (make-string 512 :element-type 'base-char :initial-element #\b)))
  (row23 "seq23/map-string-1arg-and-2arg-lambda" 400
    (let ((r1 (map 'string (lambda (c) (code-char (1+ (char-code c)))) bstr-a))
          (r2 (map 'string (lambda (x y) (if (char< x y) x y)) bstr-a bstr-b)))
      (+ (char-code (char r1 s)) (char-code (char r2 s))))))

;; 74.
(let* ((f64-a (make-array 512 :element-type 'double-float :initial-element 1.25d0))
       (f64-b (make-array 512 :element-type 'double-float :initial-element 2.5d0))
       (f64-c (make-array 512 :element-type 'double-float :initial-element 0.75d0))
       (r1 (make-array 520 :element-type 'double-float :initial-element 1.5d0))
       (r2 (make-array 520 :element-type 'double-float :initial-element 2.5d0))
       (d1 (make-array 512 :element-type 'double-float :displaced-to r1 :displaced-index-offset 4))
       (d2 (make-array 512 :element-type 'double-float :displaced-to r2 :displaced-index-offset 4)))
  (row23 "seq23/map-3src-f64-and-disp-f64" 350
    (let ((m1 (map '(vector double-float) #'+ f64-a f64-b f64-c))
          (m2 (map '(vector double-float) #'+ d1 d2)))
      (+ (truncate (aref m1 s)) (truncate (aref m2 s))))))

;;; ============================================================================
;;; 6. HASH23 — Hash Tables, Packages, Symbols & Equality (17 rows)
;;; ============================================================================

(defstruct r23-s64-raw
  (f00 0.0d0 :type double-float) (f01 0.0d0 :type double-float)
  (f02 0.0d0 :type double-float) (f03 0.0d0 :type double-float)
  (f04 0.0d0 :type double-float) (f05 0.0d0 :type double-float)
  (f06 0.0d0 :type double-float) (f07 0.0d0 :type double-float)
  (f08 0.0d0 :type double-float) (f09 0.0d0 :type double-float)
  (f10 0.0d0 :type double-float) (f11 0.0d0 :type double-float)
  (f12 0.0d0 :type double-float) (f13 0.0d0 :type double-float)
  (f14 0.0d0 :type double-float) (f15 0.0d0 :type double-float)
  (f16 0.0d0 :type double-float) (f17 0.0d0 :type double-float)
  (f18 0.0d0 :type double-float) (f19 0.0d0 :type double-float)
  (f20 0.0d0 :type double-float) (f21 0.0d0 :type double-float)
  (f22 0.0d0 :type double-float) (f23 0.0d0 :type double-float)
  (f24 0.0d0 :type double-float) (f25 0.0d0 :type double-float)
  (f26 0.0d0 :type double-float) (f27 0.0d0 :type double-float)
  (f28 0.0d0 :type double-float) (f29 0.0d0 :type double-float)
  (f30 0.0d0 :type double-float) (f31 0.0d0 :type double-float)
  (f32 0.0d0 :type double-float) (f33 0.0d0 :type double-float)
  (f34 0.0d0 :type double-float) (f35 0.0d0 :type double-float)
  (f36 0.0d0 :type double-float) (f37 0.0d0 :type double-float)
  (f38 0.0d0 :type double-float) (f39 0.0d0 :type double-float)
  (f40 0.0d0 :type double-float) (f41 0.0d0 :type double-float)
  (f42 0.0d0 :type double-float) (f43 0.0d0 :type double-float)
  (f44 0.0d0 :type double-float) (f45 0.0d0 :type double-float)
  (f46 0.0d0 :type double-float) (f47 0.0d0 :type double-float)
  (f48 0.0d0 :type double-float) (f49 0.0d0 :type double-float)
  (f50 0.0d0 :type double-float) (f51 0.0d0 :type double-float)
  (f52 0.0d0 :type double-float) (f53 0.0d0 :type double-float)
  (f54 0.0d0 :type double-float) (f55 0.0d0 :type double-float)
  (f56 0.0d0 :type double-float) (f57 0.0d0 :type double-float)
  (f58 0.0d0 :type double-float) (f59 0.0d0 :type double-float)
  (f60 0.0d0 :type double-float) (f61 0.0d0 :type double-float)
  (f62 0.0d0 :type double-float) (f63 0.0d0 :type double-float))

(let* ((ht-bn1100 (make-hash-table :test #'equalp :size 256))
       (qs-bn1100 (let ((v (make-array 96)))
                    (dotimes (i 96 v)
                      (let ((a (logior (ash 1 1100) (ash (+ i 1) 300) 7))
                            (b (logior (ash 1 1100) (ash (+ i 1) 300) 7)))
                        (setf (gethash a ht-bn1100) (+ i 1) (svref v i) b)))))
       (sp-ht1 (let ((h (make-hash-table :test #'eql :size 2048)))
                 (dotimes (i 8 h) (setf (gethash (* i 97) h) (+ i 1)))))
       (sp-ht2 (let ((h (make-hash-table :test #'eql :size 2048)))
                 (dotimes (i 8 h) (setf (gethash (* i 97) h) (+ i 1)))))
       (bstr1024-a (let ((x (make-string 1024 :element-type 'base-char :initial-element #\a)))
                     (setf (char x 1023) #\z) x))
       (bstr1024-b (let ((x (make-string 1024 :element-type 'base-char :initial-element #\a)))
                     (setf (char x 1023) #\z) x))
       (ht-nl8 (make-hash-table :test #'equal :size 256))
       (qs-nl8 (let ((v (make-array 96)))
                 (dotimes (i 96 v)
                   (let ((a (list (list 0 1 2 3 4 5 6 7 i (+ i 1))))
                         (b (list (list 0 1 2 3 4 5 6 7 i (+ i 1)))))
                     (setf (gethash a ht-nl8) (+ i 1) (svref v i) b)))))
       (ht-sl16 (make-hash-table :test #'equal :size 256))
       (qs-sl16 (let ((pfx '(a b c d e f g h i j k l m n o p)) (v (make-array 96)))
                  (dotimes (i 96 v)
                    (let ((a (append pfx (list i (+ i 1))))
                          (b (append pfx (list i (+ i 1)))))
                      (setf (gethash a ht-sl16) (+ i 1) (svref v i) b)))))
       (big-gs (ash 1 256))
       (ht-s64r (make-hash-table :test #'equalp :size 256))
       (qs-s64r (let ((v (make-array 96)))
                  (dotimes (i 96 v)
                    (let ((a (make-r23-s64-raw :f17 (float i 1.0d0)))
                          (b (make-r23-s64-raw :f17 (float i 1.0d0))))
                      (setf (gethash a ht-s64r) (+ i 1) (svref v i) b)))))
       (ht-eqp-nl (make-hash-table :test #'equalp :size 256))
       (qs-eqp-nl (let ((v (make-array 96)))
                    (dotimes (i 96 v)
                      (let ((a (list (list :tag :kind :sub i (+ i 1))))
                            (b (list (list :tag :kind :sub i (+ i 1)))))
                        (setf (gethash a ht-eqp-nl) (+ i 1) (svref v i) b)))))
       (ht-3dw (make-hash-table :test #'equalp :size 128))
       (qs-3dw (let ((v (make-array 48)))
                 (dotimes (i 48 v)
                   (let ((a (make-array '(4 4 4) :element-type 'character :initial-element (code-char #x03b1)))
                         (b (make-array '(4 4 4) :element-type 'character :initial-element (code-char #x0391))))
                     (setf (aref a 0 0 0) (code-char (+ 65 (mod i 26)))
                           (aref a 0 0 1) (code-char (+ 65 (floor i 26)))
                           (aref b 0 0 0) (code-char (+ 97 (mod i 26)))
                           (aref b 0 0 1) (code-char (+ 97 (floor i 26)))
                           (gethash a ht-3dw) (+ i 1)
                           (svref v i) b)))))
       (ht-bv4k (make-hash-table :test #'equal :size 256))
       (qs-bv4k (let ((v (make-array 96)))
                  (dotimes (i 96 v)
                    (let ((a (make-array 4096 :element-type 'bit :initial-element 0))
                          (b (make-array 4096 :element-type 'bit :initial-element 0)))
                      (dotimes (k 8)
                        (when (logbitp k i)
                          (setf (sbit a (+ 64 k)) 1 (sbit b (+ 64 k)) 1)))
                      (setf (gethash a ht-bv4k) (+ i 1) (svref v i) b)))))
       (big-rat (/ (+ (ash 1 90) 3) (+ (ash 1 89) 5)))
       (big-rat-h (sxhash big-rat))
       (imp-src (or (find-package "R23-IMP-SRC") (make-package "R23-IMP-SRC" :use nil)))
       (imp-dst (or (find-package "R23-IMP-DST") (make-package "R23-IMP-DST" :use nil)))
       (imp-32 (loop for i below 32 collect (intern (format nil "I32-~2,'0D" i) imp-src)))
       (imp-48 (loop for i below 48 collect (intern (format nil "I48-~2,'0D" i) imp-src)))
       (ht-u8-128 (make-hash-table :test #'equalp :size 512))
       (qs-u8-128 (let ((v (make-array 192)))
                    (dotimes (i 192 v)
                      (let ((a (make-array 128 :element-type '(unsigned-byte 8) :initial-element 7))
                            (b (make-array 128 :element-type '(unsigned-byte 8) :initial-element 7)))
                        (setf (aref a 15) i (aref b 15) i
                              (gethash a ht-u8-128) (+ i 1) (svref v i) b)))))
       (ht-whti-sp (let ((h (make-hash-table :test #'eql :size 2500)))
                     (dotimes (i 200 h) (setf (gethash (* i 37) h) (+ i 1)))))
       ;; Bonus 3 runners-up from Domain 6
       (ht-sv-hiu (make-hash-table :test #'equalp :size 128))
       (qs-sv-hiu (let ((v (make-array 64)))
                    (dotimes (i 64 v)
                      (let ((sv (make-array 64 :initial-element (code-char #x1E00)))
                            (ws (make-string 64 :element-type 'character :initial-element (code-char #x1E01))))
                        (setf (svref sv 0) (code-char (+ #x1E00 (* i 2)))
                              (char ws 0) (code-char (+ #x1E01 (* i 2)))
                              (gethash sv ht-sv-hiu) (+ i 1)
                              (svref v i) ws)))))
       (ht-pn24 (make-hash-table :test #'equal :size 128))
       (qs-pn24 (let ((v (make-array 64)))
                  (dotimes (i 64 v)
                    (let ((p1 (make-pathname :directory (list :relative "very-long-directory-segment-alpha")
                                             :name (format nil "very-long-filename-entry-~2,'0D" i)
                                             :type "lisp"))
                          (p2 (make-pathname :directory (list :relative "very-long-directory-segment-alpha")
                                             :name (format nil "very-long-filename-entry-~2,'0D" i)
                                             :type "lisp")))
                      (setf (gethash p1 ht-pn24) (+ i 1) (svref v i) p2)))))
       (ht-clr32k (make-hash-table :test #'eql :size 20000)))
  (intern "ANCHOR" imp-dst)

  ;; 75.
  (row23 "hash23/equalp-ht-bignum-gt1024bit-midlimb-collision" 150
    (let ((acc 0))
      (dotimes (i 96 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-bn1100 i) ht-bn1100) 0)))))

  ;; 76.
  (row23 "hash23/equalp-standalone-sparse-ht-full-cap-scan" 1500
    (logand #xffffff (+ (if (equalp sp-ht1 sp-ht2) 1 0) (logand s 0))))

  ;; 77.
  (row23 "hash23/equal-standalone-long-base-string-scalar-loop" 40000
    (logand #xffffff (+ (if (equal bstr1024-a bstr1024-b) 1 0) (logand s 0))))

  ;; 78.
  (row23 "hash23/equal-ht-nested-list-inner-srem8-collision" 150
    (let ((acc 0))
      (dotimes (i 96 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-nl8 i) ht-nl8) 0)))))

  ;; 79.
  (row23 "hash23/equal-ht-symbol-list-rem16-collision" 150
    (let ((acc 0))
      (dotimes (i 96 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-sl16 i) ht-sl16) 0)))))

  ;; 80.
  (row23 "hash23/gensym-bignum-256bit-decimal-consing" 500
    (let ((g (gensym (+ big-gs s))))
      (logand #xffffff (length (symbol-name g)))))

  ;; 81.
  (row23 "hash23/equalp-ht-struct-64slot-raw-odd-collision" 150
    (let ((acc 0))
      (dotimes (i 96 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-s64r i) ht-s64r) 0)))))

  ;; 82.
  (row23 "hash23/equalp-ht-nested-list-depth3-rem3-collision" 150
    (let ((acc 0))
      (dotimes (i 96 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-eqp-nl i) ht-eqp-nl) 0)))))

  ;; 83.
  (row23 "hash23/equalp-ht-3d-wide-char-array-rma-fallback" 200
    (let ((acc 0))
      (dotimes (i 48 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-3dw i) ht-3dw) 0)))))

  ;; 84.
  (row23 "hash23/equal-ht-bv4096-unsampled-odd-qword-collision" 150
    (let ((acc 0))
      (dotimes (i 96 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-bv4k i) ht-bv4k) 0)))))

  ;; 85.
  (row23 "hash23/sxhash-bignum-ratio-recursive-dispatch" 15000
    (logand #xffffff (+ (if (= (sxhash big-rat) big-rat-h) 1 0) (logand s 0))))

  ;; 86.
  (row23 "hash23/pkg-batch-import-32-o-n2-and-48-temp-ht" 200
    (import imp-32 imp-dst)
    (import imp-48 imp-dst)
    (logand #xffffff (+ (if (find-symbol "I32-15" imp-dst) 1 0)
                        (if (find-symbol "I48-20" imp-dst) 2 0)
                        (logand s 0))))

  ;; 87.
  (row23 "hash23/equalp-ht-u8-128-unsampled-idx15-collision" 100
    (let ((acc 0))
      (dotimes (i 192 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-u8-128 i) ht-u8-128) 0)))))

  ;; 88.
  (row23 "hash23/whti-sparse-cap4096-out-of-line-next" 400
    (let ((acc 0))
      (with-hash-table-iterator (next ht-whti-sp)
        (loop (multiple-value-bind (m k v) (next)
                (unless m (return (logand #xffffff (+ acc s))))
                (incf acc (+ k v)))))))

  ;; 89. (runner-up 1)
  (row23 "hash23/equalp-ht-sv-high-unicode-vs-wide-str" 250
    (let ((acc 0))
      (dotimes (i 64 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-sv-hiu i) ht-sv-hiu) 0)))))

  ;; 90. (runner-up 2)
  (row23 "hash23/equal-ht-pathname-gt16-slow-bail" 300
    (let ((acc 0))
      (dotimes (i 64 (logand #xffffff (+ acc s)))
        (incf acc (or (gethash (svref qs-pn24 i) ht-pn24) 0)))))

  ;; 91. (runner-up 3)
  (row23 "hash23/clrhash-32k-noshrink-full-zero" 12
    (dotimes (i 4200) (setf (gethash i ht-clr32k) i))
    (clrhash ht-clr32k)
    (logand #xffffff (+ (hash-table-count ht-clr32k) s))))

;;; ============================================================================
;;; 7. CLOS23, COND23 & LOOP23 — CLOS, Structs, Types, Conditions, Loop (17 rows)
;;; ============================================================================

(defgeneric r23-beql (a b))
(defmethod r23-beql ((a (eql :add)) (b (eql :i))) 11)
(defmethod r23-beql ((a (eql :sub)) (b (eql :i))) 13)
(defmethod r23-beql ((a (eql :mul)) (b (eql :f))) 17)
(defmethod r23-beql ((a (eql :div)) (b (eql :f))) 19)
(defmethod r23-beql ((a symbol) (b symbol)) 1)
(defparameter *r23-beql-fn* #'r23-beql)
(defparameter *r23-beql-a* #(:add :sub :mul :div))
(defparameter *r23-beql-b* #(:i :i :f :f))

(defclass r23-mi-ar ()
  ((a :initarg :a :accessor r23-mi-a)
   (b :initarg :b :accessor r23-mi-b)
   (c :initform 0 :accessor r23-mi-c)))
(defmethod initialize-instance :around ((o r23-mi-ar) &rest args)
  (declare (ignore args))
  (let ((r (call-next-method)))
    (incf (r23-mi-c r) 1)
    r))
(defmethod initialize-instance :after ((o r23-mi-ar) &key (a 0) (b 0))
  (setf (r23-mi-c o) (+ a b)))

(defclass r23-qbase () ((v :initarg :v :reader r23-qv)))
(defclass r23-q0 (r23-qbase) ()) (defclass r23-q1 (r23-qbase) ())
(defclass r23-q2 (r23-qbase) ()) (defclass r23-q3 (r23-qbase) ())
(defclass r23-q4 (r23-qbase) ())
(defgeneric r23-gf4 (a b c d))
(defmethod r23-gf4 ((a r23-qbase) (b r23-qbase) (c r23-qbase) (d r23-qbase))
  (+ (r23-qv a) (r23-qv b) (r23-qv c) (r23-qv d)))
(defmethod r23-gf4 ((a r23-q0) (b r23-q1) (c r23-qbase) (d r23-qbase))
  (+ 10 (r23-qv a) (r23-qv b) (r23-qv c) (r23-qv d)))
(defmethod r23-gf4 ((a r23-qbase) (b r23-qbase) (c r23-q2) (d r23-q3))
  (+ 20 (r23-qv a) (r23-qv b) (r23-qv c) (r23-qv d)))
(defparameter *r23-qobjs*
  (vector (make-instance 'r23-q0 :v 1) (make-instance 'r23-q1 :v 2)
          (make-instance 'r23-q2 :v 3) (make-instance 'r23-q3 :v 4)
          (make-instance 'r23-q4 :v 5)))
(defparameter *r23-gf4-fn* #'r23-gf4)

(defclass r23-cb () ((v :initarg :v :reader r23-cv)))
(defclass r23-cm (r23-cb) ())
(defclass r23-cs1 (r23-cm) ())
(defclass r23-cs2 (r23-cm) ())
(defparameter *r23-co1* (make-instance 'r23-cs1 :v 7))
(defparameter *r23-co2* (make-instance 'r23-cs2 :v 11))
(defgeneric r23-cnm2 (x y))
(defmethod r23-cnm2 ((x r23-cb) (y r23-cb)) (+ (r23-cv x) (r23-cv y)))
(defmethod r23-cnm2 ((x r23-cm) (y r23-cb)) (call-next-method *r23-co2* y))

(defclass r23-g7a () ((v :initarg :v :reader r23-g7v)))
(defclass r23-g7b (r23-g7a) ())
(defgeneric r23-gf7 (a b c d e f g))
(defmethod r23-gf7 ((a r23-g7a) (b r23-g7a) (c r23-g7a) (d r23-g7a) (e r23-g7a) (f r23-g7a) (g integer))
  (+ (r23-g7v a) (r23-g7v b) (r23-g7v c) (r23-g7v d) (r23-g7v e) (r23-g7v f) g))
(defmethod r23-gf7 ((a r23-g7b) (b r23-g7a) (c r23-g7b) (d r23-g7a) (e r23-g7b) (f r23-g7a) (g integer))
  (+ (* 2 (r23-g7v a)) (r23-g7v b) (r23-g7v c) (r23-g7v d) (r23-g7v e) (r23-g7v f) g))
(defparameter *r23-gf7-fn* #'r23-gf7)
(defparameter *r23-g7oa* (make-instance 'r23-g7a :v 2))
(defparameter *r23-g7ob* (make-instance 'r23-g7b :v 3))

(defclass r23-nda () ((v :initarg :v :reader r23-ndv)))
(defclass r23-ndb (r23-nda) ())
(defgeneric r23-ndop (x y))
(defmethod r23-ndop ((x r23-nda) y) (+ (r23-ndv x) y))
(defmethod r23-ndop ((x r23-ndb) y)
  (let ((cnm #'call-next-method))
    (+ (funcall cnm x (+ y 1)) 3)))
(defparameter *r23-ndob* (make-instance 'r23-ndb :v 7))

(defvar *r23-mc-bias* 3)
(define-method-combination r23-mc ()
  ((around (:around))
   (prim (:p) (:q) (:r) :required t))
  (let ((form `(+ *r23-mc-bias* ,@(mapcar (lambda (m) `(call-method ,m)) prim))))
    (if around
        `(call-method ,(first around) (,@(rest around) (make-method ,form)))
        form)))
(defclass r23-mca () ((v :initarg :v :reader r23-mcv)))
(defclass r23-mcb (r23-mca) ())
(defclass r23-mcc (r23-mcb) ())
(defgeneric r23-mcop (x y) (:method-combination r23-mc))
(defmethod r23-mcop :p ((x r23-mca) y) (+ (r23-mcv x) y))
(defmethod r23-mcop :q ((x r23-mcb) y) (declare (ignore y)) (* (r23-mcv x) 2))
(defmethod r23-mcop :r ((x r23-mcc) y) (declare (ignore y)) (+ (r23-mcv x) 5))
(defmethod r23-mcop :around ((x r23-mcc) y) (+ (call-next-method) y))
(defparameter *r23-mcoc* (make-instance 'r23-mcc :v 7))
(defparameter *r23-mcfn* #'r23-mcop)

(defclass r23-ws0 () ((s0 :initform 1) (s1 :initform 2) (s2 :initform 3) (s3 :initform 4)))
(defclass r23-ws1 () ((s4 :initform 5) (s5 :initform 6) (s6 :initform 7) (s7 :initform 8)))
(eval-when (:compile-toplevel :load-toplevel :execute)
  (defparameter *r23-ws-names*
    (loop for i below 40 collect (intern (format nil "R23-WS-SUB-~D" i)))))
(macrolet ((defws ()
             `(progn ,@(loop for nm in *r23-ws-names* for i from 0
                             collect `(defclass ,nm ,(if (evenp i) '(r23-ws0 r23-ws1) '(r23-ws1 r23-ws0))
                                        ((,(intern (format nil "E23-~D" i)) :initform ,i)))))))
  (defws))
(defparameter *r23-ws-objs* (coerce (mapcar #'make-instance *r23-ws-names*) 'simple-vector))

(defstruct r23-rng
  (x 1.0d0 :type (double-float 0.0d0 1000.0d0))
  (y 1.0f0 :type (single-float 0.0f0 1000.0f0))
  (n 5 :type (integer (0) (1000)))
  (u 1 :type (unsigned-byte 16)))
(defparameter *r23-rng-o* (make-r23-rng))

(defstruct (r23-v3 (:constructor make-r23-v3 (x y z)))
  (x 0.0d0 :type double-float) (y 0.0d0 :type double-float) (z 0.0d0 :type double-float))
(defstruct (r23-v3v (:type (vector double-float)) (:constructor make-r23-v3v (x y z)))
  (x 0.0d0 :type double-float) (y 0.0d0 :type double-float) (z 0.0d0 :type double-float))

(defparameter *r23-tp-vs*
  (vector 50 -5 100 0 (make-array 8 :element-type '(unsigned-byte 8) :initial-element 1)
          (make-array 8 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 8 :initial-element 1)
          "abc" 1.5d0))

(define-condition r23-c0 (condition) ()) (define-condition r23-c1 (condition) ())
(define-condition r23-c2 (condition) ()) (define-condition r23-c3 (condition) ())
(define-condition r23-c4 (condition) ()) (define-condition r23-c5 (condition) ())

(defparameter *r23-f64* (make-array 512 :element-type 'double-float :initial-element 0.0d0))
(defparameter *r23-s32* (make-array 512 :element-type '(signed-byte 32) :initial-element 0))
(dotimes (i 512)
  (setf (aref *r23-f64* i) (float (mod (* i 37) 1009) 1.0d0)
        (aref *r23-s32* i) (- (mod (* i 29) 2000) 1000)))

(defparameter *r23-pairs* (loop for i below 256 collect (list i (float i 1.0d0))))
(defparameter *r23-af64* (make-array 256 :element-type 'double-float :initial-element 1.25d0))

(defparameter *r23-cks* #(:k20 :k21 :k22 :k23 :k24 :k25 :k26 :k27 :k28 :k29 :k30 :k31))
(defparameter *r23-tcvs*
  (vector 1.5d0 "hi" :sym '(1 . 2) 42
          (make-array 16 :element-type '(unsigned-byte 8) :initial-element 1)
          (make-array 8 :element-type 'double-float :adjustable t :fill-pointer 8 :initial-element 1.0d0)
          #\a))

;; 92.
(row23 "clos23/coerce-const-ranged-dfloat-sfloat" 1000
  (let ((acc 0.0d0))
    (declare (type double-float acc))
    (dotimes (i 64)
      (let ((n (+ 1 (logand (+ s i) 31))))
        (incf acc (the double-float (coerce n '(double-float 0.0d0 100.0d0))))
        (incf acc (float (the single-float (coerce n '(single-float 0.0f0 100.0f0))) 1.0d0))))
    (logand #xffffff (truncate acc))))

;; 93.
(row23 "clos23/gf-2arg-both-eql-hit-dispatch" 1000
  (let ((sum 0) (f *r23-beql-fn*) (as *r23-beql-a*) (bs *r23-beql-b*))
    (dotimes (i 64)
      (let ((j (logand (+ s i) 3)))
        (incf sum (funcall f (svref as j) (svref bs j)))))
    (logand #xffffff sum)))

;; 94.
(row23 "clos23/gf-7arg-trampoline-and-slow-dispatch" 1000
  (let ((sum 0) (f *r23-gf7-fn*) (oa *r23-g7oa*) (ob *r23-g7ob*))
    (dotimes (i 64)
      (let ((j (logand (+ s i) 7)))
        (if (evenp i)
            (incf sum (funcall f oa oa oa oa oa oa j))
            (incf sum (funcall f ob oa ob oa ob oa j)))))
    (logand #xffffff sum)))

;; 95.
(row23 "clos23/make-instance-around-rest-and-after" 500
  (let ((sum 0))
    (dotimes (i 64)
      (let* ((k (logand (+ s i) 15))
             (o (make-instance 'r23-mi-ar :a k :b (+ k 1))))
        (incf sum (r23-mi-c o))))
    (logand #xffffff sum)))

;; 96.
(row23 "clos23/gf-4arg-quaternary-cache-thrash-625" 100
  (let ((sum 0) (f *r23-gf4-fn*) (os *r23-qobjs*))
    (dotimes (a 5) (dotimes (b 5) (dotimes (c 5) (dotimes (d 5)
      (incf sum (funcall f (svref os a) (svref os b) (svref os c) (svref os d)))))))
    (logand #xffffff (+ sum s))))

;; 97.
(row23 "clos23/gf-cnm-diff-class-same-am-2arg" 1000
  (let ((sum 0) (o1 *r23-co1*) (o2 *r23-co2*))
    (dotimes (i 64)
      (incf sum (r23-cnm2 o1 o2)))
    (logand #xffffff (+ sum s))))

;; 98.
(row23 "cond23/handler-bind-4cap-nested-hot-nosig" 500
  (let ((sum 0) (e0 0) (e1 0))
    (dotimes (i 64)
      (handler-bind ((r23-c0 (lambda (c) (declare (ignore c)) (incf e0)))
                     (r23-c1 (lambda (c) (declare (ignore c)) (incf e0)))
                     (r23-c2 (lambda (c) (declare (ignore c)) (incf e1)))
                     (r23-c3 (lambda (c) (declare (ignore c)) (incf e1))))
        (handler-bind ((r23-c4 (lambda (c) (declare (ignore c)) (incf e0)))
                       (r23-c5 (lambda (c) (declare (ignore c)) (incf e1))))
          (incf sum (logand (+ s i) 31)))))
    (logand #xffffff (+ sum e0 e1))))

;; 99.
(row23 "cond23/restart-case-5clause-hot-nosig" 500
  (let ((sum 0))
    (dotimes (i 64)
      (incf sum
            (restart-case (logand (+ s i) 31)
              (r0 (x) :report "r0" x)
              (r1 (a b) :report "r1" (+ a b))
              (r2 (x) :report "r2" :test (lambda (c) (null c)) x)
              (r3 () :report "r3" 0)
              (r4 (x) :report "r4" (1+ x)))))
    (logand #xffffff sum)))

;; 100.
(row23 "loop23/typed-into-minmax-f64-and-fixnum" 1000
  (let ((f64 *r23-f64*) (s32 *r23-s32*))
    (declare (type (simple-array double-float (*)) f64)
             (type (simple-array (signed-byte 32) (*)) s32))
    (let ((mx (loop for x of-type double-float across f64
                    maximize x into m of-type double-float
                    finally (return m)))
          (mn (loop for y of-type (signed-byte 32) across s32
                    minimize y into m of-type fixnum
                    finally (return m))))
      (logand #xffffff (+ (truncate mx) mn (logand s 15))))))

;; 101.
(row23 "clos23/gf-cnm-non-direct-funcall-value" 1000
  (let ((sum 0) (o *r23-ndob*))
    (dotimes (i 64)
      (incf sum (r23-ndop o (logand (+ s i) 15))))
    (logand #xffffff sum)))

;; 102.
(row23 "clos23/gf-long-mc-special-var-and-make-method" 1000
  (let ((sum 0) (o *r23-mcoc*) (f *r23-mcfn*))
    (dotimes (i 64)
      (incf sum (r23-mcop o (logand (+ s i) 7)))
      (incf sum (funcall f o (logand (+ s i) 7))))
    (logand #xffffff sum)))

;; 103.
(row23 "loop23/destruct-typed-in-and-across-initially" 1000
  (let ((ps *r23-pairs*) (v *r23-af64*) (cnt 0))
    (declare (type (simple-array double-float (*)) v))
    (let ((s1 (loop for (a b) of-type (fixnum double-float) in ps
                    sum (+ (float a 1.0d0) b) of-type double-float))
          (s2 (loop initially (incf cnt)
                    for x of-type double-float across v
                    sum x of-type double-float)))
      (logand #xffffff (+ (truncate s1) (truncate s2) cnt (logand s 15))))))

;; 104.
(row23 "clos23/defstruct-ranged-f64-f32-excl-int-slots" 1000
  (let ((o *r23-rng-o*) (acc 0.0d0) (isum 0))
    (declare (type double-float acc) (type fixnum isum))
    (dotimes (i 256)
      (let* ((k (+ 1 (logand (+ s i) 31)))
             (d (float k 1.0d0))
             (f (float k 1.0f0)))
        (setf (r23-rng-x o) d (r23-rng-y o) f (r23-rng-n o) k (r23-rng-u o) k)
        (incf acc (+ (r23-rng-x o) (float (r23-rng-y o) 1.0d0)))
        (incf isum (+ (r23-rng-n o) (r23-rng-u o)))))
    (logand #xffffff (+ (truncate acc) isum))))

;; 105.
(row23 "clos23/defstruct-boa-f64-normal-and-typed-vec" 1000
  (let ((acc 0.0d0))
    (declare (type double-float acc))
    (dotimes (i 64)
      (let* ((d (float (logand (+ s i) 15) 1.0d0))
             (p (make-r23-v3 d (+ d 1.0d0) (+ d 2.0d0)))
             (q (make-r23-v3v d (+ d 1.0d0) (+ d 2.0d0))))
        (incf acc (+ (r23-v3-x p) (r23-v3-z p) (r23-v3v-x q) (r23-v3v-z q)))))
    (logand #xffffff (truncate acc))))

;; 106.
(row23 "clos23/typep-const-excl-int-and-1d-nonsimple-array" 1000
  (let ((sum 0) (vs *r23-tp-vs*))
    (dotimes (i 128)
      (let ((v (svref vs (logand (+ s i) 7))))
        (when (typep v '(integer (0) (100))) (incf sum 1))
        (when (typep v '(array (unsigned-byte 8) (*))) (incf sum 2))))
    (logand #xffffff sum)))

;; 107.
(row23 "clos23/with-slots-40class-reordered-cache-thrash" 1000
  (let ((sum 0) (os *r23-ws-objs*))
    (dotimes (i 40)
      (let ((o (svref os (mod (+ s i) 40))))
        (with-slots (s0 s3 s4 s7) o
          (incf sum (+ s0 s3 s4 s7)))))
    (logand #xffffff sum)))

;; 108.
(row23 "cond23/case-32-1bignum-and-typecase-sized-vec" 1000
  (let ((sum 0) (ks *r23-cks*) (vs *r23-tcvs*))
    (dotimes (i 64)
      (let ((k (svref ks (mod (+ s i) 12))))
        (incf sum (case k
                    (1 1) (2 2) (3 3) (4 4) (5 5) (6 6) (7 7) (8 8)
                    (9 9) (10 10) (11 11) (12 12) (13 13) (14 14) (15 15) (16 16)
                    (:k17 17) (:k18 18) (:k19 19) (:k20 20) (:k21 21) (:k22 22) (:k23 23) (:k24 24)
                    (:k25 25) (:k26 26) (:k27 27) (:k28 28) (:k29 29) (:k30 30) (:k31 31)
                    (#.(ash 1 70) 99) (otherwise 0))))
      (let ((v (svref vs (logand (+ s i) 7))))
        (incf sum (typecase v
                    ((vector (unsigned-byte 8) 16) 1)
                    ((array double-float (*)) 2)
                    ((integer (0) (100)) 3)
                    (string 4)
                    (symbol 5)
                    (cons 6)
                    (double-float 7)
                    (character 8)
                    (otherwise 0)))))
    (logand #xffffff sum)))

;;; ============================================================================
;;; 8. IO23 & EVAL23 — Streams, Reader, Printer, Format & Eval/JIT (14 rows)
;;; ============================================================================

(defstruct r23-node val left right)

(let* ((shared-v #(1 2 3))
       (dotted (cons shared-v shared-v))
       (dag-root (let* ((leaf (make-r23-node :val 99))
                        (mid1 (make-r23-node :val 10 :left leaf :right leaf))
                        (mid2 (make-r23-node :val 20 :left mid1 :right leaf)))
                   (make-r23-node :val 1 :left mid1 :right mid2)))
       (wifs-backing (make-string 8192 :initial-element #\x))
       (wifs-disp (let ((d (make-array 4096 :element-type 'character
                                       :displaced-to wifs-backing :displaced-index-offset 100)))
                    (replace d "12345 67890" :start1 2000) d))
       (wstr-esc (with-output-to-string (out)
                   (write-char (code-char #x03B1) out)
                   (dotimes (i 80)
                     (write-string "hello \"quoted\" \\path\\ 0123456789 " out))))
       (eval-ht (let ((h (make-hash-table :test #'eql :size 20000)))
                  (dotimes (i 15000 h) (setf (gethash i h) (+ i 1)))))
       (sos-ascii "abcdefghijklmnopqrstuvwxyz0123456789")
       (fmtr-tab (formatter "~D tr~:@P, ~D item~:P | ~A~12,4T~A~2,4@T~D"))
       (wstr-case (concatenate 'string "hElLo " (string (code-char 945)) " wOrLd"))
       (dctrl "~A=~D; ")
       (flat-iter '(a 1 b 2 c 3 d 4 e 5 f 6 g 7 h 8 i 9 j 10))
       (rows-iter '((a 1) (b 2) (c 3) (d 4) (e 5) (f 6) (g 7) (h 8)))
       (bits-4k (let ((st (make-string 4096 :element-type 'base-char :initial-element #\0)))
                  (dotimes (i 4096 st) (when (oddp i) (setf (schar st i) #\1)))))
       (bits-wsrc (with-output-to-string (out)
                    (write-string "#*" out)
                    (write-string bits-4k out))))

  ;; 109. [BUG]
  (row23 "io23/format-dollar-zero-int-digits-bug-and-params" 2000
    (let* ((a (+ 0.25d0 (* (logand s 1) 0.5d0)))
           (b (+ 12.75d0 (* (logand s 3) 0.25d0)))
           (s1 (format nil "~2,0$" a))
           (s2 (format nil "~2,0$" 0.0d0))
           (s3 (format nil "~2,1,10,'0:$ | ~3,2,12@$" (- b) b)))
      (logand #xffffff (+ (sdigest23 s1) (sdigest23 s2) (sdigest23 s3)))))

  ;; 110. [BUG]
  (row23 "io23/printer-pprint-circle-dotted-tail-bug-and-struct-dag" 600
    (let ((*print-circle* t) (*print-pretty* t) (*print-right-margin* 60))
      (let ((s1 (with-output-to-string (out) (pprint-fill out dotted)))
            (s2 (prin1-to-string dag-root)))
        (logand #xffffff (+ (sdigest23 s1) (if (> (length s2) 20) 1 0))))))

  ;; 111.
  (row23 "io23/streams-displaced-wifs-slice" 1500
    (let ((idx 0))
      (with-input-from-string (in wifs-disp :start 2000 :end 2011 :index idx)
        (logand #xffffff (+ (read in) (read in) idx)))))

  ;; 112.
  (row23 "eval23/eval-hot-opt-key-flet-closure-no-tierup" 5
    (eval `(flet ((calc (a &optional (b 5)) (+ a b))
                  (calc2 (a &key (k 2)) (+ a k)))
             (let ((acc 0))
               (dotimes (i 12000 acc)
                 (setq acc (logand #xffffff (+ acc (calc i) (calc2 i :k (+ 1 (logand ,s 3)))))))))))

  ;; 113.
  (row23 "eval23/eval-hot-loop-in-macrolet-no-tierup" 5
    (eval `(macrolet ((inc-step (x) `(+ ,x 3)))
             (let ((acc 0))
               (dotimes (i 25000 acc)
                 (setq acc (logand #xffffff (+ acc (inc-step (+ i ,s))))))))))

  ;; 114.
  (row23 "eval23/compile-closures-and-mvb-no-template-reuse" 20
    (let* ((f1 (compile nil `(lambda (x)
                               (let ((k ,(+ s 3)))
                                 (lambda (y) (+ (* x k) y))))))
           (f2 (compile nil `(lambda (a b)
                               (multiple-value-bind (q r) (floor a b)
                                 (+ (* q ,(+ s 2)) r))))))
      (logand #xffffff (+ (funcall (funcall f1 4) 7) (funcall f2 53 6)))))

  ;; 115.
  (row23 "io23/printer-wide-string-escaped-prin1" 600
    (sdigest23 (let ((*print-pretty* nil)) (prin1-to-string wstr-esc))))

  ;; 116.
  (row23 "eval23/eval-hot-with-hash-table-iterator-no-tierup" 5
    (eval `(with-hash-table-iterator (nxt ',eval-ht)
             (let ((acc ,s))
               (loop
                 (multiple-value-bind (ok k v) (nxt)
                   (unless ok (return acc))
                   (setq acc (logand #xffffff (+ acc k v)))))))))

  ;; 117.
  (row23 "io23/streams-wide-promoted-string-out-write-string" 600
    (let ((sos (make-string-output-stream)))
      (write-char (code-char 955) sos)
      (dotimes (i 128)
        (write-string sos-ascii sos :start 2 :end 34))
      (let ((res (get-output-stream-string sos)))
        (close sos)
        (logand #xffffff (+ (length res) (char-code (char res 0)) (char-code (char res 100)))))))

  ;; 118.
  (row23 "eval23/eval-5arg-labels-tagbody-and-compound-typecase" 5
    (let ((r1 (eval `(labels ((mix (a b c d e) (logand #xffffff (+ a b c d e))))
                       (let ((acc ,s))
                         (dotimes (i 4000 acc)
                           (setq acc (mix acc i 3 5 7)))))))
          (r2 (eval `(let ((i 0) (j 0) (acc ,s))
                       (tagbody
                        outer
                          (when (>= i 150) (go done))
                          (setq j 0)
                        inner
                          (when (>= j 40) (incf i) (go outer))
                          (setq acc (logand #xffffff (+ acc i j))
                                j (1+ j))
                          (go inner)
                        done)
                       acc)))
          (r3 (eval `(let ((acc ,s)
                           (items (vector 1 2.5d0 "abc" '(1 2) #(3 4))))
                       (dotimes (i 6000 acc)
                         (let ((x (svref items (mod i 5))))
                           (setq acc (logand #xffffff
                                             (+ acc
                                                (typecase x
                                                  ((integer 0 10) (+ x 1))
                                                  (double-float 2)
                                                  ((simple-string 3) (length x))
                                                  (cons (car x))
                                                  (t 5)))))))))))
      (logand #xffffff (+ r1 r2 r3))))

  ;; 119.
  (row23 "io23/streams-fd-peek-nil-read-unread-char-loop" 20
    (with-open-file (in "src/core/pathnames.lisp" :direction :input)
      (let ((acc 0))
        (dotimes (i 2000 acc)
          (let ((c (peek-char nil in nil nil)))
            (unless c (return acc))
            (let ((c2 (read-char in)))
              (when (= (logand i 3) 0)
                (unread-char c2 in)
                (setq c2 (read-char in)))
              (setq acc (logand #xffffff (+ acc (char-code c) (char-code c2))))))))))

  ;; 120.
  (row23 "io23/format-tab-colinc-relative-and-wide-nested-case" 3000
    (let* ((n (1+ (logand s 1)))
           (s1 (with-output-to-string (out) (funcall fmtr-tab out n (+ n 1) "abc" "xy" s)))
           (s2 (format nil "~:(~@(~A~)~) | ~@(~:(~A~)~)" wstr-case wstr-case)))
      (logand #xffffff (+ (sdigest23 s1) (sdigest23 s2)))))

  ;; 121.
  (row23 "io23/format-empty-iter-dynamic-ctrl-and-at-colon-iter" 2000
    (let* ((s1 (format nil "~{~}" dctrl flat-iter))
           (s2 (format nil "~:@{(~A=~D)~:^ ~}" '(a 1) '(b 2) '(c 3) '(d 4) '(e 5) '(f 6)))
           (s3 (format nil "~:{~1*~D:~:*~A~:^,~}" rows-iter)))
      (logand #xffffff (+ (sdigest23 s1) (sdigest23 s2) (sdigest23 s3)))))

  ;; 122.
  (row23 "io23/read-wide-string-and-concat-bit-vector" 250
    (let* ((bv1 (with-input-from-string (in bits-wsrc) (read in)))
           (cat (make-concatenated-stream (make-string-input-stream "#*")
                                          (make-string-input-stream bits-4k)))
           (bv2 (read cat)))
      (close cat)
      (logand #xffffff (+ (length bv1) (sbit bv1 1000) (length bv2) (sbit bv2 1001))))))

(dolist (b (nreverse *adv-benches*))
  (adv-run (car b) (cdr b)))
