;;;; Adversarial micro-benchmarks, round 24: COL, SBCL and compiled CLISP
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

(defmacro repeat24 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row24 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat24 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun sdigest24 (s)
  (let ((h 0))
    (dotimes (i (length s) (logand h #xffffff))
      (setf h (logand #x1fffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP24 — Compiler Frontend, Optimizer, Regalloc & ARM64 Codegen (15 rows)
;;; ============================================================================

(declaim (inline comp24-div7)
         (ftype (function (fixnum) (values fixnum fixnum)) comp24-div7))
(defun comp24-div7 (x)
  (declare (type fixnum x))
  (floor x 7))

(declaim (notinline comp24-rot2)
         (ftype (function (double-float double-float) (values double-float double-float)) comp24-rot2))
(defun comp24-rot2 (x y)
  (values (- (* x 0.8d0) (* y 0.6d0))
          (+ (* x 0.6d0) (* y 0.8d0))))

(let ()
  ;; 1. ANSI correctness bug: inlined ftype-narrowed :copy drops secondary values across unwind-protect
  (row24 "comp24/uwp-inline-ftype-copy-drops-secondary-values-bug" 1
    (let ((acc 0) (cleanups 0))
      (declare (type fixnum acc cleanups))
      (dotimes (i 120000 (logand (+ acc cleanups) #x3fffffff))
        (declare (type fixnum i))
        (multiple-value-bind (q r)
            (unwind-protect
                 (comp24-div7 (+ i 13))
              (incf cleanups))
          (declare (type fixnum q))
          (let ((rv (if r (the fixnum r) 999)))
            (declare (type fixnum rv))
            (setf acc (logand (+ acc q (* rv 7)) #x3fffffff)))))))

  ;; 2. (unsigned-byte 63) and (and fixnum (integer 0 *)) types/bounds dropped
  (row24 "comp24/unsigned-byte-63-and-and-fixnum-types-dropped" 1
    (flet ((mix63 (u k)
             (declare (type (unsigned-byte 63) u)
                      (type (and fixnum (integer 0 *)) k))
             (let ((x (logand #x7fffffffffffffff (+ (* u 6364136223846793005) k 1))))
               (declare (type (unsigned-byte 63) x))
               (logxor x (ash x -17) (the fixnum (isqrt k))))))
      (let ((u 123456789) (acc 0))
        (declare (type (unsigned-byte 63) u) (type fixnum acc))
        (dotimes (i 250000 (logand (+ acc (logand u #x3fffffff)) #x3fffffff))
          (declare (type (and fixnum (integer 0 *)) i))
          (setf u (mix63 u i))
          (setf acc (logand (+ acc (logand u #xffff)) #x3fffffff))))))

  ;; 3. mv-bind const-div double SDIV and signed rem/mod
  (row24 "comp24/mv-bind-const-div-double-sdiv-and-signed-mod-rem" 1
    (flet ((step-div (x)
             (declare (type fixnum x))
             (multiple-value-bind (q1 r1) (truncate x 16)
               (declare (type fixnum q1 r1))
               (multiple-value-bind (q2 r2) (truncate x 10)
                 (declare (type fixnum q2 r2))
                 (+ q1 r1 q2 r2
                    (the fixnum (rem x 16))
                    (the fixnum (mod x 10))
                    (the fixnum (mod x 7)))))))
      (let ((acc 0))
        (declare (type fixnum acc))
        (dotimes (r 25 (logand acc #x3fffffff))
          (declare (ignore r))
          (dotimes (i 20000)
            (declare (type fixnum i))
            (let ((x (- (the fixnum (* i 37)) 370000)))
              (declare (type fixnum x))
              (setf acc (logand (+ acc (the fixnum (step-div x))) #x3fffffff))))))))

  ;; 4. declaim ftype, local declare ftype, and (the (values ...)) secondary types ignored
  (row24 "comp24/declaim-local-ftype-and-the-values-types-ignored" 1
    (flet ((local-mix (a b)
             (+ (* a 1.25d0) (* b 0.75d0))))
      (declare (ftype (function (double-float double-float) double-float) local-mix))
      (let ((x 1.5d0) (y 0.5d0) (acc 0.0d0))
        (declare (type double-float x y acc))
        (dotimes (i 120000 (logand (truncate (* acc 100.0d0)) #x3fffffff))
          (declare (type fixnum i))
          (multiple-value-bind (nx ny)
              (the (values double-float double-float) (comp24-rot2 x y))
            (setf x nx y ny)
            (incf acc (+ (local-mix nx ny) (* ny 0.25d0))))))))

  ;; 5. mv-bind / &optional nonneg-float decls and (if (minusp x) ... (sqrt x)) branch narrowing
  (row24 "comp24/mv-bind-opt-key-decls-and-minusp-sqrt-branch-narrow" 1
    (flet ((opt-sqrt (a &optional (b 2.0d0))
             (declare (type (double-float 0.0d0 *) a b))
             (+ (the double-float (sqrt a)) (the double-float (sqrt b))))
           (guard-minusp (x)
             (declare (type double-float x))
             (if (minusp x) 0.0d0 (the double-float (sqrt x)))))
      (let* ((n 4096)
             (v (make-array n :element-type 'double-float))
             (sum 0.0d0))
        (declare (type (simple-array double-float (*)) v) (type double-float sum))
        (dotimes (i n) (setf (aref v i) (+ 1.0d0 (* 0.25d0 (float i 1.0d0)))))
        (dotimes (r 20 (logand (truncate sum) #x3fffffff))
          (declare (ignore r))
          (dotimes (i n)
            (let ((x (aref v i)))
              (declare (type double-float x))
              (multiple-value-bind (p q) (values x (+ x 1.0d0))
                (declare (type (double-float 0.0d0 *) p q))
                (incf sum (+ (the double-float (sqrt p))
                             (the double-float (sqrt q))
                             (the double-float (opt-sqrt x (+ x 0.5d0)))
                             (the double-float (guard-minusp x)))))))))))

  ;; 6. multiple-value-prog1 and shiftf heap-vector allocation
  (row24 "comp24/multiple-value-prog1-and-shiftf-heap-vector-alloc" 1
    (let* ((n 4096)
           (a (make-array n :element-type 'fixnum))
           (acc 0) (side 0))
      (declare (type (simple-array fixnum (*)) a) (type fixnum acc side))
      (dotimes (i n) (setf (aref a i) (+ (* i 7) 3)))
      (dotimes (r 30 (logand (+ acc side) #x3fffffff))
        (declare (ignore r))
        (dotimes (i n)
          (declare (type fixnum i))
          (let ((x (aref a i)))
            (declare (type fixnum x))
            (let ((m (multiple-value-prog1 (max x 100)
                       (incf side))))
              (declare (type fixnum m))
              (multiple-value-bind (u v)
                  (multiple-value-prog1 (values (+ x 1) (logxor x 255))
                    (incf side))
                (declare (type fixnum u v))
                (let ((old (shiftf (aref a i) (logand (+ x 3) #xffff))))
                  (declare (type fixnum old))
                  (setf acc (logand (+ acc m u v old) #x3fffffff))))))))))

  ;; 7. equal unspecialized on typed scalars and literals
  (row24 "comp24/equal-unspecialized-on-typed-scalars-and-literals" 1
    (let* ((n 4096)
           (da (make-array n :element-type 'double-float))
           (ua (make-array n :element-type '(unsigned-byte 64)))
           (ia (make-array n :element-type 'fixnum))
           (sa (make-string n :element-type 'base-char))
           (hits 0))
      (declare (type (simple-array double-float (*)) da)
               (type (simple-array (unsigned-byte 64) (*)) ua)
               (type (simple-array fixnum (*)) ia)
               (type simple-base-string sa)
               (type fixnum hits))
      (dotimes (i n)
        (setf (aref da i) (+ 1.0d0 (* 0.25d0 (float (logand i 7) 1.0d0)))
              (aref ua i) (+ #x1000000000000000 (logand i 7))
              (aref ia i) (logand i 7)
              (schar sa i) (code-char (+ 97 (logand i 7)))))
      (dotimes (r 25 (logand hits #x3fffffff))
        (declare (ignore r))
        (dotimes (i n)
          (when (equal (aref ia i) 3) (incf hits 1))
          (when (equal (schar sa i) #\d) (incf hits 2))
          (when (equal (+ (aref da i) 0.5d0) 2.0d0) (incf hits 4))
          (when (equal (logand #xffffffffffffffff (+ (aref ua i) 1)) #x1000000000000004)
            (incf hits 8))))))

  ;; 8. local return-from on escaping block emits runtime dynamic throw
  (row24 "comp24/local-return-from-escaping-block-runtime-throw" 1
    (flet ((compute (x flag)
             (declare (type fixnum x))
             (block done
               (let ((abort (when flag (lambda () (return-from done -1)))))
                 (when abort (funcall abort))
                 (let ((y (+ (* x 3) 7)))
                   (declare (type fixnum y))
                   (when (plusp y)
                     (return-from done (logxor y 255)))
                   0)))))
      (let ((acc 0))
        (declare (type fixnum acc))
        (dotimes (i 200000 (logand acc #x3fffffff))
          (declare (type fixnum i))
          (setf acc (logand (+ acc (the fixnum (compute i nil))) #x3fffffff))))))

  ;; 9. flet ((setf name) ...) allocates heap closure and calls indirectly
  (row24 "comp24/flet-setf-local-fn-closure-alloc-and-indirect-call" 1
    (let* ((n 4096)
           (buf (make-array n :element-type 'double-float :initial-element 1.0d0))
           (acc 0.0d0))
      (declare (type (simple-array double-float (*)) buf) (type double-float acc))
      (flet ((cell (i)
               (declare (type fixnum i))
               (aref buf i))
             ((setf cell) (val i)
               (declare (type double-float val) (type fixnum i))
               (setf (aref buf i) val)))
        (dotimes (r 40 (logand (truncate acc) #x3fffffff))
          (declare (ignore r))
          (dotimes (i n)
            (declare (type fixnum i))
            (let ((v (+ (the double-float (cell i)) 0.125d0)))
              (declare (type double-float v))
              (setf (cell i) v)
              (incf acc v)))))))

  ;; 10. reduce with standard fn + :initial-value and #'min / #'*
  (row24 "comp24/reduce-standard-fn-with-init-and-mul-min-generic" 1
    (let* ((n 4096)
           (da (make-array n :element-type 'double-float))
           (iv (make-array n :element-type 'fixnum))
           (fsum 0.0d0) (isum 0))
      (declare (type (simple-array double-float (*)) da)
               (type (simple-array fixnum (*)) iv)
               (type double-float fsum) (type fixnum isum))
      (dotimes (i n)
        (setf (aref da i) (+ 1.0d0 (* 0.0001d0 (float (logand i 31) 1.0d0)))
              (aref iv i) (+ 1 (logand i 7))))
      (dotimes (r 25 (logand (+ isum (truncate fsum)) #x3fffffff))
        (declare (ignore r))
        (incf fsum (+ (the double-float (reduce #'+ da :initial-value 0.0d0))
                      (the double-float (reduce #'min da))
                      (the double-float (reduce #'max da :initial-value -1.0d9))))
        (setf isum (logand (+ isum
                              (the fixnum (reduce #'+ iv :initial-value 0))
                              (the fixnum (reduce #'min iv)))
                           #x3fffffff)))))

  ;; 11. elt and (setf elt) on adjustable/fill-pointer typed vectors
  (row24 "comp24/elt-and-setf-elt-on-adjustable-fill-pointer-vectors" 1
    (flet ((pass (dv uv n)
             (declare (type (vector double-float) dv)
                      (type (vector (unsigned-byte 8)) uv)
                      (type fixnum n))
             (let ((facc 0.0d0) (iacc 0))
               (declare (type double-float facc) (type fixnum iacc))
               (dotimes (i n (values facc iacc))
                 (declare (type fixnum i))
                 (let ((d (the double-float (elt dv i)))
                       (u (the (unsigned-byte 8) (elt uv i))))
                   (setf (elt dv i) (+ d 0.125d0)
                         (elt uv i) (logand (+ u 1) #xff))
                   (incf facc d)
                   (setf iacc (logand (+ iacc u) #x3fffffff)))))))
      (let* ((n 4096)
             (dv (make-array n :element-type 'double-float :fill-pointer n :adjustable t :initial-element 0.5d0))
             (uv (make-array n :element-type '(unsigned-byte 8) :fill-pointer n :adjustable t :initial-element 3))
             (fsum 0.0d0) (isum 0))
        (declare (type double-float fsum) (type fixnum isum))
        (dotimes (r 25 (logand (+ isum (truncate fsum)) #x3fffffff))
          (declare (ignore r))
          (multiple-value-bind (f k) (pass dv uv n)
            (declare (type double-float f) (type fixnum k))
            (incf fsum f)
            (setf isum (logand (+ isum k) #x3fffffff)))))))

  ;; 12. array loop versioning aborted by stencil offsets, umulh, inot, dpb
  (row24 "comp24/array-loop-versioning-aborted-by-stencil-umulh-inot-dpb" 1
    (flet ((stencil-pass (in out n)
             (declare (type (simple-array double-float (*)) in out)
                      (type (integer 2 1000000) n))
             (let ((acc 0.0d0))
               (declare (type double-float acc))
               (loop for i fixnum from 1 below (1- n) do
                 (let ((v (* 0.25d0 (+ (aref in (1- i)) (* 2.0d0 (aref in i)) (aref in (1+ i))))))
                   (declare (type double-float v))
                   (setf (aref out i) v)
                   (incf acc v)))
               acc))
           (bit-pass (ua n)
             (declare (type (simple-array (unsigned-byte 64) (*)) ua)
                      (type (integer 1 1000000) n))
             (let ((acc 0))
               (declare (type (unsigned-byte 64) acc))
               (dotimes (i n acc)
                 (let* ((u (aref ua i))
                        (r (rem u 7))
                        (w (dpb r (byte 8 8) (logand #xffffffffffffffff (lognot u)))))
                   (declare (type (unsigned-byte 64) u r w))
                   (setf acc (logand #xffffffffffffffff (logxor acc w))))))))
      (let* ((n 4096)
             (in (make-array n :element-type 'double-float :initial-element 1.5d0))
             (out (make-array n :element-type 'double-float :initial-element 0.0d0))
             (ua (make-array n :element-type '(unsigned-byte 64)))
             (fsum 0.0d0) (usum 0))
        (declare (type double-float fsum) (type (unsigned-byte 64) usum))
        (dotimes (i n) (setf (aref ua i) (+ #x123456789 (* i 17))))
        (dotimes (r 40 (logand (+ (truncate fsum) (logand usum #x3fffffff)) #x3fffffff))
          (declare (ignore r))
          (incf fsum (the double-float (stencil-pass in out n)))
          (setf usum (logxor usum (the (unsigned-byte 64) (bit-pass ua n))))))))

  ;; 13. branchy float / f32 / multi-phi diamonds miss FCSEL/CSEL
  (row24 "comp24/branchy-float-f32-and-multi-phi-diamond-no-csel" 1
    (let* ((n 4096)
           (da (make-array n :element-type 'double-float))
           (fa (make-array n :element-type 'single-float))
           (ia (make-array n :element-type 'fixnum))
           (dacc 0.0d0) (facc 0.0f0) (isum 0) (icnt 0) (st 1234567))
      (declare (type (simple-array double-float (*)) da)
               (type (simple-array single-float (*)) fa)
               (type (simple-array fixnum (*)) ia)
               (type double-float dacc) (type single-float facc)
               (type fixnum isum icnt st))
      (dotimes (i n)
        (setf st (logand (+ (* st 1103515245) 12345) #x7fffffff))
        (let ((sgn (if (zerop (logand st #x10000)) 1 -1)))
          (declare (type fixnum sgn))
          (setf (aref da i) (* (float sgn 1.0d0) (+ 0.25d0 (* 0.01d0 (logand i 63))))
                (aref fa i) (* (float sgn 1.0f0) (+ 0.25f0 (* 0.01f0 (logand i 63))))
                (aref ia i) (* sgn (+ 1 (logand i 63))))))
      (dotimes (r 40 (logand (+ isum icnt (truncate dacc) (truncate facc)) #x3fffffff))
        (declare (ignore r))
        (dotimes (i n)
          (let ((d (aref da i)) (f (aref fa i)) (k (aref ia i)))
            (declare (type double-float d) (type single-float f) (type fixnum k))
            (if (> d 0.0d0) (incf dacc d) (decf dacc (* d 0.5d0)))
            (incf facc (if (> f 0.0f0) f 0.0f0))
            (when (> k 0)
              (incf isum k)
              (incf icnt)))))))

  ;; 14. counted-loop unroll misses u32/i32/u8-store/shift/select ops
  (row24 "comp24/counted-loop-unroll-misses-u32-i32-svref-shift-select" 1
    (flet ((hash-u32 (v n)
             (declare (type (simple-array (unsigned-byte 32) (*)) v)
                      (type (integer 0 1000000) n))
             (let ((h 2166136261))
               (declare (type (unsigned-byte 64) h))
               (dotimes (i n h)
                 (let ((x (aref v i)))
                   (declare (type (unsigned-byte 32) x))
                   (setf h (logand #xffffffffffffffff
                                   (logxor (+ h x) (ash x -5) (ash x 3))))))))
           (clamp-u8 (src dst n)
             (declare (type (simple-array (signed-byte 32) (*)) src)
                      (type (simple-array (unsigned-byte 8) (*)) dst)
                      (type (integer 0 1000000) n))
             (let ((s 0))
               (declare (type fixnum s))
               (dotimes (i n s)
                 (let* ((x (aref src i))
                        (c (min 255 (max 0 (ash x -2)))))
                   (declare (type fixnum x c))
                   (setf (aref dst i) c)
                   (incf s c))))))
      (let* ((n 8192)
             (u32 (make-array n :element-type '(unsigned-byte 32)))
             (i32 (make-array n :element-type '(signed-byte 32)))
             (u8  (make-array n :element-type '(unsigned-byte 8) :initial-element 0))
             (acc 0))
        (declare (type fixnum acc))
        (dotimes (i n)
          (setf (aref u32 i) (logand (+ (* i 2654435761) 17) #xffffffff)
                (aref i32 i) (- (logand (* i 131) 2047) 512)))
        (dotimes (r 30 (logand acc #x3fffffff))
          (declare (ignore r))
          (setf acc (logand (+ acc
                               (logand (the (unsigned-byte 64) (hash-u32 u32 n)) #x3fffffff)
                               (the fixnum (clamp-u8 i32 u8 n)))
                            #x3fffffff))))))

  ;; 15. GVN misses i64->f32, extract-word-field, irem, and u64 abs unspecialized
  (row24 "comp24/gvn-misses-i64-f32-imadd-irem-bitfields-and-u64-abs" 1
    (let* ((n 4096)
           (ua (make-array n :element-type '(unsigned-byte 64)))
           (ia (make-array n :element-type 'fixnum))
           (facc 0.0f0) (iacc 0))
      (declare (type (simple-array (unsigned-byte 64) (*)) ua)
               (type (simple-array fixnum (*)) ia)
               (type single-float facc) (type fixnum iacc))
      (dotimes (i n)
        (setf (aref ua i) (+ #x1000000000000000 (* i 2654435761))
              (aref ia i) (+ 100 (* i 17))))
      (dotimes (r 25 (logand (+ iacc (truncate facc)) #x3fffffff))
        (declare (ignore r))
        (dotimes (i n)
          (let* ((u (aref ua i))
                 (x (aref ia i))
                 (d (+ 3 (logand i 15)))
                 (f1 (float x 1.0f0))
                 (f2 (float x 1.0f0))
                 (b1 (ldb (byte 12 8) u))
                 (b2 (ldb (byte 12 8) u))
                 (m1 (rem x d))
                 (m2 (rem x d))
                 (au (abs u)))
            (declare (type (unsigned-byte 64) u au)
                     (type fixnum x d b1 b2 m1 m2)
                     (type single-float f1 f2))
            (incf facc (+ f1 f2))
            (setf iacc (logand (+ iacc b1 b2 m1 m2 (logand au #xffff)) #x3fffffff))))))))

;;; ============================================================================
;;; 2. GC24 — GC, Write Barriers, Trampolines, OS/Time & Runtime (12 rows)
;;; ============================================================================

(defstruct r24-v4
  (x 0.0d0 :type double-float)
  (y 0.0d0 :type double-float)
  (z 0.0d0 :type double-float)
  (w 0.0d0 :type double-float))

(defstruct r24-mix12
  (d0 0.0d0 :type double-float) (d1 0.0d0 :type double-float)
  (d2 0.0d0 :type double-float) (d3 0.0d0 :type double-float)
  (d4 0.0d0 :type double-float) (d5 0.0d0 :type double-float)
  (p0 nil) (p1 nil) (p2 nil) (p3 nil) (p4 nil) (p5 nil))

(declaim (notinline r24-add20 r24-prod16 r24-pick80 r24-mv4 r24-case64 r24-key32 r24-dx-rest-sum))
(defun r24-add20 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20)
  (declare (fixnum a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20))
  (+ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20))

(defun r24-prod16 (x)
  (declare (fixnum x))
  (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7)
          (+ x 8) (+ x 9) (+ x 10) (+ x 11) (+ x 12) (+ x 13) (+ x 14) (+ x 15)))

(defun r24-pick80 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                   b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                   c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
                   d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
                   e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15)
  (declare (ignore a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                   b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                   c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
                   d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
                   e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14)
           (fixnum a0 b0 c0 d0 e0 e15))
  (+ a0 b0 c0 d0 e0 e15))

(defun r24-mv4 (x)
  (declare (fixnum x))
  (values x (+ x 1) (+ x 2) (+ x 3)))

(defun r24-case64 (k)
  (case k
    (:k0 0) (:k1 1) (:k2 2) (:k3 3) (:k4 4) (:k5 5) (:k6 6) (:k7 7)
    (:k8 8) (:k9 9) (:k10 10) (:k11 11) (:k12 12) (:k13 13) (:k14 14) (:k15 15)
    (:k16 16) (:k17 17) (:k18 18) (:k19 19) (:k20 20) (:k21 21) (:k22 22) (:k23 23)
    (:k24 24) (:k25 25) (:k26 26) (:k27 27) (:k28 28) (:k29 29) (:k30 30) (:k31 31)
    (:k32 32) (:k33 33) (:k34 34) (:k35 35) (:k36 36) (:k37 37) (:k38 38) (:k39 39)
    (:k40 40) (:k41 41) (:k42 42) (:k43 43) (:k44 44) (:k45 45) (:k46 46) (:k47 47)
    (:k48 48) (:k49 49) (:k50 50) (:k51 51) (:k52 52) (:k53 53) (:k54 54) (:k55 55)
    (:k56 56) (:k57 57) (:k58 58) (:k59 59) (:k60 60) (:k61 61) (:k62 62) (:k63 63)
    (otherwise 99)))

(defun r24-key32 (&key (k0 0) (k1 0) (k2 0) (k3 0) (k4 0) (k5 0) (k6 0) (k7 0)
                       (k8 0) (k9 0) (k10 0) (k11 0) (k12 0) (k13 0) (k14 0) (k15 0)
                       (k16 0) (k17 0) (k18 0) (k19 0) (k20 0) (k21 0) (k22 0) (k23 0)
                       (k24 0) (k25 0) (k26 0) (k27 0) (k28 0) (k29 0) (k30 0) (k31 0)
                       &allow-other-keys)
  (declare (ignore k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
                   k16 k17 k18 k19 k20 k21 k22 k23 k24 k25 k26 k27 k28 k29 k30 k31)
           (fixnum k0 k1))
  (+ k0 k1))

(defun r24-dx-rest-sum (a b &rest more)
  (declare (dynamic-extent more) (fixnum a b))
  (let ((acc (+ a b)))
    (declare (fixnum acc))
    (dolist (x more acc)
      (incf acc (the fixnum x)))))

(let* ((alpha (code-char #x03B1))
       (bloom-strs (let ((v (make-array 128)))
                     (dotimes (i 128 v)
                       (setf (svref v i) (make-string 16 :initial-element #\b)))))
       (bloom-pages (let ((p (make-array 4)))
                      (dotimes (k 4 p)
                        (let ((pg (make-array 2048)))
                          (dotimes (j 2048) (setf (svref pg j) (svref bloom-strs (logand j 127))))
                          (setf (svref p k) pg)))))
       (wtargets (let ((v (make-array 1024)))
                   (dotimes (i 1024 v)
                     (setf (svref v i) (make-string 16 :initial-element #\a)))))
       (wring (make-array 2 :initial-element nil))
       (widx 0)
       (mring (make-array 2 :initial-element nil))
       (mslot 0)
       (mix-structs (let ((v (make-array 36000)))
                      (dotimes (i 36000 v)
                        (setf (svref v i) (make-r24-mix12 :d0 (float i 1.0d0) :p1 i))))))
  (flet ((churn-4mb (seed)
           (let ((acc seed))
             (declare (fixnum acc))
             (dotimes (j 520 acc)
               (let ((tmp (make-array 1024 :element-type '(unsigned-byte 64) :initial-element j)))
                 (incf acc (logand #xff (aref tmp 0))))))))
    (churn-4mb 1)
    (churn-4mb 2)
    (dotimes (k 4) (setf (char (svref wtargets k) 0) alpha))
    (setf widx 4)

    ;; 16.
    (row24 "gc24/widen-old-bstr-rev-table-shared-key-quadratic-probe" 2
      (let* ((shared (make-array 4096 :initial-element (copy-seq "shared-key")))
             (c (churn-4mb s))
             (st (svref wtargets (logand widx 1023))))
        (setf (svref wring (logand widx 1)) shared)
        (incf widx)
        (incf c (churn-4mb (+ s 1)))
        (setf (char st 0) alpha)
        (logand #xffffff (+ c (char-code (char st 0)) (length (svref shared 0))
                            (length (svref bloom-pages 0))))))

    ;; 17.
    (row24 "gc24/old-adjustable-f64-and-raw-struct-mprotect-trap-storm" 2
      (let ((adj (make-array 128))
            (vs (make-array 4096))
            (sum 0.0d0)
            (acc 0))
        (declare (double-float sum) (fixnum acc))
        (dotimes (i 128)
          (setf (svref adj i)
                (make-array 256 :element-type 'double-float
                                :fill-pointer 256 :adjustable t :initial-element 1.0d0)))
        (dotimes (i 4096)
          (setf (svref vs i) (make-r24-v4 :x 1.0d0 :y 2.0d0 :z 3.0d0 :w 4.0d0)))
        (setf (svref mring (logand mslot 1)) (cons adj vs))
        (incf mslot)
        (incf acc (churn-4mb s))
        (dotimes (i 128) (incf sum (incf (aref (svref adj i) 0) 0.5d0)))
        (do ((i 0 (+ i 16))) ((>= i 4096)) (incf sum (incf (r24-v4-x (svref vs i)) 0.25d0)))
        (incf acc (churn-4mb (+ s 1)))
        (dotimes (i 128) (incf sum (incf (aref (svref adj i) 1) 0.5d0)))
        (do ((i 0 (+ i 16))) ((>= i 4096)) (incf sum (incf (r24-v4-y (svref vs i)) 0.25d0)))
        (logand #xffffff (+ acc (truncate sum)))))

    ;; 18.
    (row24 "gc24/dirty-16kb-page-sparse-mixed-raw-struct-gc-scan" 2
      (let ((acc s))
        (declare (fixnum acc))
        (dotimes (round 2)
          (do ((i 0 (+ i 144))) ((>= i 36000))
            (let ((c (cons (+ s i round) i)))
              (setf (r24-mix12-p0 (svref mix-structs i)) c)
              (incf acc (logand #xff (car c)))))
          (dotimes (j 520)
            (let ((tmp (make-array 1024 :element-type '(unsigned-byte 64) :initial-element j)))
              (incf acc (logand #xff (aref tmp 0))))))
        (logand #xffffff acc)))

    ;; 19.
    (row24 "gc24/directory-non-wild-existing-file-full-readdir-scan" 1
      (let ((p #P"/usr/bin/env") (acc s))
        (declare (fixnum acc))
        (dotimes (i 20)
          (let ((res (directory p)))
            (incf acc (length res))))
        (logand #xffffff acc)))

    ;; 20.
    (row24 "gc24/ensure-directories-exist-deep-existing-path-prefix-stat-loop" 1
      (let ((p #P"/usr/share/zoneinfo/America/Indiana/Indianapolis") (acc s))
        (declare (fixnum acc))
        (dotimes (i 200)
          (multiple-value-bind (res created) (ensure-directories-exist p)
            (incf acc (if (and res (not created)) 1 0))))
        (logand #xffffff acc)))

    ;; 21.
    (row24 "gc24/file-position-buffered-input-stream-lseek-syscall" 1
      (with-open-file (st "/etc/hosts" :direction :input)
        (let ((acc s))
          (declare (fixnum acc))
          (read-char st nil)
          (dotimes (i 5000)
            (incf acc (the fixnum (or (file-position st) 0))))
          (logand #xffffff acc))))

    ;; 22.
    (row24 "gc24/apply-17leading-args-variadic-rest-list-and-vec-alloc" 1
      (let ((f #'r24-add20) (tail3 (list 18 19 20)) (acc 0))
        (declare (fixnum acc))
        (dotimes (j 4000)
          (incf acc (apply f s (+ j 1) (+ j 2) (+ j 3) (+ j 4) (+ j 5) (+ j 6)
                           (+ j 7) (+ j 8) (+ j 9) (+ j 10) (+ j 11) (+ j 12)
                           (+ j 13) (+ j 14) (+ j 15) (+ j 16) tail3)))
        (logand #xffffff acc)))

    ;; 23.
    (row24 "gc24/apply-mul-sub-lt-with-leading-arg-double-alloc-trampoline" 1
      (let ((lst18-ones (list 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2 3))
            (lst18-asc  (list 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18))
            (acc 0))
        (declare (fixnum acc))
        (dotimes (j 3000)
          (let ((v (+ s (logand j 63))))
            (declare (fixnum v))
            (incf acc (+ (apply #'* v lst18-ones)
                         (apply #'- (+ v 200) lst18-asc)
                         (if (apply #'< 0 lst18-asc) 1 0)))))
        (logand #xffffff acc)))

    ;; 24.
    (row24 "gc24/mvcall-5-producers-80-values-past-64arg-stack-cap" 1
      (let ((fn #'r24-pick80) (acc 0))
        (declare (fixnum acc))
        (dotimes (j 2500)
          (let ((x (+ s j)))
            (declare (fixnum x))
            (incf acc (multiple-value-call fn
                        (r24-prod16 x)
                        (r24-prod16 (+ x 1))
                        (r24-prod16 (+ x 2))
                        (r24-prod16 (+ x 3))
                        (r24-prod16 (+ x 4))))))
        (logand #xffffff acc)))

    ;; 25.
    (row24 "gc24/mv-prog1-and-uwp-normal-exit-heap-vector-and-closure-alloc" 1
      (let ((acc 0) (side 0))
        (declare (fixnum acc side))
        (dotimes (i 8000)
          (multiple-value-bind (a b c d)
              (unwind-protect
                  (multiple-value-prog1 (r24-mv4 (+ s i))
                    (incf side 1))
                (incf side 2))
            (declare (fixnum a b c d))
            (incf acc (+ a b c d))))
        (logand #xffffff (+ acc side))))

    ;; 26.
    (row24 "gc24/sym-case-and-key-table-epoch-rehash-on-widen-and-minor-gc" 1
      (let ((acc s))
        (declare (fixnum acc))
        (dotimes (i 150)
          (let* ((st (make-string 16 :initial-element #\a))
                 (box (cons st i)))
            (setf (char (car box) 0) alpha)
            (incf acc (+ (r24-case64 :r24-miss)
                         (r24-key32 :k0 i :k1 1 :r24-extra 7 :allow-other-keys t)
                         (char-code (char (car box) 0))))))
        (logand #xffffff acc)))

    ;; 27.
    (row24 "gc24/dynamic-extent-rest-args-ignored-heap-cons-churn" 1
      (let ((acc 0))
        (declare (fixnum acc))
        (dotimes (i 10000)
          (incf acc (r24-dx-rest-sum s i 1 2 3 4 5 6 7 8 9 10 11 12 13 14)))
        (logand #xffffff acc)))))

;;; ============================================================================
;;; 3. NUM24 — Numerics, Bignums, Floats, Ratios, Complex & Bitwise (15 rows)
;;; ============================================================================

(let ((u1 (make-array 64))
      (u2 (make-array 64))
      (dfv-big (make-array 64))
      (sfv-big (make-array 64))
      (bnv-70 (make-array 64))
      (bnv-130 (make-array 64))
      (bnv-256 (make-array 64))
      (bnv-4l (make-array 64))
      (bsv-32 (make-array 64))
      (ops10 (vector boole-and boole-ior boole-xor boole-eqv boole-nand boole-nor
                     boole-andc1 boole-andc2 boole-orc1 boole-orc2))
      (dfv-cmp (make-array 64))
      (rv-cmp (make-array 64))
      (bnv-180 (make-array 64))
      (dfv-66 (make-array 64))
      (dfv-100 (make-array 64))
      (sfv-80 (make-array 64))
      (bl32 (loop for i from 0 below 32 collect (+ (ash (+ 100 i) 192) (* i #x123456789))))
      (r1v (make-array 64)))
  (dotimes (i 64)
    (let ((v66 (scale-float (+ 1.25d0 (* i 0.03125d0)) (+ 66 (logand i 15)))))
      (setf (svref u1 i) (+ (ash 1 63) (* i 1000003) #x12345678)
            (svref u2 i) (+ (ash 1 63) (* i 999983) #x87654321)
            (svref dfv-big i) (+ 1.0d25 (* i 1.0d22))
            (svref sfv-big i) (+ 1.0f24 (* i 1.0f21))
            (svref bnv-70 i) (+ (ash 1 70) (* i 1000003))
            (svref bnv-130 i) (+ (ash (+ 100 i) 130) (* i 999983))
            (svref bnv-256 i) (+ (ash (+ 100003 (* i 97)) 256) (* i 123456789))
            (svref bnv-4l i) (+ (ash (+ 100003 (* i 97)) 256)
                                (ash (+ 50009 (* i 31)) 128) (* i 7777))
            (svref bsv-32 i) (byte (+ 32 (logand i 15)) (+ 64 (logand i 31)))
            (svref dfv-cmp i) (+ 1.0d0 (* i 0.25d0))
            (svref rv-cmp i) (/ (+ 1 i) 10)
            (svref bnv-180 i) (logxor (ash (+ 100003 (* i 97)) 180)
                                      (ash (+ 50009 (* i 31)) 64) (+ 777 i))
            (svref dfv-66 i) (if (evenp i) (- v66) v66)
            (svref dfv-100 i) (if (evenp i) (scale-float (+ 1.375d0 (* i 0.015625d0)) 100)
                                            (scale-float (+ 1.375d0 (* i 0.015625d0)) -100))
            (svref sfv-80 i) (if (evenp i) (scale-float (+ 1.375f0 (* i 0.015625f0)) 80)
                                           (scale-float (+ 1.375f0 (* i 0.015625f0)) -80))
            (svref r1v i) (/ (+ 20000003 (* i 7)) (+ 30000001 (* i 5))))))

  ;; 28.
  (row24 "num24/boole-ops-1limb-u64-bignums" 1
    (let ((acc 0))
      (dotimes (k 50000 acc)
        (let* ((j (logand k 63)) (a (svref u1 j)) (b (svref u2 j))
               (v1 (logandc2 a b)) (v2 (logorc2 a b)) (v3 (lognand a b))
               (v4 (lognor a b)) (v5 (logeqv a b)))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 40) v1) (ldb (byte 12 40) v2)
                               (ldb (byte 12 40) v3) (ldb (byte 12 40) v4)
                               (ldb (byte 12 40) v5))))))))

  ;; 29.
  (row24 "num24/u64-1limb-logops-and-ash" 1
    (let ((acc 0))
      (dotimes (k 60000 acc)
        (let* ((j (logand k 63)) (a (svref u1 j)) (b (svref u2 j))
               (v1 (logand a b)) (v2 (logior a b)) (v3 (logxor a b))
               (v4 (ash a -3)) (v5 (ash b 3)))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 40) v1) (ldb (byte 12 40) v2)
                               (ldb (byte 12 40) v3) (ldb (byte 12 40) v4)
                               (ldb (byte 12 40) v5))))))))

  ;; 30.
  (row24 "num24/fround-ffloor-fceil-ftrunc-float-by-bignum" 1
    (let ((acc 0))
      (dotimes (k 15000 acc)
        (let* ((j (logand k 63)) (b (svref bnv-70 j)))
          (multiple-value-bind (q1 r1) (ffloor (svref dfv-big j) b)
            (multiple-value-bind (q2 r2) (ftruncate (svref sfv-big j) b)
              (multiple-value-bind (q3 r3) (fceiling (svref dfv-big j) b)
                (multiple-value-bind (q4 r4) (fround (svref sfv-big j) b)
                  (setf acc (logand #x3fffffff
                                    (+ (* 31 acc) (truncate q1) (truncate q2)
                                       (truncate q3) (truncate q4)
                                       (if (minusp r1) 1 0) (if (minusp r2) 2 0)
                                       (if (minusp r3) 4 0) (if (minusp r4) 8 0))))))))))))

  ;; 31.
  (row24 "num24/floor-ceil-trunc-round-float-by-bignum" 1
    (let ((acc 0))
      (dotimes (k 20000 acc)
        (let* ((j (logand k 63)) (b (svref bnv-70 j)))
          (multiple-value-bind (q1 r1) (floor (svref dfv-big j) b)
            (multiple-value-bind (q2 r2) (truncate (svref sfv-big j) b)
              (multiple-value-bind (q3 r3) (ceiling (svref dfv-big j) b)
                (multiple-value-bind (q4 r4) (round (svref sfv-big j) b)
                  (setf acc (logand #x3fffffff
                                    (+ (* 31 acc) (ldb (byte 12 0) q1) (ldb (byte 12 0) q2)
                                       (ldb (byte 12 0) q3) (ldb (byte 12 0) q4)
                                       (if (minusp r1) 1 0) (if (minusp r2) 2 0)
                                       (if (minusp r3) 4 0) (if (minusp r4) 8 0))))))))))))

  ;; 32.
  (row24 "num24/multi-arg-logops-4arg-bignums" 1
    (let ((acc 0))
      (dotimes (k 25000 acc)
        (let* ((j (logand k 63))
               (ba (svref bnv-130 j)) (bb (svref bnv-130 (logand (+ j 1) 63)))
               (bc (svref bnv-130 (logand (+ j 2) 63))) (bd (svref bnv-130 (logand (+ j 3) 63))))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 0) (logand ba bb bc bd))
                               (ldb (byte 12 64) (logior ba bb bc bd))
                               (ldb (byte 12 10) (logxor ba bb bc bd)))))))))

  ;; 33.
  (row24 "num24/mod-rem-float-by-bignum" 1
    (let ((acc 0))
      (dotimes (k 20000 acc)
        (let* ((j (logand k 63)) (b (svref bnv-70 j))
               (m1 (mod (svref dfv-big j) b)) (r1 (rem (svref dfv-big j) b))
               (m2 (mod (svref sfv-big j) b)) (r2 (rem (svref sfv-big j) b)))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (truncate (scale-float m1 -55)) (truncate (scale-float r1 -55))
                               (truncate (scale-float m2 -55)) (truncate (scale-float r2 -55)))))))))

  ;; 34.
  (row24 "num24/boole-ops-bignum-fixnum-mixed" 1
    (let ((acc 0))
      (dotimes (k 25000 acc)
        (let* ((j (logand k 63)) (b (svref bnv-256 j)) (f (+ #x5a5a5a j))
               (v1 (logandc2 b f)) (v2 (logandc1 f b))
               (v3 (logorc2 b f)) (v4 (logorc1 f b))
               (v5 (lognand b f)) (v6 (lognor b f)) (v7 (logeqv b f)))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 200) v1) (ldb (byte 12 200) v2)
                               (ldb (byte 12 200) v3) (ldb (byte 12 200) v4)
                               (ldb (byte 12 200) v5) (ldb (byte 12 200) v6)
                               (ldb (byte 12 200) v7))))))))

  ;; 35.
  (row24 "num24/byte-size-ge32-accessors" 1
    (let ((acc 0))
      (dotimes (k 250000 acc)
        (let ((bs (svref bsv-32 (logand k 63))))
          (setf acc (logand #x3fffffff (+ (* 31 acc) (byte-size bs) (byte-position bs))))))))

  ;; 36.
  (row24 "num24/boole-dyn-op-4limb-bignum" 1
    (let ((acc 0))
      (dotimes (k 50000 acc)
        (let* ((j (logand k 63)) (op (svref ops10 (mod k 10)))
               (r (boole op (svref bnv-4l j) (svref bnv-4l (logand (+ j 1) 63)))))
          (setf acc (logand #x3fffffff (+ (* 31 acc) (ldb (byte 16 0) r) (ldb (byte 16 200) r))))))))

  ;; 37.
  (row24 "num24/9arg-cmp-dfloat-and-ratio-rest-consing" 1
    (let ((acc 0))
      (dotimes (k 30000 acc)
        (let* ((j (logand k 31))
               (c1 (< (svref dfv-cmp j) (svref dfv-cmp (+ j 1)) (svref dfv-cmp (+ j 2)) (svref dfv-cmp (+ j 3))
                      (svref dfv-cmp (+ j 4)) (svref dfv-cmp (+ j 5)) (svref dfv-cmp (+ j 6)) (svref dfv-cmp (+ j 7))
                      (svref dfv-cmp (+ j 8))))
               (c2 (<= (svref rv-cmp j) (svref rv-cmp (+ j 1)) (svref rv-cmp (+ j 2)) (svref rv-cmp (+ j 3))
                       (svref rv-cmp (+ j 4)) (svref rv-cmp (+ j 5)) (svref rv-cmp (+ j 6)) (svref rv-cmp (+ j 7))
                       (svref rv-cmp (+ j 8)))))
          (setf acc (logand #x3fffffff (+ (* 31 acc) (if c1 1 0) (if c2 2 0))))))))

  ;; 38.
  (row24 "num24/byte-size-ge32-dyn-spec-ldb" 1
    (let ((acc 0))
      (dotimes (k 40000 acc)
        (let* ((j (logand k 63)) (x (svref bnv-180 j)) (bs (svref bsv-32 j))
               (l1 (ldb bs x))
               (t1 (if (ldb-test bs x) 1 0))
               (sz (byte-size bs))
               (ps (byte-position bs)))
          (setf acc (logand #x3fffffff (+ (* 31 acc) (ldb (byte 16 0) l1) t1 sz ps)))))))

  ;; 39.
  (row24 "num24/large-dfloat-1arg-floor-ceil-trunc-round-to-bignum" 1
    (let ((acc 0))
      (dotimes (k 25000 acc)
        (let ((d (svref dfv-66 (logand k 63))))
          (multiple-value-bind (q1 r1) (floor d)
            (multiple-value-bind (q2 r2) (ceiling d)
              (multiple-value-bind (q3 r3) (truncate d)
                (multiple-value-bind (q4 r4) (round d)
                  (setf acc (logand #x3fffffff
                                    (+ (* 31 acc)
                                       (ldb (byte 16 60) q1) (ldb (byte 16 60) q2)
                                       (ldb (byte 16 60) q3) (ldb (byte 16 60) q4)
                                       (truncate r1) (truncate r2)
                                       (truncate r3) (truncate r4))))))))))))

  ;; 40.
  (row24 "num24/rational-wide-exp-dfloat-sfloat" 1
    (let ((acc 0))
      (dotimes (k 40000 acc)
        (let* ((j (logand k 63))
               (r1 (rational (svref dfv-100 j)))
               (r2 (rational (svref sfv-80 j))))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc) (ldb (byte 16 0) (numerator r1)) (integer-length (denominator r1))
                               (ldb (byte 16 0) (numerator r2)) (integer-length (denominator r2)))))))))

  ;; 41.
  (row24 "num24/apply-logops-bignum-list-rest-bailout" 1
    (let ((acc 0))
      (dotimes (k 1500 acc)
        (setf acc (logand #x3fffffff (+ (* 31 acc)
                                        (ldb (byte 12 0) (apply #'logand bl32))
                                        (ldb (byte 12 64) (apply #'logior bl32))
                                        (ldb (byte 12 10) (apply #'logxor bl32))
                                        (ldb (byte 12 20) (apply #'logeqv bl32))))))))

  ;; 42.
  (row24 "num24/float-sfloat-large-fixnum-ratio" 1
    (let ((acc 0))
      (dotimes (k 80000 acc)
        (let ((f1 (float (svref r1v (logand k 63)) 1.0f0)))
          (setf acc (logand #x3fffffff (+ (* 31 acc) (truncate (* 100000.0f0 f1))))))))))

;;; ============================================================================
;;; 4. ARR24 / STR24 — Arrays, Strings, Bit-Vectors & Characters (15 rows)
;;; ============================================================================

(let* ((bg64 (make-array 64 :element-type 'bit :initial-element 1))
       (ones10 (make-array 10 :element-type 'bit :initial-element 1))
       (adj-a1 (make-array 4 :adjustable t :initial-contents '(10 20 30 40)))
       (adj-a2 (make-array '(2 3) :element-type '(unsigned-byte 8) :adjustable t
                           :initial-contents '((1 2 3) (4 5 6))))
       (alpha-box (vector (code-char 945)))
       (bg256 (let ((v (make-array 256 :element-type 'bit :initial-element 0)))
                (setf (sbit v 8) 1) v))
       (bv-a1 (make-array 100 :element-type 'bit :initial-element 1))
       (bv-b1 (make-array 100 :element-type 'bit :initial-element 0))
       (bv-c1 (make-array 100 :element-type 'bit :initial-element 0))
       (bv-a2 (make-array '(16 16) :element-type 'bit :initial-element 1))
       (bv-b2 (make-array '(16 16) :element-type 'bit :initial-element 0))
       (bv-a3 (make-array '(4 8 8) :element-type 'bit :initial-element 1))
       (bv-b3 (make-array '(4 8 8) :element-type 'bit :initial-element 0))
       (f5 (make-array '(2 2 2 2 4) :element-type 'double-float :initial-element 1.0d0))
       (u6 (make-array '(2 2 2 2 2 2) :element-type '(unsigned-byte 16) :initial-element 3))
       (c5 (make-array '(2 2 2 2 2) :element-type '(complex single-float) :initial-element #C(1.0f0 0.5f0)))
       (hu0 (code-char #x1e00)) (hu1 (code-char #x1e01))
       (hu2 (code-char #x1e02)) (hu3 (code-char #x1e04)) (hu4 (code-char #x1e06))
       (ch-fns (vector #'char-lessp #'char-equal #'char-not-equal))
       (sbg1 (copy-seq "___hello_world_12345___"))
       (sbg2 (copy-seq "===HELLO_WORLD_12345==="))
       (c0 (make-array nil :element-type '(complex single-float) :initial-element #C(1.0f0 2.0f0)))
       (c2 (make-array '(8 8) :element-type '(complex single-float) :initial-element #C(1.0f0 0.5f0)))
       (c3 (make-array '(4 4 4) :element-type '(complex single-float) :initial-element #C(2.0f0 1.0f0)))
       (c-bg (make-array 64 :element-type '(complex single-float) :initial-element #C(3.0f0 1.0f0)))
       (fv128 (make-array 128 :element-type 'fixnum :initial-element 5))
       (dv128 (make-array 128 :element-type 'double-float :initial-element 2.0d0))
       (chv10 (vector #\a #\b #\c #\d #\e #\f #\g #\h #\i #\j))
       (vu8-64 (make-array 64 :element-type '(unsigned-byte 8) :initial-element 3))
       (vf64-64 (make-array 64 :element-type 'double-float :initial-element 1.5d0))
       (vs32-64 (make-array 64 :element-type '(signed-byte 32) :initial-element -7))
       (vbv-64 (make-array 64 :element-type 'bit :initial-element 1))
       (ets4 (vector 'double-float '(unsigned-byte 16) 'single-float '(signed-byte 32)))
       (dv64 (make-array 64 :element-type 'double-float :initial-element 3.0d0))
       (sv-bg200 (make-array 200 :initial-element 11))
       (s8v128 (make-array 128 :element-type '(signed-byte 8) :initial-element -12))
       (u32v128 (make-array 128 :element-type '(unsigned-byte 32) :initial-element 42))
       (s32v128 (make-array 128 :element-type '(signed-byte 32) :initial-element 17))
       (u16-bg200 (make-array 200 :element-type '(unsigned-byte 16) :initial-element 9)))

  ;; 43. DATA CORRUPTION BUG: displaced offset-0 bit-ops clobber backing tail
  (row24 "arr24/bit-ops-displaced-offset0-clobbers-backing-tail-bug" 5000
    (let ((v (make-array 10 :element-type 'bit :displaced-to bg64 :displaced-index-offset 0)))
      (setf (sbit bg64 10) 1 (sbit bg64 15) 1 (sbit bg64 31) 1)
      (bit-xor v ones10 t)
      (bit-not v t)
      (+ (sbit bg64 0) (* 2 (sbit bg64 10)) (* 4 (sbit bg64 15)) (* 8 (sbit bg64 31)))))

  ;; 44. DATA CORRUPTION BUG: adjust-array :initial-contents wipes self/displaced source
  (row24 "arr24/adjust-array-initial-contents-self-or-displaced-wipe-bug" 400
    (setf (aref adj-a1 0) 10 (aref adj-a1 1) 20 (aref adj-a1 2) 30 (aref adj-a1 3) 40
          (aref adj-a2 0 0) 1 (aref adj-a2 0 1) 2 (aref adj-a2 0 2) 3)
    (let ((r0 (make-array 3 :element-type '(unsigned-byte 8) :displaced-to adj-a2 :displaced-index-offset 0)))
      (adjust-array adj-a1 4 :initial-contents adj-a1)
      (adjust-array adj-a2 '(2 3) :initial-contents (list r0 '(7 8 9)))
      (+ (or (aref adj-a1 0) 0) (or (aref adj-a1 3) 0) (aref adj-a2 0 0) (aref adj-a2 0 2) (aref adj-a2 1 0))))

  ;; 45. TYPE-SAFETY + CORRUPTION BUG: make-array base-char :initial-contents unmarked under Tier-2
  (row24 "arr24/make-array-base-char-ic-unmarked-widens-corrupt-bug" 2000
    (let ((alpha (svref alpha-box 0))
          (str (make-array 4 :element-type 'base-char :initial-contents '(#\a #\b #\c #\d))))
      (if (typep alpha (array-element-type str))
          (progn
            (setf (char str 0) alpha)
            (if (and (= (char-code (char str 0)) 945) (char= (char str 1) #\b)) 1 0))
          (handler-case
              (progn (setf (char str 0) alpha) 0)
            (type-error () 1)))))

  ;; 46. TIER-2 MISCOMPILATION BUG: displaced 4D :view folds :obj-ref slot 3 to NIL
  (row24 "arr24/displaced-4d-view-tier2-slot3-fold-corrupt-bug" 4000
    (let ((d4 (make-array '(2 2 4 4) :element-type 'bit :displaced-to bg256 :displaced-index-offset 8)))
      (multiple-value-bind (tgt off) (array-displacement d4)
        (+ (bit d4 0 0 0 0) (array-total-size d4) (if tgt off 0)))))

  ;; 47.
  (row24 "arr24/bit-ops-non64-sbv-and-2d-3d-bit-arrays" 8000
    (setf (sbit bv-b1 (logand s 63)) 1)
    (bit-and bv-a1 bv-b1 bv-c1)
    (bit-xor bv-a1 bv-c1 bv-c1)
    (bit-not bv-c1 t)
    (let ((r2 (bit-ior bv-a2 bv-b2))
          (r3 (bit-xor bv-a3 bv-b3)))
      (bit-and bv-a2 bv-b2 t)
      (+ (sbit bv-c1 (logand s 63)) (bit r2 3 5) (bit r3 1 2 3))))

  ;; 48.
  (row24 "arr24/aref-setf-5d-6d-simple-typed-f64-u16-c64" 50000
    (let ((b0 (logand s 1)) (b1 (logand (ash s -1) 1)) (b2 (logand (ash s -2) 1)))
      (setf (aref f5 b0 b1 b2 1 3) (float (+ 1 b0) 1.0d0)
            (aref u6 b0 b1 b2 0 1 b0) (+ 7 b1)
            (aref c5 b0 b1 b2 1 b1) (complex (float (+ 2 b0) 1.0f0) 0.5f0))
      (+ (truncate (aref f5 b0 b1 b2 1 3))
         (aref u6 b0 b1 b2 0 1 b0)
         (truncate (realpart (aref c5 b0 b1 b2 1 b1))))))

  ;; 49.
  (row24 "arr24/make-array-narrow-u7-u15-u31-u63-2d-3d-and-adj-fp" 10000
    (let ((a2 (make-array '(4 8) :element-type '(unsigned-byte 7) :initial-element 5))
          (a3 (make-array '(2 4 4) :element-type '(unsigned-byte 15) :initial-element 9))
          (b2 (make-array '(4 4) :element-type '(unsigned-byte 31) :initial-element 1000))
          (c1 (make-array 32 :element-type '(unsigned-byte 63) :initial-element 100 :adjustable t :fill-pointer 0)))
      (+ (aref a2 3 7) (aref a3 1 3 3) (aref b2 3 3) (array-total-size c1))))

  ;; 50.
  (row24 "str24/char-ci-high-unicode-3to5-args-and-hof" 25000
    (+ (if (char-lessp hu0 hu2 hu3 hu4) 1 0)
       (if (char-equal hu0 hu1 hu0 hu1) 2 0)
       (if (char-not-equal hu0 hu2 hu3 hu4) 4 0)
       (if (funcall (svref ch-fns 0) hu0 hu2 hu3 hu4) 8 0)
       (if (funcall (svref ch-fns 1) hu0 hu1 hu0) 16 0)
       (if (funcall (svref ch-fns 2) hu0 hu2 hu3 hu4) 32 0)))

  ;; 51.
  (row24 "str24/string-cmp-char-desig-and-2arg-displaced" 15000
    (let ((d1 (make-array 17 :element-type (array-element-type sbg1) :displaced-to sbg1 :displaced-index-offset 3))
          (d2 (make-array 17 :element-type (array-element-type sbg2) :displaced-to sbg2 :displaced-index-offset 3)))
      (+ (if (string= #\a #\a) 1 0)
         (if (string-equal #\a #\A) 2 0)
         (or (string< #\a #\b) 0)
         (or (string-lessp #\A #\b) 0)
         (if (string= d1 d1) 4 0)
         (if (string-equal d1 d2) 8 0))))

  ;; 52.
  (row24 "arr24/aref-rma-setf-c64-0d-2d-3d-and-displaced" 30000
    (let ((cd (make-array '(4 4) :element-type '(complex single-float) :displaced-to c-bg :displaced-index-offset 4))
          (j (logand s 3))
          (v (complex (float (+ 1 (logand s 7)) 1.0f0) 1.5f0)))
      (setf (aref c0) v
            (aref c2 j j) v
            (aref c3 j j j) v
            (row-major-aref cd j) v)
      (+ (truncate (realpart (aref c0)))
         (truncate (realpart (aref c2 j j)))
         (truncate (realpart (aref c3 j j j)))
         (truncate (realpart (row-major-aref cd j))))))

  ;; 53.
  (row24 "arr24/make-array-disp-fixnum-dyn-adj-and-4d" 12000
    (let* ((adj (oddp s))
           (a (make-array 32 :element-type 'fixnum :displaced-to fv128 :displaced-index-offset 4))
           (b (make-array '(4 8) :element-type 'double-float :displaced-to dv128 :displaced-index-offset 4 :adjustable adj))
           (c (make-array '(2 2 2 4) :element-type 'double-float :displaced-to dv128 :displaced-index-offset 8)))
      (+ (aref a 3) (truncate (aref b 2 3)) (truncate (aref c 1 1 1 3)))))

  ;; 54.
  (row24 "str24/char-cmp-7to10-args-direct-order-and-ci" 30000
    (let ((x0 (svref chv10 0)) (x1 (svref chv10 1)) (x2 (svref chv10 2)) (x3 (svref chv10 3))
          (x4 (svref chv10 4)) (x5 (svref chv10 5)) (x6 (svref chv10 6)) (x7 (svref chv10 7))
          (x8 (svref chv10 8)) (x9 (svref chv10 9)))
      (+ (if (char< x0 x1 x2 x3 x4 x5 x6 x7) 1 0)
         (if (char<= x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 2 0)
         (if (char-lessp x0 x1 x2 x3 x4 x5 x6 x7) 4 0)
         (if (char-not-greaterp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 8 0)
         (if (char-equal x0 #\A x0 #\a x0 #\A x0 #\a) 16 0))))

  ;; 55.
  (row24 "arr24/adjust-array-same-et-simple-vectors" 4000
    (let ((r1 (adjust-array vu8-64 96 :element-type '(unsigned-byte 8) :initial-element 9))
          (r2 (adjust-array vf64-64 96 :element-type 'double-float :initial-element 2.5d0))
          (r3 (adjust-array vs32-64 96 :element-type '(signed-byte 32) :initial-element 5))
          (r4 (adjust-array vbv-64 96 :element-type 'bit :initial-element 1)))
      (+ (aref r1 90) (truncate (aref r2 90)) (aref r3 90) (sbit r4 90))))

  ;; 56.
  (row24 "arr24/make-array-0d-runtime-et-and-0d-displaced" 15000
    (let* ((j (logand s 3))
           (et (svref ets4 j))
           (ie (case j (0 1.0d0) (1 5) (2 2.0f0) (3 -3)))
           (a0 (make-array nil :element-type et :initial-element ie))
           (d0 (make-array nil :element-type 'double-float :displaced-to dv64 :displaced-index-offset (logand s 31))))
      (+ (truncate (aref a0)) (truncate (aref d0)))))

  ;; 57.
  (row24 "arr24/make-array-ic-cross-type-disp-sv-s8-u32-and-2level-disp" 800
    (let* ((dsv (make-array 128 :displaced-to sv-bg200 :displaced-index-offset 10))
           (d1 (make-array 160 :element-type '(unsigned-byte 16) :displaced-to u16-bg200 :displaced-index-offset 5))
           (d2 (make-array 128 :element-type '(unsigned-byte 16) :displaced-to d1 :displaced-index-offset 5))
           (a (make-array 128 :element-type '(unsigned-byte 16) :initial-contents dsv))
           (b (make-array 128 :element-type '(signed-byte 32) :initial-contents s8v128))
           (c (make-array 128 :element-type '(unsigned-byte 64) :initial-contents u32v128))
           (d (make-array 128 :initial-contents s32v128))
           (e (make-array 128 :element-type '(unsigned-byte 16) :initial-contents d2)))
      (+ (aref a 127) (aref b 127) (aref c 127) (svref d 127) (aref e 127)))))

;;; ============================================================================
;;; 5. SEQ24 / LIST24 — Sequences & Lists (15 rows)
;;; ============================================================================

(let* ((bs16 (make-sequence 'base-string 16 :initial-element #\a))
       (u16a (make-array 512 :element-type '(unsigned-byte 16) :initial-element 7))
       (u16b (make-array 512 :element-type '(unsigned-byte 16) :initial-element 11))
       (u16c (make-array 512 :element-type '(unsigned-byte 16) :initial-element 13))
       (u16o (make-array 512 :element-type '(unsigned-byte 16)))
       (s16a (make-array 512 :element-type '(signed-byte 16) :initial-element -7))
       (s16b (make-array 512 :element-type '(signed-byte 16) :initial-element 11))
       (s16c (make-array 512 :element-type '(signed-byte 16) :initial-element 13))
       (s16o (make-array 512 :element-type '(signed-byte 16)))
       (u8-512  (make-array 512 :element-type '(unsigned-byte 8) :initial-contents (loop for i below 512 collect (mod i 200))))
       (u16-512 (make-array 512 :element-type '(unsigned-byte 16) :initial-contents (loop for i below 512 collect (+ 10 (mod i 200)))))
       (s32-512 (make-array 512 :element-type '(signed-byte 32) :initial-contents (loop for i below 512 collect (+ 20 (mod i 200)))))
       (f32-512 (make-array 512 :element-type 'single-float :initial-contents (loop for i below 512 collect (float (+ 30 (mod i 200)) 1f0))))
       (f64-512 (make-array 512 :element-type 'double-float :initial-contents (loop for i below 512 collect (float (+ 40 (mod i 200)) 1d0))))
       (sv-512  (coerce (loop for i below 512 collect (+ i 1)) 'vector))
       (bs-512  (make-string 512 :element-type 'base-char :initial-element #\a))
       (ws-512  (let ((w (make-string 512 :element-type 'character :initial-element #\b)))
                  (setf (char w 511) (code-char 955)) w))
       (of64 (make-array 512 :element-type 'double-float))
       (os32 (make-array 512 :element-type '(signed-byte 32)))
       (osv  (make-array 512))
       (al256 (loop for i below 256 collect (cons (intern (format nil "SL-~D" i)) i)))
       (tr2 (cons (intern "SL-5") (intern "SL-120")))
       (f1-512 (make-array 512 :element-type 'double-float :initial-element 1.5d0))
       (f2-512 (make-array 512 :element-type 'double-float :initial-element 2.5d0))
       (fp-f (make-array 512 :element-type 'double-float :adjustable t :fill-pointer 0))
       (s1-512 (make-array 512 :element-type '(signed-byte 32) :initial-element 7))
       (fp-s (make-array 512 :element-type '(signed-byte 32) :adjustable t :fill-pointer 0))
       (f64r (make-array 520 :element-type 'double-float :initial-element 1.5d0))
       (df1 (make-array 512 :element-type 'double-float :displaced-to f64r :displaced-index-offset 4))
       (df2 (make-array 512 :element-type 'double-float :displaced-to f64r :displaced-index-offset 2))
       (sub-l1 (cons :missing (loop for i below 200 collect i)))
       (sub-l2 (loop for i below 500 collect i))
       (sub-s1 (cons "missing" (loop for i below 200 collect (format nil "k~D" i))))
       (sub-s2 (loop for i below 500 collect (format nil "k~D" i)))
       (cnt-sl (loop for i below 200 collect (format nil "val-~D" (mod i 20))))
       (cnt-pl (loop for i below 200 collect (cons (format nil "val-~D" (mod i 20)) i)))
       (f32o (make-array 512 :element-type 'single-float))
       (s16o-0 (make-array 512 :element-type '(signed-byte 16)))
       (bso-0 (make-string 512 :element-type 'base-char))
       (s3-sym (list :s10 :s200 :missing))
       (s400-sym (loop for i below 400 collect (intern (format nil "S~D" i) :keyword)))
       (st3-str (list "k10" "k200" "missing"))
       (st400-str (loop for i below 400 collect (format nil "k~D" i)))
       (p3-pair (list (cons :p10 1) (cons :p200 2) (cons :missing 3)))
       (p400-pair (loop for i below 400 collect (cons (intern (format nil "P~D" i) :keyword) i)))
       (fp-sl (loop for i below 160 collect (format nil "item-~D" i)))
       (l256 (loop for i below 256 collect i))
       (u8p (make-array 4 :element-type '(unsigned-byte 8) :initial-contents '(10 11 12 13)))
       (s32t (let ((v (make-array 512 :element-type '(signed-byte 32) :initial-contents (loop for i below 512 collect (mod i 250)))))
               (setf (aref v 450) 10 (aref v 451) 11 (aref v 452) 12 (aref v 453) 13) v))
       (f32p (make-array 4 :element-type 'single-float :initial-contents '(200f0 201f0 202f0 203f0)))
       (f64t (make-array 512 :element-type 'double-float :initial-contents (loop for i below 512 collect (float i 1d0))))
       (srch-sl (loop for i below 160 collect (format nil "k~D" i))))

  ;; 58. ANSI BUG: substitute/substitute-if widens strict base-string even on 0 matches
  (row24 "seq24/substitute-base-string-wide-char-bug" 200
    (let* ((wch (code-char 955))
           (r1 (substitute wch #\x bs16))
           (r2 (substitute-if wch #'digit-char-p bs16)))
      (+ (if (typep r1 'base-string) 1 0)
         (if (typep r2 'base-string) 2 0))))

  ;; 59.
  (row24 "seq24/map-into-3src-lambda-u16-s16" 800
    (map-into u16o (lambda (a b c) (+ a b c)) u16a u16b u16c)
    (map-into s16o (lambda (a b c) (+ a b c)) s16a s16b s16c)
    (+ (aref u16o s) (aref s16o s)))

  ;; 60.
  (row24 "seq24/every-2seq-cross-type-lambda" 800
    (+ (if (every (lambda (a b) (<= a b)) u8-512 u16-512) 1 0)
       (if (every (lambda (a b) (< (float a 1d0) b)) s32-512 f64-512) 2 0)))

  ;; 61.
  (row24 "seq24/every-2seq-cross-int-f32-bstr-wstr" 400
    (+ (if (every #'< u8-512 s32-512) 1 0)
       (if (every #'<= u16-512 s32-512) 2 0)
       (if (every #'< s32-512 f32-512) 4 0)
       (if (every #'char< bs-512 ws-512) 8 0)))

  ;; 62.
  (row24 "seq24/map-into-1src-and-2src-cross-type" 400
    (map-into of64 (lambda (x) (+ (float x 1d0) 0.5d0)) f32-512)
    (map-into os32 #'+ u8-512 s32-512)
    (map-into osv  #'+ u8-512 s32-512)
    (+ (truncate (aref of64 s)) (aref os32 s) (svref osv s)))

  ;; 63.
  (row24 "list24/sublis-large-alist-small-tree" 1000
    (let ((r (sublis al256 tr2)))
      (+ (car r) (cdr r))))

  ;; 64.
  (row24 "seq24/map-into-fill-pointer-typed" 500
    (setf (fill-pointer fp-f) 0 (fill-pointer fp-s) 0)
    (map-into fp-f #'+ f1-512 f2-512)
    (map-into fp-s (lambda (x) (* x 3)) s1-512)
    (+ (fill-pointer fp-f) (truncate (aref fp-f s)) (aref fp-s s)))

  ;; 65.
  (row24 "seq24/map-nil-2seq-cross-type-and-disp" 400
    (let ((acc 0) (facc 0.0d0))
      (map nil (lambda (a b) (incf acc (+ a b))) u8-512 s32-512)
      (map nil (lambda (x y) (incf facc (+ x y))) df1 df2)
      (+ acc (truncate facc))))

  ;; 66.
  (row24 "list24/subsetp-early-fail-large-lists" 300
    (+ (if (subsetp sub-l1 sub-l2 :test #'eq) 1 5)
       (if (subsetp sub-s1 sub-s2 :test #'equal) 2 7)))

  ;; 67.
  (row24 "seq24/map-multi-seq-cross-type-to-s32" 400
    (let ((r1 (map '(vector (signed-byte 32)) (lambda (a b) (+ a b)) u8-512 u16-512))
          (r2 (map '(vector (signed-byte 32)) #'+ u8-512 s32-512 sv-512)))
      (+ (aref r1 s) (aref r2 s))))

  ;; 68.
  (row24 "seq24/count-list-string-equal-and-key-equal" 400
    (+ (count "VAL-7" cnt-sl :test #'string-equal)
       (count "val-7" cnt-pl :key #'car :test #'equal)))

  ;; 69.
  (row24 "seq24/map-into-0src-f32-s16-bstr" 400
    (let ((c 0) (f 0.0f0))
      (map-into f32o (lambda () (incf f 0.5f0)))
      (map-into s16o-0 (lambda () (incf c)))
      (map-into bso-0  (lambda () (code-char (+ 65 (logand (incf c) 15)))))
      (+ (truncate (aref f32o s)) (aref s16o-0 s) (char-code (char bso-0 s)))))

  ;; 70.
  (row24 "list24/set-ops-tiny-sym-str-key-vs-long" 250
    (let ((r1 (intersection s3-sym s400-sym :test #'eq))
          (r2 (set-difference st3-str st400-str :test #'equal))
          (r3 (intersection p3-pair p400-pair :key #'car)))
      (+ (length r1) (* 3 (length r2)) (* 5 (length r3)))))

  ;; 71.
  (row24 "seq24/find-pos-list-str-and-subseq-list-no-end" 300
    (let ((p1  (position "item-145" fp-sl :test #'equal))
          (f1  (find "item-145" fp-sl :test #'string=))
          (p2  (position "ITEM-145" fp-sl :test #'string-equal))
          (sub (subseq l256 (logand s 31))))
      (+ (or p1 0) (if f1 (length f1) 0) (or p2 0) (car sub))))

  ;; 72.
  (row24 "seq24/search-cross-type-vec-and-list-string-eq" 300
    (+ (or (search u8p s32t) 0)
       (or (search f32p f64t :test #'=) 0)
       (or (search '("k140" "k141") srch-sl :test #'string=) 0))))

;;; ============================================================================
;;; 6. HASH24 — Hash Tables, Equality, Packages, Symbols & Pathnames (15 rows)
;;; ============================================================================

(defclass h24-node () ((id :initarg :id :accessor h24-id)))
(setf (logical-pathname-translations "H24M") (list (list "**;*.*" "/tmp/h24m/**/*.*")))
(setf (logical-pathname-translations "H24LP") (list (list "**;*.*" "/tmp/h24lp/**/*.*")))

(let* ((h-sp-eq (let ((h (make-hash-table :test #'equal :size 4096)))
                  (dotimes (i 12 h) (setf (gethash (format nil "k~D" i) h) (+ i 1)))))
       (h-sp-eql (let ((h (make-hash-table :test #'eql :size 4096)))
                   (dotimes (i 12 h) (setf (gethash (* i 97) h) (+ i 1)))))
       (c128 (make-array 64 :element-type '(complex double-float)))
       (sv128 (make-array 64))
       (c64 (make-array 64 :element-type '(complex single-float)))
       (sv64 (make-array 64))
       (u64-64 (make-array 64 :element-type '(unsigned-byte 64)))
       (sv-u64 (make-array 64))
       (h-sp-eq2 (let ((h (make-hash-table :test #'equal :size 4096)))
                   (dotimes (i 12 h) (setf (gethash (format nil "k~D" i) h) (+ i 1)))))
       (sxl-arr (make-array 32))
       (sxl-hs (make-array 32))
       (pn-a1 (make-array 32))
       (pn-a2 (make-array 32))
       (lp-src (logical-pathname "H24M:ALPHA;BETA;GAMMA;DELTA;MODULE.LISP"))
       (lp-pat (logical-pathname "H24M:ALPHA;**;DELTA;*.LISP"))
       (ht-lp (make-hash-table :test #'equal :size 256))
       (lp-qs (make-array 48))
       (ts-a1 (make-array 8))
       (ts-a2 (make-array 8))
       (big-bv (let ((v (make-array 4300 :element-type 'bit :initial-element 0)))
                 (dotimes (i 4300 v) (setf (bit v i) (logand (ash (* i 17) -2) 1)))))
       (dbv-arr (make-array 32))
       (dbv-hs (make-array 32))
       (ht-clos (make-hash-table :test #'equalp :size 256))
       (clos-objs (make-array 64))
       (ht-dbstr (make-hash-table :test #'equal :size 256))
       (dbstr-qs (make-array 48))
       (bv8-a1 (make-array 8))
       (bv8-a2 (make-array 8)))
  (dotimes (i 64)
    (let ((z1 (complex (float i 1d0) (float (+ i 1) 1d0)))
          (z2 (complex (float i 1f0) (float (+ i 1) 1f0)))
          (uv (+ (ash 1 63) (* i 1000003)))
          (co (make-instance 'h24-node :id i)))
      (setf (aref c128 i) z1 (svref sv128 i) z1
            (aref c64 i) z2 (svref sv64 i) z2
            (aref u64-64 i) uv (svref sv-u64 i) uv
            (svref clos-objs i) co (gethash co ht-clos) (+ i 1))))
  (dotimes (i 32)
    (let ((l (loop for j below 64 collect (format nil "item-~D-~D" i j)))
          (d (make-array 4096 :element-type 'bit :displaced-to big-bv :displaced-index-offset (+ 1 (* i 3)))))
      (setf (svref sxl-arr i) l (svref sxl-hs i) (sxhash l)
            (svref dbv-arr i) d (svref dbv-hs i) (sxhash d)
            (svref pn-a1 i) (make-pathname :directory (list :absolute "usr" "local" "share" (format nil "p~D" i))
                                           :name "hashtables" :type "lisp")
            (svref pn-a2 i) (make-pathname :directory (list :absolute "usr" "local" "share" (format nil "p~D" i))
                                           :name "hashtables" :type (if (evenp i) "lisp" "fasl")))))
  (dotimes (i 48)
    (let* ((k (make-pathname :host (copy-seq "H24LP")
                             :directory (list :absolute "SRC" (format nil "MOD~D" (mod i 8)))
                             :name (format nil "FILE~D" i) :type "LISP"))
           (q (make-pathname :host (copy-seq "H24LP")
                             :directory (list :absolute "SRC" (format nil "MOD~D" (mod i 8)))
                             :name (format nil "FILE~D" i) :type "LISP"))
           (prefix (make-string 80 :element-type 'base-char :initial-element #\x))
           (full (coerce (concatenate 'string "zz" prefix (format nil "-~D" (+ 1000 i)) "yy") 'simple-base-string))
           (et (array-element-type full))
           (dk (make-array 85 :element-type et :displaced-to full :displaced-index-offset 2))
           (dq (make-array 85 :element-type et :displaced-to (copy-seq full) :displaced-index-offset 2)))
      (setf (gethash k ht-lp) (+ i 1) (svref lp-qs i) q
            (gethash dk ht-dbstr) (+ i 1) (svref dbstr-qs i) dq)))
  (dotimes (k 8)
    (let ((tail (format nil "tail-str-~D" k))
          (b1 (make-array 8192 :element-type 'bit :initial-element 0))
          (b2 (make-array 8192 :element-type 'bit :initial-element 0)))
      (dotimes (i 8192)
        (let ((v (logand (ash (* (+ i k) 13) -3) 1)))
          (setf (bit b1 i) v (bit b2 i) v)))
      (setf (svref ts-a1 k) (append (loop for i below 80 collect (+ i k)) (list tail))
            (svref ts-a2 k) (append (loop for i below 80 collect (+ i k)) (list (copy-seq tail)))
            (svref bv8-a1 k) b1 (svref bv8-a2 k) b2)))

  ;; 73.
  (row24 "hash24/whti-sparse-equal-cap8k-nocache" 2000
    (let ((sum 0))
      (with-hash-table-iterator (next h-sp-eq)
        (loop (multiple-value-bind (m k v) (next)
                (unless m (return (logand #xffffff (+ sum s))))
                (incf sum (+ (length k) v)))))))

  ;; 74.
  (row24 "hash24/maphash-lit-lambda-sparse-eql-nocache" 2500
    (let ((sum 0))
      (maphash (lambda (k v) (incf sum (+ k v))) h-sp-eql)
      (logand #xffffff (+ sum s))))

  ;; 75.
  (row24 "hash24/equalp-sv-vs-c128-c64-boxing" 600
    (+ (if (equalp sv128 c128) 1 0)
       (if (equalp sv64 c64) 2 0)))

  ;; 76.
  (row24 "hash24/equalp-sv-vs-u64-bignum-boxing" 1500
    (if (equalp sv-u64 u64-64) 1 0))

  ;; 77.
  (row24 "hash24/equalp-sparse-equal-ht-cap8k-nocache" 1200
    (if (equalp h-sp-eq h-sp-eq2) 1 0))

  ;; 78.
  (row24 "hash24/pkg-do-all-symbols-maphash-closure-box" 10
    (let ((found 0))
      (do-all-symbols (sym found)
        (when (eq sym 'car) (setq found 1)))))

  ;; 79.
  (row24 "hash24/sxhash-list64-strings-rem64-walk" 5000
    (let ((i (logand s 31)))
      (if (= (sxhash (svref sxl-arr i)) (svref sxl-hs i)) 1 0)))

  ;; 80.
  (row24 "hash24/equal-standalone-pathnames-6x-dispatch" 30000
    (let ((i (logand s 31)))
      (if (equal (svref pn-a1 i) (svref pn-a2 i)) 1 0)))

  ;; 81.
  (row24 "hash24/path-match-logical-wild-ci-char-loop" 5000
    (if (pathname-match-p lp-src lp-pat) 1 0))

  ;; 82.
  (row24 "hash24/equal-ht-logical-pathname-host-bail" 600
    (let ((sum 0))
      (dotimes (i 48 sum) (incf sum (or (gethash (svref lp-qs i) ht-lp) 0)))))

  ;; 83.
  (row24 "hash24/equal-standalone-tail-str-list80-rewalk" 6000
    (let ((i (logand s 7)))
      (if (equal (svref ts-a1 i) (svref ts-a2 i)) 1 0)))

  ;; 84.
  (row24 "hash24/sxhash-disp-bv4k-unaligned-slices" 2000
    (let ((i (logand s 31)))
      (if (= (sxhash (svref dbv-arr i)) (svref dbv-hs i)) 1 0)))

  ;; 85.
  (row24 "hash24/equalp-ht-clos-identity-setf-remhash" 500
    (let ((sum 0))
      (dotimes (i 64)
        (let ((o (svref clos-objs i)))
          (setf (gethash o ht-clos) (+ i 1))
          (incf sum (or (gethash o ht-clos) 0))))
      (let ((o0 (svref clos-objs (logand s 63))))
        (remhash o0 ht-clos)
        (setf (gethash o0 ht-clos) (+ (logand s 63) 1)))
      sum))

  ;; 86.
  (row24 "hash24/equal-ht-disp-bstr85-byte-loop" 300
    (let ((sum 0))
      (dotimes (i 48 sum) (incf sum (or (gethash (svref dbstr-qs i) ht-dbstr) 0)))))

  ;; 87.
  (row24 "hash24/equal-equalp-standalone-bv8k-scalar" 4000
    (let ((i (logand s 7)))
      (+ (if (equal (svref bv8-a1 i) (svref bv8-a2 i)) 1 0)
         (if (equalp (svref bv8-a1 i) (svref bv8-a2 i)) 2 0)))))

;;; ============================================================================
;;; 7. CLOS24 / COND24 / LOOP24 — CLOS, Types, Conditions & Loop (15 rows)
;;; ============================================================================

(defclass r24-q0 () ()) (defclass r24-q1 () ()) (defclass r24-q2 () ()) (defclass r24-q3 () ())
(defgeneric r24-gf5 (a b c d e))
(defmethod r24-gf5 ((a t) (b t) (c t) (d t) (e t)) 1)
(defmethod r24-gf5 ((a r24-q1) (b t) (c t) (d t) (e t)) 2)
(defmethod r24-gf5 ((a t) (b r24-q2) (c t) (d t) (e t)) 3)
(defmethod r24-gf5 ((a t) (b t) (c r24-q3) (d t) (e t)) 5)
(defmethod r24-gf5 ((a t) (b t) (c t) (d r24-q1) (e r24-q2)) 7)
(defvar *r24-q4* (vector (make-instance 'r24-q0) (make-instance 'r24-q1) (make-instance 'r24-q2) (make-instance 'r24-q3)))
(defvar *r24-gf5-fn* #'r24-gf5)

(defclass r24-rib () ((a :initarg :a :initform 0 :accessor r24-rib-a)
                      (b :initarg :b :initform 0 :accessor r24-rib-b)))
(defmethod reinitialize-instance :after ((o r24-rib) &key)
  (setf (r24-rib-b o) (+ (r24-rib-a o) 1)))
(macrolet ((def33 ()
             `(progn ,@(loop for i below 33
                             collect `(defclass ,(intern (format nil "R24-SI-~D" i)) (r24-rib) ())))))
  (def33))
(defvar *r24-si33*
  (coerce (loop for i below 33 collect (make-instance (intern (format nil "R24-SI-~D" i)) :a i)) 'vector))

(macrolet ((def9 ()
             `(progn ,@(loop for i below 9 collect `(defclass ,(intern (format nil "R24-T~D" i)) () ())))))
  (def9))
(defgeneric r24-gf3 (a b c))
(defmethod r24-gf3 ((a t) (b t) (c t)) 1)
(defmethod r24-gf3 ((a r24-t1) (b t) (c t)) 2)
(defmethod r24-gf3 ((a t) (b r24-t2) (c t)) 3)
(defmethod r24-gf3 ((a t) (b t) (c r24-t3)) 5)
(defvar *r24-t9* (coerce (loop for i below 9 collect (make-instance (intern (format nil "R24-T~D" i)))) 'vector))
(defvar *r24-gf3-fn* #'r24-gf3)

(defclass r24-mc-a () ((v :initarg :v :reader r24-mc-v)))
(defclass r24-mc-b (r24-mc-a) ())
(defclass r24-mc-c (r24-mc-b) ())
(defgeneric r24-mc-sum (x &key k) (:method-combination +))
(defmethod r24-mc-sum + ((x r24-mc-a) &key (k 1)) (+ (r24-mc-v x) k))
(defmethod r24-mc-sum + ((x r24-mc-b) &key (k 2)) (+ (* 2 (r24-mc-v x)) k))
(defmethod r24-mc-sum + ((x r24-mc-c) &key (k 3)) (+ (* 3 (r24-mc-v x)) k))
(defmethod r24-mc-sum :around ((x r24-mc-c) &key (k 0)) (+ (call-next-method) k))
(defvar *r24-mcc* (make-instance 'r24-mc-c :v 5))
(defvar *r24-mc-fn* #'r24-mc-sum)

(defclass r24-sia () ((x :initarg :x :initform 0 :accessor r24-sia-x)
                      (y :initarg :y :initform 0 :accessor r24-sia-y)))
(defmethod shared-initialize :around ((o r24-sia) slots &rest args &key &allow-other-keys)
  (declare (ignore slots args))
  (prog1 (call-next-method)
    (setf (r24-sia-y o) (+ (r24-sia-x o) (r24-sia-y o)))))
(defclass r24-9s ()
  ((s0 :initarg :s0 :reader r24-9s-0) (s1 :initarg :s1) (s2 :initarg :s2)
   (s3 :initarg :s3) (s4 :initarg :s4) (s5 :initarg :s5)
   (s6 :initarg :s6) (s7 :initarg :s7) (s8 :initarg :s8 :reader r24-9s-8)))
(defvar *r24-9s-cls* (find-class 'r24-9s))

(defclass r24-g9a () ((v :initarg :v :reader r24-g9v)))
(defclass r24-g9b (r24-g9a) ())
(defgeneric r24-gf9 (a b c d e f g h i))
(defmethod r24-gf9 ((a r24-g9a) b c d e f g h i) (+ (r24-g9v a) b c d e f g h i))
(defmethod r24-gf9 ((a r24-g9b) b c d e f g h i) (+ (* 2 (r24-g9v a)) b c d e f g h i))
(defgeneric r24-gf0 ())
(defmethod r24-gf0 () 17)
(defmethod r24-gf0 :around () (+ (call-next-method) 3))
(defvar *r24-g9a* (make-instance 'r24-g9a :v 5))
(defvar *r24-g9b* (make-instance 'r24-g9b :v 9))
(defvar *r24-gf9-fn* #'r24-gf9)
(defvar *r24-gf0-fn* #'r24-gf0)

(defclass r24-ok-a () ((v :initarg :v :reader r24-ok-v)))
(defclass r24-ok-b (r24-ok-a) ())
(defgeneric r24-ok-gf (x &optional scale &key bias))
(defmethod r24-ok-gf ((x r24-ok-a) &optional (scale 2) &key (bias 1))
  (+ (* (r24-ok-v x) scale) bias))
(defmethod r24-ok-gf ((x r24-ok-b) &optional (scale 3) &key (bias 5))
  (+ (call-next-method) (* (r24-ok-v x) scale) bias))
(defvar *r24-oka* (make-instance 'r24-ok-a :v 7))
(defvar *r24-okb* (make-instance 'r24-ok-b :v 11))

(define-condition r24-warn (warning)
  ((code :initarg :code :reader r24-warn-code))
  (:documentation "R24 warning documentation"))
(defvar *r24-warn-inst* (make-condition 'r24-warn :code 7))

(defvar *r24-tc-vals*
  (vector (make-array 8 :initial-element 1)
          (make-string 8 :element-type 'base-char :initial-element #\a)
          (make-array 8 :element-type 'bit :initial-element 1)
          (make-string 4 :element-type 'base-char :initial-element #\b)
          42
          (make-array 4 :element-type '(unsigned-byte 8) :initial-element 9)
          :sym
          (cons 1 2)))

(defvar *r24-l16* (loop for i below 16 collect (+ i 1)))
(defvar *r24-u8-16* (make-array 16 :element-type '(unsigned-byte 8)
                                :initial-contents (loop for i below 16 collect (+ i 1))))

(define-condition r24-ce0 (error) ())
(define-condition r24-ce1 (error) ())
(define-condition r24-ce2 (error) ())
(defun r24-ch0 (c) (declare (ignore c)) nil)
(defun r24-ch1 (c) (declare (ignore c)) nil)
(defun r24-ch2 (c) (declare (ignore c)) nil)

(defvar *r24-ucpt-lo* (coerce (loop for i below 32 collect (float i 1.0d0)) 'vector))

(defstruct (r24-boa-k (:constructor make-r24-boa-k (&key (x 0.0d0) (y 0.0d0) &aux (s (+ x y)))))
  (x 0.0d0 :type double-float) (y 0.0d0 :type double-float) (s 0.0d0 :type double-float))
(defstruct (r24-u16v (:type (vector (unsigned-byte 16))))
  (a 0 :type (unsigned-byte 16)) (b 0 :type (unsigned-byte 16))
  (c 0 :type (unsigned-byte 16)) (d 0 :type (unsigned-byte 16)))
(defstruct (r24-s16v (:type (vector (signed-byte 16))))
  (a 0 :type (signed-byte 16)) (b 0 :type (signed-byte 16)))

(let ()
  ;; 88.
  (row24 "clos24/gf-5arg-quinary-cache-thrash-1024" 50
    (let ((sum 0) (f *r24-gf5-fn*) (os *r24-q4*))
      (dotimes (a 4) (dotimes (b 4) (dotimes (c 4) (dotimes (d 4) (dotimes (e 4)
        (incf sum (funcall f (svref os a) (svref os b) (svref os c) (svref os d) (svref os e))))))))
      (logand #xffffff (+ sum s))))

  ;; 89.
  (row24 "clos24/shared-init-reinit-33class-thrash" 50
    (let ((sum 0) (os *r24-si33*))
      (dotimes (i 33)
        (let ((o (svref os (mod (+ s i) 33))))
          (shared-initialize o nil :a i :b (+ i 1))
          (reinitialize-instance o :a (+ i 2))
          (incf sum (r24-rib-b o))))
      (logand #xffffff sum)))

  ;; 90.
  (row24 "clos24/gf-3arg-ternary-cache-thrash-729" 50
    (let ((sum 0) (f *r24-gf3-fn*) (os *r24-t9*))
      (dotimes (a 9) (dotimes (b 9) (dotimes (c 9)
        (incf sum (funcall f (svref os a) (svref os b) (svref os c))))))
      (logand #xffffff (+ sum s))))

  ;; 91.
  (row24 "clos24/gf-short-mc-plus-key-around-dyn" 400
    (let ((sum 0) (o *r24-mcc*) (f *r24-mc-fn*))
      (dotimes (i 64)
        (incf sum (funcall f o :k (logand (+ s i) 7))))
      (logand #xffffff sum)))

  ;; 92.
  (row24 "clos24/make-instance-si-around-and-9kw-dyn" 100
    (let ((sum 0) (c9 *r24-9s-cls*))
      (dotimes (i 32)
        (let* ((j (logand (+ s i) 15))
               (o1 (make-instance 'r24-sia :x j :y (+ j 1)))
               (o2 (make-instance c9 :s0 j :s1 1 :s2 2 :s3 3 :s4 4 :s5 5 :s6 6 :s7 7 :s8 (+ j 2))))
          (incf sum (+ (r24-sia-y o1) (r24-9s-0 o2) (r24-9s-8 o2)))))
      (logand #xffffff sum)))

  ;; 93.
  (row24 "clos24/gf-9arg-and-0arg-trampoline" 400
    (let ((sum 0) (f9 *r24-gf9-fn*) (f0 *r24-gf0-fn*) (a *r24-g9a*) (b *r24-g9b*))
      (dotimes (i 64)
        (let ((j (logand (+ s i) 7)))
          (incf sum (funcall f9 (if (evenp i) a b) j 1 2 3 4 5 6 7))
          (incf sum (funcall f0))))
      (logand #xffffff sum)))

  ;; 94.
  (row24 "loop24/destruct-typed-eq-then" 500
    (let ((seed (1+ (logand s 7))))
      (let ((res (loop for i fixnum below 128
                       for (a b) of-type (fixnum double-float) = (list seed 1.0d0)
                         then (list (+ a 1) (+ b 0.5d0))
                       sum (+ (float a 1.0d0) b) of-type double-float)))
        (logand #xffffff (truncate res)))))

  ;; 95.
  (row24 "clos24/gf-opt-key-method-no-fast-entry" 400
    (let ((sum 0) (a *r24-oka*) (b *r24-okb*))
      (dotimes (i 64)
        (let ((j (logand (+ s i) 7)))
          (incf sum (r24-ok-gf (if (evenp i) a b) (+ j 1) :bias j))))
      (logand #xffffff sum)))

  ;; 96. ANSI BUG + CLIFF: define-condition drops (:documentation ...) and warn muffling allocs
  (row24 "cond24/warn-muffled-and-cond-doc-bug" 400
    (let ((sum 0) (w *r24-warn-inst*))
      (handler-bind ((r24-warn (lambda (c) (incf sum (r24-warn-code c)) (muffle-warning c))))
        (dotimes (i 32)
          (warn w)
          (incf sum (logand (+ s i) 3))))
      (let ((doc (documentation 'r24-warn 'type)))
        (when (and (stringp doc) (string= doc "R24 warning documentation"))
          (incf sum 1000)))
      (logand #xffffff sum)))

  ;; 97.
  (row24 "cond24/typecase-sized-sv-str-bv-and-not" 1000
    (let ((sum 0) (vs *r24-tc-vals*))
      (dotimes (i 64)
        (let ((x (svref vs (logand (+ s i) 7))))
          (incf sum (typecase x
                      ((simple-vector 8) 1)
                      ((simple-base-string 8) 2)
                      ((simple-bit-vector 8) 3)
                      ((base-string 4) 4)
                      ((and integer (not bit)) 5)
                      ((and vector (not string)) 6)
                      (symbol 7)
                      (cons 8)
                      (t 0)))))
      (logand #xffffff sum)))

  ;; 98.
  (row24 "clos24/coerce-fixnum-arr-vec-t-sized-sv" 300
    (let ((sum 0) (l16 *r24-l16*) (u8 *r24-u8-16*))
      (dotimes (i 32)
        (let ((a (coerce l16 '(simple-array fixnum (*))))
              (b (coerce l16 '(vector t 16)))
              (c (coerce u8 '(simple-vector 16)))
              (j (logand (+ s i) 15)))
          (incf sum (+ (aref a j) (aref b j) (svref c j)))))
      (logand #xffffff sum)))

  ;; 99.
  (row24 "loop24/parallel-eq-then-f64-boxing" 500
    (let ((init (float (1+ (logand s 15)) 1.0d0)))
      (declare (type double-float init))
      (let ((res (loop for i fixnum below 512
                       for a double-float = init then b
                       and b double-float = (+ init 1.0d0) then (+ (* a 0.5d0) (* b 0.5d0) 0.25d0)
                       sum a double-float)))
        (logand #xffffff (truncate res)))))

  ;; 100.
  (row24 "cond24/hbind-3global-and-rc-dyn-find" 400
    (let ((sum 0))
      (dotimes (i 64)
        (let ((j (logand (+ s i) 15)))
          (handler-bind ((r24-ce0 #'r24-ch0) (r24-ce1 #'r24-ch1) (r24-ce2 #'r24-ch2))
            (incf sum j))
          (restart-case
              (restart-case
                  (restart-case
                      (when (find-restart 'r24-out) (incf sum 1))
                    (r24-in2 () :report (lambda (st) (princ j st)) 0))
                (r24-in1 () :test (lambda (c) (and (null c) (> j -1))) 0))
            (r24-out () 0))))
      (logand #xffffff sum)))

  ;; 101.
  (row24 "clos24/subtypep-dyn-not-c128-and-ucpt" 50
    (let ((sum 0) (los *r24-ucpt-lo*))
      (dotimes (i 16)
        (let* ((j (+ 1 (mod (+ s i) 30)))
               (lo (svref los j))
               (hi (svref los (+ j 1))))
          (when (subtypep (list 'integer j (+ j 50)) (list 'not (list 'integer (- -20 j) 0)))
            (incf sum 1))
          (when (subtypep (list 'simple-array '(complex double-float) (list j))
                          (list 'array '(complex double-float) (list '*)))
            (incf sum 2))
          (when (subtypep (upgraded-complex-part-type (list 'and (list 'double-float lo hi) '(not (eql 0.0d0))))
                          'real)
            (incf sum 4))
          (when (subtypep (upgraded-complex-part-type (list 'and (list 'integer j (+ j 10)) '(not bit)))
                          'real)
            (incf sum 8))))
      (logand #xffffff sum)))

  ;; 102.
  (row24 "clos24/defstruct-boa-key-aux-and-u16-s16-vec" 400
    (let ((acc 0.0d0) (isum 0))
      (declare (type double-float acc) (type fixnum isum))
      (dotimes (i 64)
        (let* ((j (logand (+ s i) 15))
               (d (float j 1.0d0))
               (b (make-r24-boa-k :x d :y (+ d 1.0d0)))
               (u (make-r24-u16v :a j :b (+ j 1) :c (+ j 2) :d (+ j 3)))
               (v (make-r24-s16v :a (- j 8) :b j)))
          (incf acc (r24-boa-k-s b))
          (incf isum (+ (r24-u16v-a u) (r24-u16v-d u) (r24-s16v-a v) (r24-s16v-b v)))))
      (logand #xffffff (+ (truncate acc) isum)))))

;;; ============================================================================
;;; 8. IO24 / EVAL24 — Format, Printer, Reader, Streams & Eval (14 rows)
;;; ============================================================================

(defparameter *e24-list30k* (loop for i below 30000 collect i))

(let* ((frows '(("foo") ("bar") ("baz")))
       (fbuf (make-array 32 :element-type 'character :fill-pointer 0 :adjustable t))
       (fxs '(10 20 30 40 50 60 70 80))
       (padj (let ((str (make-array 2000 :element-type 'character :fill-pointer 0 :adjustable t)))
               (dotimes (i 2000 str) (vector-push-extend #\x str))))
       (pdisp (make-array 1500 :element-type 'base-char
                          :displaced-to (make-string 2000 :element-type 'base-char :initial-element #\b)
                          :displaced-index-offset 100))
       (pis1 "   +1234567890123xyz")
       (pis2 "   -7fff1234abcd!tail")
       (wots-buf (make-array 4096 :element-type 'character :fill-pointer 0 :adjustable t))
       (tw-text (make-string 2000 :initial-element #\a))
       (tw-sink (make-string-output-stream))
       (cat-a (make-string 1000 :initial-element #\a))
       (cat-b (make-string 1000 :initial-element #\b)))

  ;; 103. ANSI BUG: ~:^ inside ~(...~) inside ~:{...~} drops/skips case conversion on last iter
  (row24 "io24/format-case-colon-up-escape-bug" 2000
    (let ((s1 (format nil "~:{~@(~A~:^ ~)~}" frows)))
      (setf (fill-pointer fbuf) 0)
      (with-output-to-string (out fbuf)
        (format out "~:{~@(~A~:^ ~)~}" frows))
      (logand #xffffff (+ (sdigest24 s1) (sdigest24 fbuf)))))

  ;; 104.
  (row24 "io24/format-fresh-line-and-repeat-tilde-percent" 500
    (let ((out (with-output-to-string (st)
                 (dotimes (i 20)
                   (format st "~&~8~~~3%~A~4%" "x")))))
      (sdigest24 out)))

  ;; 105.
  (row24 "io24/format-at-and-hash-conditionals-to-stream" 800
    (let ((out (with-output-to-string (st)
                 (dotimes (i 6)
                   (format st "~@[v=~D ~]~#[none~;~D~;~D:~D~]~%"
                           (when (evenp (+ s i)) (+ s i)) i (+ s i))))))
      (sdigest24 out)))

  ;; 106.
  (row24 "io24/format-max-iter-colon-close-and-at-star" 1000
    (let ((s1 (format nil "~5{~D,~}" fxs))
          (s2 (format nil "~{empty~^~D~:}" nil))
          (s3 (format nil "~D ~D ~2:*~D ~@*~D" s (+ s 1) (+ s 2))))
      (logand #xffffff (+ (sdigest24 s1) (sdigest24 s2) (sdigest24 s3)))))

  ;; 107.
  (row24 "io24/printer-prin1-adjustable-and-displaced-strings" 200
    (let ((s1 (with-output-to-string (st) (prin1 padj st)))
          (s2 (prin1-to-string pdisp)))
      (logand #xffffff (+ (length s1) (length s2) (char-code (char s1 10)) (char-code (char s2 10))))))

  ;; 108.
  (row24 "io24/reader-parse-integer-start-end-junk-radix" 600
    (let ((acc 0))
      (dotimes (i 20 acc)
        (multiple-value-bind (v1 p1) (parse-integer pis1 :start 1 :end 19 :junk-allowed t)
          (multiple-value-bind (v2 p2) (parse-integer pis2 :start 1 :end 20 :radix 16 :junk-allowed t)
            (setq acc (logand #xffffff (+ acc (logand v1 #xffff) p1 (logand v2 #xffff) p2))))))))

  ;; 109.
  (row24 "io24/streams-wots-target-runtime-write-char" 50
    (setf (fill-pointer wots-buf) 0)
    (with-output-to-string (out wots-buf)
      (dotimes (i 4096)
        (write-char (code-char (+ 65 (logand (+ i s) 31))) out)))
    (logand #xffffff (+ (length wots-buf) (char-code (char wots-buf 100)) (char-code (char wots-buf 4000)))))

  ;; 110.
  (row24 "io24/streams-stacked-twoway-synonym-char-io" 40
    (let ((*standard-input* (make-string-input-stream tw-text))
          (*standard-output* tw-sink))
      (let* ((syn-in (make-synonym-stream '*standard-input*))
             (syn-out (make-synonym-stream '*standard-output*))
             (tw (make-two-way-stream syn-in syn-out))
             (acc 0))
        (dotimes (i 2000)
          (let ((c (read-char tw nil nil)))
            (when c
              (write-char c tw)
              (setq acc (+ acc (char-code c))))))
        (get-output-stream-string tw-sink)
        (logand #xffffff acc))))

  ;; 111.
  (row24 "io24/streams-fd-read-char-via-twoway" 25
    (with-open-file (raw "benchmarks/adversarial-rounds/round18.lisp" :direction :input)
      (let* ((sink (make-broadcast-stream))
             (tw (make-two-way-stream raw sink))
             (acc 0))
        (dotimes (i 3000 acc)
          (let ((c (read-char tw nil nil)))
            (unless c (return acc))
            (setq acc (logand #xffffff (+ acc (char-code c)))))))))

  ;; 112.
  (row24 "io24/streams-fd-u16-read-byte-via-synonym" 25
    (with-open-file (raw "benchmarks/adversarial-rounds/round18.lisp" :direction :input :element-type '(unsigned-byte 16))
      (let* ((*standard-input* raw)
             (syn (make-synonym-stream '*standard-input*))
             (acc 0))
        (dotimes (i 2000 acc)
          (let ((b (read-byte syn nil nil)))
            (unless b (return acc))
            (setq acc (logand #xffffff (+ acc b))))))))

  ;; 113.
  (row24 "io24/streams-concat-read-and-unread-char-loop" 40
    (let ((cat (make-concatenated-stream (make-string-input-stream cat-a)
                                         (make-string-input-stream cat-b)))
          (acc 0))
      (dotimes (i 2000 acc)
        (let ((c (read-char cat nil nil)))
          (unless c (return acc))
          (when (= (logand i 3) 0)
            (unread-char c cat)
            (setq c (read-char cat)))
          (setq acc (logand #xffffff (+ acc (char-code c))))))))

  ;; 114.
  (row24 "eval24/eval-hot-numeric-loop-when-maximize-no-tierup" 3
    (let ((r1 (eval `(loop for i below 20000 when (oddp i) sum (logand (+ i ,s) 255))))
          (r2 (eval `(loop for i below 20000 maximize (logand (* (+ i ,s) 37) 4095))))
          (r3 (eval `(if (loop for i below 20000 always (< i 25000)) 1 0))))
      (logand #xffffff (+ r1 r2 r3))))

  ;; 115.
  (row24 "eval24/eval-hot-do-external-symbols-no-tierup" 2
    (eval `(let ((acc ,s))
             (dotimes (k 25 acc)
               (do-external-symbols (sym :cl)
                 (setq acc (logand #xffffff (+ acc (length (symbol-name sym))))))))))

  ;; 116.
  (row24 "eval24/eval-hot-dolist-and-loop-in-when-no-outer-tierup" 2
    (let ((r1 (eval `(let ((acc ,s))
                       (dolist (x *e24-list30k* acc)
                         (setq acc (logand #xffffff (+ acc x)))))))
          (r2 (eval `(loop for x in *e24-list30k* when (evenp x) sum (logand (+ x ,s) 255)))))
      (logand #xffffff (+ r1 r2)))))

(dolist (b (nreverse *adv-benches*))
  (adv-run (car b) (cdr b)))
