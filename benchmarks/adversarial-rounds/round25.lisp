;;;; Adversarial micro-benchmarks, round 25: COL, SBCL and compiled CLISP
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

(defmacro repeat25 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row25 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat25 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun sdigest25 (s)
  (let ((h 0))
    (dotimes (i (length s) (logand h #xffffff))
      (setf h (logand #x1fffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. COMP25 & STRUCT25 — Compiler Frontend, Optimizer, Regalloc & Codegen (16 rows)
;;; ============================================================================

(declaim (notinline comp25-divmod7 comp25-the-symmac-ret
                    struct25-walk-leaf struct25-walk-pred
                    struct25-functional-and-ro comp25-mv-pair
                    comp25-mixed-dispatch comp25-fsm-return-from
                    comp25-fsm-optional comp25-licm-int-kernel))

(defun comp25-divmod7 (x)
  (declare (type fixnum x))
  (floor x 7))

(defun comp25-the-symmac-ret (x)
  (declare (type fixnum x))
  (symbol-macrolet ((pair (comp25-divmod7 x)))
    (the (values fixnum fixnum) pair)))

(defstruct s25-base
  (a 0 :type fixnum)
  (b 1.0d0 :type double-float))

(defstruct (s25-mid (:include s25-base))
  (c 0 :type fixnum)
  (d 2.0d0 :type double-float))

(defstruct (s25-leaf (:include s25-mid))
  (e 0 :type fixnum)
  (f 3.0d0 :type double-float))

(defun struct25-walk-leaf (obj n)
  (declare (type s25-leaf obj) (type fixnum n))
  (let ((isum 0) (fsum 0.0d0))
    (declare (type fixnum isum) (type double-float fsum))
    (dotimes (i n (logand (+ isum (the fixnum (truncate fsum))) #x3fffffff))
      (declare (type fixnum i))
      (setf isum (logand (+ isum (s25-base-a obj) (s25-mid-c obj) (s25-leaf-e obj) i) #x3fffffff))
      (incf fsum (+ (s25-base-b obj) (s25-mid-d obj) (s25-leaf-f obj))))))

(defun struct25-walk-pred (vec)
  (declare (type simple-vector vec))
  (let ((acc 0) (n (length vec)))
    (declare (type fixnum acc n))
    (dotimes (r 80 (logand acc #x3fffffff))
      (declare (ignore r))
      (dotimes (i n)
        (declare (type fixnum i))
        (let ((x (svref vec i)))
          (when (s25-base-p x)
            (setf acc (logand (+ acc (s25-base-a x)
                                 (the fixnum (truncate (s25-base-b x))))
                              #x3fffffff))))))))

(defstruct (s25-pt (:constructor make-s25-pt (x y)))
  (x 0.0d0 :type double-float :read-only t)
  (y 0.0d0 :type double-float :read-only t))

(defstruct s25-cfg
  (scale 1.0d0 :type double-float :read-only t)
  (bias 0.25d0 :type double-float :read-only t)
  (stride 3 :type fixnum :read-only t))

(defun struct25-functional-and-ro (cfg out)
  (declare (type s25-cfg cfg)
           (type (simple-array double-float (*)) out))
  (let ((p (make-s25-pt 0.25d0 0.75d0))
        (n (length out)))
    (declare (type fixnum n))
    (dotimes (i 180000)
      (declare (type fixnum i))
      (let ((nx (+ (* (s25-pt-x p) 0.99999d0) (* (s25-pt-y p) 0.00001d0) 0.001d0))
            (ny (- (* (s25-pt-y p) 0.99999d0) (* (s25-pt-x p) 0.00001d0) -0.0005d0)))
        (declare (type double-float nx ny))
        (setq p (make-s25-pt nx ny))))
    (dotimes (r 80)
      (declare (ignore r))
      (dotimes (i n)
        (declare (type fixnum i))
        (setf (aref out i)
              (+ (* (aref out i) (s25-cfg-scale cfg))
                 (s25-cfg-bias cfg)
                 (float (logand (* i (s25-cfg-stride cfg)) 7) 1.0d0)))))
    (logand (+ (the fixnum (truncate (* (+ (s25-pt-x p) (s25-pt-y p)) 1000.0d0)))
               (the fixnum (truncate (* (aref out (1- n)) 100.0d0))))
            #x3fffffff)))

(declaim (ftype (function (fixnum) (values fixnum fixnum)) comp25-mv-pair))
(defun comp25-mv-pair (x)
  (declare (type fixnum x))
  (values (ash x -2) (logand x 63)))

(defun comp25-mixed-dispatch (vec)
  (declare (type simple-vector vec))
  (let ((acc 0) (n (length vec)))
    (declare (type fixnum acc n))
    (dotimes (r 80 (logand acc #x3fffffff))
      (declare (ignore r))
      (dotimes (i n)
        (declare (type fixnum i))
        (let ((x (svref vec i)))
          (setf acc
                (logand
                 (+ acc
                    (cond
                      ((eq x 0) 17)
                      ((floatp x) (the fixnum (truncate (+ x 1.5d0))))
                      ((integerp x) (logand (+ x 9) 255))
                      ((listp x) (if x (the fixnum (car x)) 3))
                      (t 1)))
                 #x3fffffff)))))))

(defvar *comp25-progv-var* 1)
(defvar *comp25-unrelated-special* 7)

(defun comp25-fsm-return-from (n)
  (declare (type fixnum n))
  (labels ((s0 (i acc)
             (declare (type fixnum i acc))
             (when (>= i n) (return-from s0 acc))
             (if (= (logand i 1) 0)
                 (return-from s0 (s1 (1+ i) (logand (+ acc i 3) #x3fffffff)))
                 (return-from s0 (s2 (1+ i) (logand (logxor acc i) #x3fffffff)))))
           (s1 (i acc)
             (declare (type fixnum i acc))
             (when (>= i n) (return-from s1 acc))
             (return-from s1 (s2 (1+ i) (logand (+ acc (* i 2)) #x3fffffff))))
           (s2 (i acc)
             (declare (type fixnum i acc))
             (when (>= i n) (return-from s2 acc))
             (return-from s2 (s0 (1+ i) (logand (+ acc 7) #x3fffffff)))))
    (flet ((start (x) (declare (type fixnum x)) (s0 0 x)))
      (start 1))))

(defun comp25-fsm-optional (n)
  (declare (type fixnum n))
  (labels ((lp (i &optional (acc 0))
             (declare (type fixnum i acc))
             (if (>= i n)
                 acc
                 (lp (1+ i) (logand (+ acc (logxor i 55)) #x3fffffff)))))
    (lp 0)))

(declaim (inline comp25-inline-rest-sum comp25-inline-rest-key))
(defun comp25-inline-rest-sum (a &rest more)
  (declare (type fixnum a))
  (let ((s a))
    (declare (type fixnum s))
    (dolist (x more s)
      (setf s (logand (+ s (the fixnum x)) #x3fffffff)))))

(defun comp25-inline-rest-key (x &rest all &key (scale 2))
  (declare (type fixnum x scale))
  (+ (* x scale) (length all)))

(defun comp25-licm-int-kernel (arr k m)
  (declare (type (simple-array fixnum (*)) arr)
           (type (integer 1 1000000000) k m))
  (let ((acc 0) (n (length arr)))
    (declare (type fixnum acc n))
    (dotimes (i n (logand acc #x3fffffff))
      (declare (type fixnum i))
      (let ((inv (+ (the fixnum (isqrt k))
                    (the fixnum (integer-length k))
                    (the fixnum (logcount k))
                    (the fixnum (ldb (byte 12 4) k))
                    (the fixnum (gcd k m))
                    (the fixnum (truncate k 7)))))
        (declare (type fixnum inv))
        (setf acc (logand (+ acc (aref arr i) inv) #x3fffffff))))))

(let ()
  ;; 1. [BUG] :alloc-vec missing from insn-inline-alloc-p -> reg_mask = 0 during minor GC
  (defbench "comp25/vector-alloc-missing-gc-root-mask-bug"
    (let ((acc 0) (bad 0))
      (declare (type fixnum acc bad))
      (dotimes (i 120000 (logand (+ acc (* bad 1000003)) #x3fffffff))
        (declare (type fixnum i))
        (let* ((a (cons i 1))
               (b (cons (+ i 1) 2))
               (c (cons (+ i 2) 3))
               (d (cons (+ i 3) 4))
               (v (vector a b c d)))
          (declare (type simple-vector v))
          (let ((x0 (car (the cons (svref v 0))))
                (x1 (car (the cons (svref v 1))))
                (x2 (car (the cons (svref v 2))))
                (x3 (car (the cons (svref v 3)))))
            (declare (type fixnum x0 x1 x2 x3))
            (unless (and (= x0 i) (= x1 (+ i 1)) (= x2 (+ i 2)) (= x3 (+ i 3)))
              (incf bad))
            (setf acc (logand (+ acc x0 x1 x2 x3) #x3fffffff)))))))

  ;; 2. [BUG] (the (values ...)) over symbol-macrolet drops secondary values
  (defbench "comp25/the-values-symbol-macro-drops-secondary-values-bug"
    (let ((acc 0))
      (declare (type fixnum acc))
      (dotimes (i 180000 (logand acc #x3fffffff))
        (declare (type fixnum i))
        (symbol-macrolet ((pair (comp25-divmod7 (+ i 13))))
          (multiple-value-bind (q1 r1) (the (values fixnum fixnum) pair)
            (declare (type fixnum q1))
            (multiple-value-bind (q2 r2) (comp25-the-symmac-ret (+ i 29))
              (declare (type fixnum q2))
              (let ((v1 (if r1 (the fixnum r1) 999))
                    (v2 (if r2 (the fixnum r2) 999)))
                (declare (type fixnum v1 v2))
                (setf acc (logand (+ acc q1 (* v1 7) q2 (* v2 11)) #x3fffffff)))))))))

  ;; 3. Small make-list + 10-arg list allocation
  (defbench "comp25/small-make-list-and-10arg-list-alloc"
    (let ((acc 0))
      (declare (type fixnum acc))
      (dotimes (i 120000 (logand acc #x3fffffff))
        (declare (type fixnum i))
        (let* ((a (make-list 4 :initial-element i))
               (b (make-list 5))
               (c (list i (+ i 1) (+ i 2) (+ i 3) (+ i 4)
                        (+ i 5) (+ i 6) (+ i 7) (+ i 8) (+ i 9))))
          (setf acc (logand (+ acc
                               (the fixnum (car a))
                               (the fixnum (cadddr a))
                               (if (car b) 1 0)
                               (the fixnum (car c))
                               (the fixnum (car (cddddr (cddddr c)))))
                            #x3fffffff))))))

  ;; 4. Struct :include ancestor check elimination & predicate branch narrowing
  (defbench "struct25/include-ancestor-check-and-pred-narrow"
    (let* ((leaf (make-s25-leaf :a 3 :b 1.25d0 :c 5 :d 2.5d0 :e 7 :f 3.75d0))
           (vec (make-array 512)))
      (dotimes (i 512)
        (setf (svref vec i)
              (case (logand i 3)
                (0 (make-s25-base :a i :b 1.5d0))
                (1 (make-s25-mid :a i :b 2.5d0 :c 1 :d 0.5d0))
                (2 leaf)
                (t i))))
      (logand (+ (the fixnum (struct25-walk-leaf leaf 250000))
                 (the fixnum (struct25-walk-pred vec)))
              #x3fffffff)))

  ;; 5. Functional struct loop phi promotion & read-only struct slot LICM
  (defbench "struct25/functional-struct-phi-and-readonly-licm"
    (let ((cfg (make-s25-cfg :scale 0.5d0 :bias 0.125d0 :stride 5))
          (out (make-array 2048 :element-type 'double-float :initial-element 1.0d0)))
      (struct25-functional-and-ro cfg out)))

  ;; 6. Single-producer multiple-value-call with (the (values ...)) and recursive labels
  (defbench "comp25/single-producer-mv-call-and-the-values-heap-vec"
    (let ((acc 0))
      (declare (type fixnum acc))
      (labels ((comb (a b)
                 (declare (type fixnum a b))
                 (+ (* a 3) b))
               (rec-pair (k x)
                 (declare (type fixnum k x))
                 (if (<= k 0)
                     (values x (logxor x 31))
                     (rec-pair (1- k) (+ x k)))))
        (dotimes (i 180000 (logand acc #x3fffffff))
          (declare (type fixnum i))
          (let ((v1 (multiple-value-call #'comb
                      (the (values fixnum fixnum) (comp25-mv-pair i))))
                (v2 (multiple-value-call #'comb
                      (rec-pair 2 (logand i 255)))))
            (declare (type fixnum v1 v2))
            (setf acc (logand (+ acc v1 v2) #x3fffffff)))))))

  ;; 7. apply 4-arg spread, local flet escape, and (apply #'* ...)
  (defbench "comp25/apply-4arg-spread-local-escape-and-mul-apply"
    (let ((acc 0)
          (tail2 (list 7 11)))
      (declare (type fixnum acc))
      (flet ((mix4 (a b c d)
               (declare (type fixnum a b c d))
               (+ a (* b 3) (* c 5) (* d 7)))
             (mix6 (a b c d e f)
               (declare (type fixnum a b c d e f))
               (+ a b c d (* e 3) (* f 5))))
        (dotimes (i 180000 (logand acc #x3fffffff))
          (declare (type fixnum i))
          (let* ((k (logand i 31))
                 (v1 (apply #'mix4 k 2 tail2))
                 (v2 (apply #'mix6 k 1 2 3 (list 4 5)))
                 (v3 (apply #'* 2 3 tail2)))
            (declare (type fixnum v1 v2 v3))
            (setf acc (logand (+ acc v1 v2 v3) #x3fffffff)))))))

  ;; 8. Branch type narrowing on integerp/floatp/listp/(eq x 0)
  (defbench "comp25/branch-narrow-integerp-floatp-numberp-eq-const"
    (let ((vec (make-array 1024)))
      (dotimes (i 1024)
        (setf (svref vec i)
              (case (logand i 7)
                (0 0)
                (1 (* i 3))
                (2 (float (+ i 0.25d0) 1.0d0))
                (3 (float (+ i 0.5f0) 1.0f0))
                (4 (cons i nil))
                (5 nil)
                (6 (+ i 100))
                (t :other))))
      (comp25-mixed-dispatch vec)))

  ;; 9. Same-function tagbody/go across progv and unwind-protect
  (defbench "comp25/tagbody-go-across-progv-and-uwp-unwind-boxing"
    (let ((total 0)
          (syms (list '*comp25-progv-var*)))
      (declare (type fixnum total))
      (dotimes (i 40000 (logand total #x3fffffff))
        (declare (type fixnum i))
        (let ((acc 0) (step 0) (vals (list (+ i 3))))
          (declare (type fixnum acc step))
          (tagbody
           start
             (incf step)
             (progv syms vals
               (incf acc (the fixnum *comp25-progv-var*))
               (when (< step 2)
                 (go mid)))
           mid
             (unwind-protect
                  (progn
                    (incf acc step)
                    (when (= (logand i 1) 0)
                      (go done)))
               (incf acc 5))
           done)
          (setf total (logand (+ total acc step) #x3fffffff))))))

  ;; 10. Unrelated (declare (special ...)) deoptimizing flet/labels/let* lambda
  (defbench "comp25/special-decl-deopts-flet-labels-and-letstar-lambda"
    (let ((acc 0))
      (declare (type fixnum acc))
      (dotimes (i 80000 (logand acc #x3fffffff))
        (declare (type fixnum i))
        (flet ((bump (x)
                 (declare (type fixnum x))
                 (+ (* x 3) 1)))
          (declare (special *comp25-unrelated-special*))
          (labels ((walk (k s)
                     (declare (type fixnum k s))
                     (if (<= k 0)
                         s
                         (walk (1- k) (logand (+ s (bump k)) #x3fffffff)))))
            (declare (special *comp25-unrelated-special*))
            (let* ((bias (the fixnum *comp25-unrelated-special*))
                   (fn (lambda (v)
                         (declare (type fixnum v))
                         (+ v bias))))
              (declare (special *comp25-unrelated-special*) (type fixnum bias))
              (setf acc (logand (+ acc (the fixnum (walk 4 (the fixnum (funcall fn i)))))
                                #x3fffffff))))))))

  ;; 11. labels contification blocked by &optional, return-from, and nested flet
  (defbench "comp25/labels-contify-blocked-by-optional-and-return-from"
    (let ((acc 0))
      (declare (type fixnum acc))
      (dotimes (r 2000 (logand acc #x3fffffff))
        (declare (type fixnum r))
        (setf acc (logand (+ acc
                             (the fixnum (comp25-fsm-return-from 200))
                             (the fixnum (comp25-fsm-optional 200))
                             r)
                          #x3fffffff)))))

  ;; 12. (declaim (inline ...)) with &rest/&key and direct (&rest) lambda calls
  (defbench "comp25/inline-defun-rest-key-and-direct-rest-lambda"
    (let ((acc 0))
      (declare (type fixnum acc))
      (dotimes (i 100000 (logand acc #x3fffffff))
        (declare (type fixnum i))
        (let ((a (comp25-inline-rest-sum i 3 5 7))
              (b (comp25-inline-rest-key i :scale 3))
              (c ((lambda (x &rest xs)
                    (declare (type fixnum x))
                    (+ x (the fixnum (car xs)) (the fixnum (cadr xs))))
                  i 11 13)))
          (declare (type fixnum a b c))
          (setf acc (logand (+ acc a b c) #x3fffffff))))))

  ;; 13. LICM missing pure integer ops (isqrt, integer-length, logcount, ldb, gcd, truncate)
  (defbench "comp25/licm-misses-isqrt-intlen-logcount-gcd-ldb-div"
    (let ((arr (make-array 512 :element-type 'fixnum))
          (acc 0))
      (declare (type (simple-array fixnum (*)) arr) (type fixnum acc))
      (dotimes (i 512) (setf (aref arr i) (+ (* i 7) 1)))
      (dotimes (r 500 (logand acc #x3fffffff))
        (declare (type fixnum r))
        (setf acc (logand (+ acc (the fixnum (comp25-licm-int-kernel arr (+ 100000 (* r 97)) (+ 30030 r))))
                          #x3fffffff)))))

  ;; 14. ecase double-float constant table + negative constant divisor mod/rem
  (defbench "comp25/case-float-const-table-and-neg-const-mod-rem"
    (let ((facc 0.0d0) (iacc 0))
      (declare (type double-float facc) (type fixnum iacc))
      (dotimes (i 300000 (logand (+ iacc (the fixnum (truncate (* facc 10.0d0)))) #x3fffffff))
        (declare (type fixnum i))
        (let* ((k (logand i 7))
               (w (ecase k
                    (0 1.25d0) (1 1.75d0) (2 2.25d0) (3 2.75d0)
                    (4 3.25d0) (5 3.75d0) (6 4.25d0) (7 4.75d0)))
               (x (- (the fixnum (* i 13)) 1500000)))
          (declare (type fixnum k x))
          (incf facc (* w 0.5d0))
          (setf iacc (logand (+ iacc
                                (the fixnum (mod x -16))
                                (the fixnum (mod x -7))
                                (the fixnum (rem x -13)))
                             #x3fffffff))))))

  ;; 15. fifth..eighth, cxxxxr, 3-arg gcd/lcm, 5-arg /=
  (defbench "comp25/cxxxxr-fifth-eighth-3arg-gcd-lcm-and-5arg-neq"
    (let ((lst (list 1 2 3 4 5 6 7 8))
          (tree (list (list 10 20 30 40) (list 30 40 50) (list 60 70 80) 90))
          (acc 0))
      (declare (type fixnum acc))
      (dotimes (i 120000 (logand acc #x3fffffff))
        (declare (type fixnum i))
        (let* ((a (+ 12 (logand i 63)))
               (b (+ 18 (logand (ash i -2) 63)))
               (c (+ 24 (logand (ash i -4) 63)))
               (g (gcd a b c))
               (l (lcm (+ 1 (logand i 15)) (+ 2 (logand (ash i -1) 15)) (+ 3 (logand (ash i -2) 15))))
               (neq (if (/= a (+ b 100) (+ c 200) (+ i 300) -1) 1 0))
               (s (+ (the fixnum (fifth lst))
                     (the fixnum (sixth lst))
                     (the fixnum (seventh lst))
                     (the fixnum (eighth lst))
                     (the fixnum (cadadr tree))
                     (the fixnum (caddar (cdr tree)))
                     (the fixnum (car (cdddar tree))))))
          (declare (type fixnum a b c g l neq s))
          (setf acc (logand (+ acc g l neq s) #x3fffffff))))))

  ;; 16. Backedge coalescing on shifts/min/max & single-float atan2/tanh/exp
  (defbench "comp25/backedge-coalesce-shifts-minmax-and-f32-atan2"
    (let ((x #x1234567) (y #x7654321) (mx 0) (mn 1000000)
          (fsum 0.0f0))
      (declare (type fixnum x y mx mn) (type single-float fsum))
      (dotimes (i 250000)
        (declare (type fixnum i))
        (setf x (logand #x3fffffff (logxor (ash x -1) (logand (+ x i) #x1fffffff))))
        (setf y (logand #x3fffffff (logior (ash (logand y #x1fffffff) 1) (logand i 1))))
        (setf mx (max mx (logand (logxor x y) #xffff)))
        (setf mn (min mn (logand (+ x i) #xffff))))
      (dotimes (i 80000)
        (declare (type fixnum i))
        (let* ((a (+ 0.1f0 (* (float (logand i 63) 1.0f0) 0.01f0)))
               (b (+ 0.5f0 (* (float (logand (ash i -3) 63) 1.0f0) 0.01f0)))
               (v (+ (atan a b) (tanh a) (exp (- a)))))
          (declare (type single-float a b v))
          (incf fsum v)))
      (logand (+ x y mx mn (the fixnum (truncate (* fsum 10.0f0)))) #x3fffffff))))

;;; ============================================================================
;;; 2. GC25 & RT25 — Runtime, GC, Allocator, Trampolines & OS (15 rows)
;;; ============================================================================

(declaim (notinline r25-add22 r25-prod40 r25-var-prod16 r25-prod8-pure r25-prod8-alloc
                    r25-sum-n r25-pred4 r25-key8))

(defun r25-add22 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22)
  (declare (type fixnum a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22))
  (+ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22))

(defun r25-prod40 (x)
  (declare (type fixnum x))
  (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7)
          (+ x 8) (+ x 9) (+ x 10) (+ x 11) (+ x 12) (+ x 13) (+ x 14) (+ x 15)
          (+ x 16) (+ x 17) (+ x 18) (+ x 19) (+ x 20) (+ x 21) (+ x 22) (+ x 23)
          (+ x 24) (+ x 25) (+ x 26) (+ x 27) (+ x 28) (+ x 29) (+ x 30) (+ x 31)
          (+ x 32) (+ x 33) (+ x 34) (+ x 35) (+ x 36) (+ x 37) (+ x 38) (+ x 39)))

(defun r25-var-prod16 (x)
  (declare (type fixnum x))
  (if (zerop (logand x 1))
      (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7)
              (+ x 8) (+ x 9) (+ x 10) (+ x 11) (+ x 12) (+ x 13) (+ x 14) (+ x 15))
      (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7))))

(defun r25-prod8-pure (x)
  (declare (type fixnum x))
  (values x (+ x 1) (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7)))

(defun r25-prod8-alloc (x)
  (declare (type fixnum x))
  (let ((c (cons x (+ x 1))))
    (values (the fixnum (car c)) (the fixnum (cdr c))
            (+ x 2) (+ x 3) (+ x 4) (+ x 5) (+ x 6) (+ x 7))))

(defun r25-sum-n (&rest xs)
  (let ((acc 0))
    (declare (type fixnum acc))
    (dolist (v xs acc)
      (incf acc (the fixnum v)))))

(defun r25-pred4 (a b c d)
  (declare (type fixnum a b c d))
  (> (+ a b) (+ c d)))

(defun r25-key8 (base &key (k0 (+ base 1) k0p) (k1 (+ base 2) k1p)
                           (k2 (+ base 3) k2p) (k3 (+ base 4) k3p)
                           (k4 (+ base 5) k4p) (k5 (+ base 6) k5p)
                           (k6 (+ base 7) k6p) (k7 (+ base 8) k7p)
                           &allow-other-keys)
  (declare (type fixnum base k0 k1 k2 k3 k4 k5 k6 k7))
  (+ base k0 k1 k2 k3 k4 k5 k6 k7
     (if k0p 1 0) (if k1p 2 0) (if k2p 4 0) (if k3p 8 0)
     (if k4p 16 0) (if k5p 32 0) (if k6p 64 0) (if k7p 128 0)))

(defstruct r25-leaf a b c d e f)
(defstruct r25-node n0 n1 n2 n3 n4 n5)

(let* ((churn-5mb
         (lambda (seed)
           (declare (type fixnum seed))
           (let ((acc seed))
             (declare (type fixnum acc))
             (dotimes (j 640 (logand #xffffff acc))
               (let ((tmp (make-array 1024 :element-type '(unsigned-byte 64)
                                           :initial-element (logand (+ seed j) #xff))))
                 (incf acc (the fixnum (aref tmp 0))))))))
       (n-raw-pages 160)
       (raw-keep (make-array (* 160 980)))
       (tail-cells (make-array 160))
       (wave-keep (make-array 2))
       (wave-slot 0)
       (dyn-syms (let ((v (make-array 32)))
                   (dotimes (i 32 v)
                     (let ((sym (make-symbol (format nil "R25-SYM-~D" i))))
                       (setf (symbol-value sym) i)
                       (setf (svref v i) sym)))))
       (plist-sym (make-symbol "R25-PLIST"))
       (plist-keys '#(:p0 :p1 :p2 :p3 :p4 :p5 :p6 :p7 :p8 :p9 :p10 :p11))
       (alpha (code-char 945))
       (wide-prefix (concatenate 'string (string alpha) "-"))
       (wide-ascii-name (make-string 8 :element-type 'character :initial-element #\A))
       (eq-list-a
         (loop for i below 64 collect
               (case (logand i 3)
                 (0 (+ 1.25d0 (float i 1d0)))
                 (1 (/ (+ (* 2 i) 1) (+ (* 2 i) 3)))
                 (2 (+ (ash 1 70) i))
                 (t (concatenate 'string (string alpha) (format nil "k~D" i))))))
       (eq-list-b
         (loop for i below 64 collect
               (case (logand i 3)
                 (0 (+ 1.25d0 (float i 1d0)))
                 (1 (/ (+ (* 2 i) 1) (+ (* 2 i) 3)))
                 (2 (+ (ash 1 70) i))
                 (t (concatenate 'string (string alpha) (format nil "k~D" i))))))
       (make-tree
         (lambda (up)
           (let* ((w (if up
                         (concatenate 'string (string alpha) "AbCd")
                         (concatenate 'string (string alpha) "aBcD")))
                  (l1 (make-r25-leaf :a 1 :b 2.5d0 :c w :d (complex 1.5d0 -2.5d0) :e 7 :f "Hello"))
                  (l2 (make-r25-leaf :a 3 :b 4.5d0 :c w :d (complex 3.5d0 -4.5d0) :e 9 :f "World")))
             (make-r25-node :n0 l1 :n1 l2 :n2 l1 :n3 l2 :n4 (list l1 l2) :n5 (vector l1 l2)))))
       (eqp-tree-a (funcall make-tree t))
       (eqp-tree-b (funcall make-tree nil))
       (eqp-sv-a (make-array 64))
       (eqp-sv-b (make-array 64))
       (ht-eq-a (make-hash-table :test 'equal :size 300))
       (ht-eq-b (make-hash-table :test 'equal :size 300)))

  (let ((k 0))
    (dotimes (b n-raw-pages)
      (dotimes (j 980)
        (setf (svref raw-keep k) (+ 0.125d0 (float k 1d0)))
        (incf k))
      (setf (svref tail-cells b) (cons b 0))))
  (funcall churn-5mb 1)
  (funcall churn-5mb 2)

  (dotimes (i 12)
    (setf (get plist-sym (svref plist-keys i)) (* i 3)))

  (dotimes (i 64)
    (case (logand i 3)
      (0 (setf (svref eqp-sv-a i) (float (+ i 0.5f0) 1f0)
               (svref eqp-sv-b i) (float (+ i 0.5d0) 1d0)))
      (1 (setf (svref eqp-sv-a i) (complex (float i 1d0) -1.5d0)
               (svref eqp-sv-b i) (complex (float i 1d0) -1.5d0)))
      (2 (setf (svref eqp-sv-a i) (concatenate 'string (string alpha) "XyZ")
               (svref eqp-sv-b i) (concatenate 'string (string alpha) "xYz")))
      (t (setf (svref eqp-sv-a i) (float i 1f0)
               (svref eqp-sv-b i) (complex (float i 1d0) 0.0d0)))))

  (dotimes (i 200)
    (let ((ka (format nil "dense-ht-key-~4,'0D" i))
          (kb (format nil "dense-ht-key-~4,'0D" i)))
      (setf (gethash ka ht-eq-a) (* i 7)
            (gethash kb ht-eq-b) (* i 7))))

  ;; 17.
  (row25 "gc25/large-1mb-array-ring-no-los-copy-churn" 1
    (let ((ring (make-array 8))
          (acc s))
      (declare (type fixnum acc))
      (dotimes (i 8)
        (setf (svref ring i)
              (make-array 524288 :element-type '(unsigned-byte 8)
                                 :initial-element (logand (+ i s) #xff))))
      (dotimes (step 40)
        (let ((arr (make-array 524288 :element-type '(unsigned-byte 8)
                                      :initial-element (logand (+ step s) #xff))))
          (setf (svref ring (logand step 7)) arr)
          (incf acc (the fixnum (aref (svref ring (logand (+ step 3) 7)) 0)))))
      (dotimes (i 8)
        (incf acc (the fixnum (aref (svref ring i) 524287))))
      (logand #xffffff acc)))

  ;; 18.
  (row25 "gc25/dirty-page-1000-raw-headers-plus-tail-cons-double-walk" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (round 3)
        (dotimes (b n-raw-pages)
          (let ((c (cons (+ round s) b)))
            (rplaca (svref tail-cells b) c)
            (incf acc (logand #xff (the fixnum (car c))))))
        (incf acc (the fixnum (funcall churn-5mb (+ s round)))))
      (incf acc (truncate (the double-float (svref raw-keep 0))))
      (logand #xffffff acc)))

  ;; 19.
  (row25 "gc25/fresh-promoted-old-pages-first-write-sigbus-hw1-storm" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (round 2)
        (let ((vecs (make-array 256)))
          (dotimes (i 256)
            (setf (svref vecs i) (make-array 2048 :initial-element (+ i round))))
          (setf (svref wave-keep (logand wave-slot 1)) vecs)
          (incf wave-slot)
          (incf acc (the fixnum (funcall churn-5mb (+ s round))))
          (dotimes (i 256)
            (let ((v (svref vecs i)))
              (setf (svref v 0) (+ i round s))
              (incf acc (the fixnum (svref v 0)))))
          (incf acc (the fixnum (funcall churn-5mb (+ s round 7))))))
      (logand #xffffff acc)))

  ;; 20.
  (row25 "rt25/runtime-symbol-value-set-boundp-makunbound" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (i 120000)
        (let ((sym (svref dyn-syms (logand i 31))))
          (setf (symbol-value sym) (+ i s))
          (when (boundp sym)
            (incf acc (logand #xff (the fixnum (symbol-value sym)))))
          (when (zerop (logand i 7))
            (makunbound sym)
            (unless (boundp sym) (incf acc 1))
            (setf (symbol-value sym) i))))
      (logand #xffffff acc)))

  ;; 21.
  (row25 "rt25/symbol-get-3arg-setf-get-and-remprop" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (i 80000)
        (let* ((k-hit (svref plist-keys (logand i 7)))
               (v1 (get plist-sym k-hit -1))
               (v2 (get plist-sym :r25-missing 17)))
          (declare (type fixnum v1 v2))
          (incf acc (+ v1 v2))
          (setf (get plist-sym :p11) (+ i s))
          (when (zerop (logand i 15))
            (setf (get plist-sym :r25-temp) i)
            (incf acc (the fixnum (get plist-sym :r25-temp 0)))
            (when (remprop plist-sym :r25-temp)
              (incf acc 1)))))
      (logand #xffffff acc)))

  ;; 22.
  (row25 "rt25/gensym-wide-prefix-double-alloc-and-rt-memcpy" 1
    (let ((*gensym-counter* 0)
          (acc s))
      (declare (type fixnum acc))
      (dotimes (i 40000)
        (let ((g (gensym wide-prefix))
              (m (make-symbol wide-ascii-name)))
          (incf acc (+ (length (symbol-name g))
                       (char-code (char (symbol-name g) 0))
                       (length (symbol-name m))))))
      (logand #xffffff acc)))

  ;; 23.
  (row25 "rt25/equal-list-of-dfloat-ratio-bignum-wide-str-triple-bounce" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (i 12000)
        (when (equal eq-list-a eq-list-b)
          (incf acc (logand i 15))))
      (logand #xffffff acc)))

  ;; 24.
  (row25 "rt25/equalp-nested-tagged-struct-and-mixed-sfloat-dfloat-complex-sv" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (i 15000)
        (when (equalp eqp-tree-a eqp-tree-b) (incf acc 3))
        (when (equalp eqp-sv-a eqp-sv-b) (incf acc 5)))
      (logand #xffffff acc)))

  ;; 25.
  (row25 "rt25/equalp-dense-equal-ht-fresh-string-keys-no-bstr-fastpath" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (i 4000)
        (when (equalp ht-eq-a ht-eq-b)
          (incf acc (logand i 7))))
      (logand #xffffff acc)))

  ;; 26.
  (row25 "rt25/nth-value-dynamic-ge16-and-const-32-mv-list-consing" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (i 25000)
        (let ((idx (+ 16 (logand i 15))))
          (declare (type fixnum idx))
          (incf acc (the fixnum (nth-value idx (r25-prod40 i))))
          (incf acc (the fixnum (nth-value 32 (r25-prod40 i))))))
      (logand #xffffff acc)))

  ;; 27.
  (row25 "rt25/mvcall-single-producer-and-allocating-producers-no-reclaim" 1
    (let ((f #'r25-sum-n)
          (acc s))
      (declare (type fixnum acc))
      (dotimes (i 15000)
        (incf acc (the fixnum (multiple-value-call f (r25-var-prod16 i))))
        (incf acc (the fixnum (multiple-value-call f
                                (r25-prod8-pure i)
                                (r25-prod8-pure (+ i 1))
                                (r25-prod8-pure (+ i 2))
                                (r25-prod8-pure (+ i 3))
                                (r25-prod8-alloc (+ i 4))))))
      (logand #xffffff acc)))

  ;; 28.
  (row25 "rt25/apply-17leading-plus-5tail-and-first-class-funcall" 1
    (let ((f #'r25-add22)
          (fc #'funcall)
          (tail5 (list 18 19 20 21 22))
          (acc s))
      (declare (type fixnum acc))
      (dotimes (j 12000)
        (incf acc (the fixnum
                       (apply f s (+ j 1) (+ j 2) (+ j 3) (+ j 4) (+ j 5) (+ j 6)
                              (+ j 7) (+ j 8) (+ j 9) (+ j 10) (+ j 11) (+ j 12)
                              (+ j 13) (+ j 14) (+ j 15) (+ j 16) tail5)))
        (incf acc (the fixnum (funcall fc #'+ j 1 2 3 4))))
      (logand #xffffff acc)))

  ;; 29.
  (row25 "rt25/complement-runtime-and-4arg-rest-consing" 1
    (let* ((base-fn #'r25-pred4)
           (neg-fn (complement base-fn))
           (acc s))
      (declare (type fixnum acc))
      (dotimes (i 150000)
        (when (funcall neg-fn i (logand i 7) (+ i 2) (logand i 3))
          (incf acc 1)))
      (logand #xffffff acc)))

  ;; 30.
  (row25 "rt25/key-8params-supplied-p-nonconst-defaults-stack-args" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (i 80000)
        (incf acc (the fixnum
                       (r25-key8 (logand i 63)
                                 :k0 i :k2 (+ i 1) :k4 (+ i 2) :k6 (+ i 3)
                                 :r25-extra 99 :allow-other-keys t))))
      (logand #xffffff acc)))

  ;; 31.
  (row25 "rt25/encode-universal-time-explicit-tz-generic-floor" 1
    (let ((acc s))
      (declare (type fixnum acc))
      (dotimes (i 50000)
        (let* ((yr (+ 1975 (mod i 75)))
               (mo (1+ (mod i 12)))
               (da (1+ (mod i 28)))
               (hr (mod i 24))
               (mi (mod i 60))
               (se (mod (+ i 17) 60))
               (ut0 (encode-universal-time se mi hr da mo yr 0))
               (ut5 (encode-universal-time se mi hr da mo yr 5)))
          (incf acc (logand #xffff (+ ut0 ut5)))))
      (logand #xffffff acc))))

;;; ============================================================================
;;; 3. NUM25 — Numerics, Bignums, Floats, Ratios & Complex (14 rows)
;;; ============================================================================

(let* ((zdf (vector 0.0d0 0.0d0 0.0d0 0.0d0))
       (zsf (vector 0.0f0 0.0f0 0.0f0 0.0f0))
       (bn1 (make-array 64)) (bn1n (make-array 64))
       (bn2 (make-array 64)) (bn4 (make-array 64))
       (df-neg (make-array 64))
       (l-bn4n-log (make-array 16))
       (wide-strs (make-array 16))
       (rs (make-random-state nil)))
  (dotimes (i 64)
    (let* ((u1 (+ (ash 1 62) (* i #x10000000000003) (* i 1000003) 7))
           (b2 (+ (ash (+ 3 i) 64) (* (+ i 11) 999983) 1))
           (b4 (+ (ash (+ 5 i) 192) (ash (+ 17 i) 128) (ash (+ 31 i) 64)
                  (ash (+ 73 i) 48) (+ 97 i))))
      (setf (svref bn1 i) u1
            (svref bn1n i) (- u1)
            (svref bn2 i) b2
            (svref bn4 i) b4
            (svref df-neg i) (- (+ 1.25d0 (* i 0.03125d0))))))
  (dotimes (i 16)
    (setf (svref l-bn4n-log i)
          (loop for m below 24 collect (- (+ (ash (+ 5 i m) 192) (ash (+ 11 m) 128)
                                             (ash (+ 17 i) 64) (+ 23 m)))))
    (let* ((base (format nil "~D" (+ 123456789 (* i 1009))))
           (ws (make-array 12 :element-type 'character :initial-element #\Space)))
      (dotimes (c 9) (setf (char ws (+ c 1)) (char base c)))
      (setf (svref wide-strs i) ws)))

  ;; 32. decode-float & integer-decode-float on 0.0d0 / 0.0f0 (FP div-by-0 trap!)
  (row25 "num25/decode-idecode-float-zero-df-sf" 1
    (let ((acc 0))
      (dotimes (k 10000 acc)
        (let ((d (svref zdf (logand k 3)))
              (sf (svref zsf (logand k 3))))
          (multiple-value-bind (m1 e1 s1) (decode-float d)
            (multiple-value-bind (m2 e2 s2) (integer-decode-float d)
              (multiple-value-bind (m3 e3 s3) (decode-float sf)
                (multiple-value-bind (m4 e4 s4) (integer-decode-float sf)
                  (setf acc (logand #x3fffffff
                                    (+ (* 31 acc) (truncate m1) e1 (truncate s1)
                                       m2 e2 s2 (truncate m3) e3 (truncate s3)
                                       m4 e4 s4)))))))))))

  ;; 33. (ldb (byte s p) (ash bignum k))
  (row25 "num25/ldb-of-ash-multi-limb-bignum" 1
    (let ((acc 0))
      (dotimes (k 400000 acc)
        (let ((b (svref bn4 (logand k 63))))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 64) (ash b -64))
                               (ldb (byte 12 80) (ash b 16)))))))))

  ;; 34. make-random-state default (0-arg) and copy
  (row25 "num25/make-random-state-default-and-copy" 1
    (let ((acc 0))
      (dotimes (k 1200000 acc)
        (let ((s1 (make-random-state))
              (s2 (make-random-state rs)))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (if (random-state-p s1) 1 0)
                               (if (random-state-p s2) 2 0))))))))

  ;; 35. Unary reciprocal (/ bignum)
  (row25 "num25/unary-reciprocal-bignums" 1
    (let ((acc 0))
      (dotimes (k 200000 acc)
        (let ((j (logand k 63)))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 0) (denominator (/ (svref bn1 j))))
                               (ldb (byte 12 0) (denominator (/ (svref bn1n j))))
                               (ldb (byte 12 0) (denominator (/ (svref bn4 j)))))))))))

  ;; 36. isqrt on 1-limb u64 bignums
  (row25 "num25/isqrt-1limb-u64-bignums" 1
    (let ((acc 0))
      (dotimes (k 800000 acc)
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc) (ldb (byte 16 0) (isqrt (svref bn1 (logand k 63))))))))))

  ;; 37. (float 1-limb-bignum 1.0d0)
  (row25 "num25/float-1limb-bignum-to-dfloat" 1
    (let ((acc 0))
      (dotimes (k 800000 acc)
        (let ((f (float (svref bn1 (logand k 63)) 1.0d0)))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc) (truncate (scale-float f -50)))))))))

  ;; 38. 2-arg & 4-arg order/equality comparisons on 1-limb u64 bignums
  (row25 "num25/bignum-1limb-order-and-eq-cmp" 1
    (let ((acc 0))
      (dotimes (k 300000 acc)
        (let* ((j (logand k 31))
               (a (svref bn1 j)) (b (svref bn1 (+ j 1)))
               (c (svref bn1 (+ j 2))) (d (svref bn1 (+ j 3))))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (if (< a b) 1 0) (if (<= b c) 2 0)
                               (if (> d a) 4 0) (if (= a b) 8 0)
                               (if (< a b c d) 16 0))))))))

  ;; 39. lognot & boole-c1/boole-c2 on 1-limb & 4-limb bignums
  (row25 "num25/lognot-and-boole-c1-c2-bignums" 1
    (let ((acc 0))
      (dotimes (k 300000 acc)
        (let ((j (logand k 63)))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 0) (lognot (svref bn1 j)))
                               (ldb (byte 12 64) (lognot (svref bn4 j)))
                               (ldb (byte 12 0) (boole boole-c1 (svref bn1 j) (svref bn2 j)))
                               (ldb (byte 12 64) (boole boole-c2 (svref bn1 j) (svref bn4 j))))))))))

  ;; 40. (apply #'logand/logior/logxor/logeqv list) on negative 4-limb bignums
  (row25 "num25/apply-logops-neg-4limb-bignum-list" 1
    (let ((acc 0))
      (dotimes (k 10000 acc)
        (let ((l4 (svref l-bn4n-log (logand k 15))))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 0) (apply #'logand l4))
                               (ldb (byte 12 64) (apply #'logior l4))
                               (ldb (byte 12 10) (apply #'logxor l4))
                               (ldb (byte 12 20) (apply #'logeqv l4)))))))))

  ;; 41. Strict parse-integer on whitespace-padded wide strings
  (row25 "num25/parse-integer-strict-wide-string" 1
    (let ((acc 0))
      (dotimes (k 500000 acc)
        (setf acc (logand #x3fffffff
                          (+ (* 31 acc) (ldb (byte 16 0) (parse-integer (svref wide-strs (logand k 15))))))))))

  ;; 42. 2-arg ffloor/fceiling/ftruncate/fround on (bignum, bignum)
  (row25 "num25/fround-2arg-bignum-by-bignum" 1
    (let ((acc 0))
      (dotimes (k 60000 acc)
        (let* ((j (logand k 63)) (a (svref bn2 j)) (b (svref bn1 j)))
          (multiple-value-bind (q1 r1) (ffloor a b)
            (multiple-value-bind (q2 r2) (fceiling a b)
              (multiple-value-bind (q3 r3) (ftruncate a b)
                (multiple-value-bind (q4 r4) (fround a b)
                  (setf acc (logand #x3fffffff
                                    (+ (* 31 acc)
                                       (truncate q1) (ldb (byte 12 0) r1)
                                       (truncate q2) (ldb (byte 12 0) r2)
                                       (truncate q3) (ldb (byte 12 0) r3)
                                       (truncate q4) (ldb (byte 12 0) r4))))))))))))

  ;; 43. (expt bignum 2) & (expt bignum 3)
  (row25 "num25/expt-bignum-const-pow-2-and-3" 1
    (let ((acc 0))
      (dotimes (k 200000 acc)
        (let ((j (logand k 63)))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 64) (expt (svref bn1 j) 2))
                               (ldb (byte 12 64) (expt (svref bn1 j) 3))
                               (ldb (byte 12 64) (expt (svref bn2 j) 2)))))))))

  ;; 44. 1-arg (log negative-double-float)
  (row25 "num25/log-1arg-neg-dfloat" 1
    (let ((acc 0))
      (dotimes (k 150000 acc)
        (let ((z (log (svref df-neg (logand k 63)))))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (truncate (* 1000.0d0 (realpart z)))
                               (truncate (* 1000.0d0 (imagpart z))))))))))

  ;; 45. 4-arg min/max on 1-limb u64 bignums
  (row25 "num25/minmax-4arg-1limb-bignums" 1
    (let ((acc 0))
      (dotimes (k 250000 acc)
        (let* ((j (logand k 31))
               (a (svref bn1 j)) (b (svref bn1 (+ j 1)))
               (c (svref bn1 (+ j 2))) (d (svref bn1 (+ j 3))))
          (setf acc (logand #x3fffffff
                            (+ (* 31 acc)
                               (ldb (byte 12 0) (min a b c d))
                               (ldb (byte 12 0) (max a b c d))))))))))

;;; ============================================================================
;;; 4. ARR25 / STR25 / CHAR25 — Arrays, Bit-Vectors, Strings & Characters (16 rows)
;;; ============================================================================

(let* ((nc-names (vector "a" "A" "z" "Z" "Space" "SPACE" "Newline" "newline"))
       (dims2-v (vector '(4 8) '(2 16) '(8 4) '(4 8)))
       (bg-u16-128 (let ((v (make-array 128 :element-type '(unsigned-byte 16) :initial-element 0)))
                     (dotimes (i 128 v) (setf (aref v i) (logand (+ (* i 7) 3) #xffff)))))
       (bv128 (let ((v (make-array 128 :element-type 'bit :initial-element 0)))
                (dotimes (i 128 v) (setf (sbit v i) (logand i 1)))))
       (s16v128 (let ((v (make-array 128 :element-type '(signed-byte 16) :initial-element 0)))
                  (dotimes (i 128 v) (setf (aref v i) (- (* i 3) 200)))))
       (f64v128 (let ((v (make-array 128 :element-type 'double-float :initial-element 0.0d0)))
                  (dotimes (i 128 v) (setf (aref v i) (float (+ i 1) 1.0d0)))))
       (wstr128 (let ((v (make-array 128 :element-type 'character :initial-element #\a)))
                  (dotimes (i 128 v) (setf (char v i) (code-char (+ 65 (mod i 26)))))))
       (d1-u16-src (make-array 192 :element-type '(unsigned-byte 16) :initial-element 9))
       (d2-u16-src (make-array 160 :element-type '(unsigned-byte 16)
                               :displaced-to d1-u16-src :displaced-index-offset 8))
       (d3-u16-src (make-array 128 :element-type '(unsigned-byte 16)
                               :displaced-to d2-u16-src :displaced-index-offset 8))
       (f64-bg1024 (let ((v (make-array 1024 :element-type 'double-float :initial-element 0.0d0)))
                     (dotimes (i 1024 v) (setf (aref v i) (float (mod i 17) 1.0d0)))))
       (sv256 (make-array 256 :initial-element 3))
       (bv2048 (make-array 2048 :element-type 'bit :initial-element 0))
       (big63 #x4000000000000000)
       (u15-scratch (make-array 128 :element-type '(unsigned-byte 15) :initial-element 0))
       (b5a (make-array '(2 2 2 4 8) :element-type 'bit :initial-element 1))
       (b5b (let ((a (make-array '(2 2 2 4 8) :element-type 'bit :initial-element 0)))
              (dotimes (i 256 a) (setf (row-major-aref a i) (logand i 1)))))
       (b5r (make-array '(2 2 2 4 8) :element-type 'bit :initial-element 0))
       (adj-bv200 (make-array 200 :element-type 'bit :adjustable t :fill-pointer 150 :initial-element 1))
       (sbv200-a (make-array 200 :element-type 'bit :initial-element 1))
       (sbv200-b (let ((v (make-array 200 :element-type 'bit :initial-element 0)))
                   (dotimes (i 200 v) (setf (sbit v i) (logand i 1)))))
       (bit-hof-fns (vector #'bit-and #'bit-xor #'bit-ior #'bit-not))
       (du-bg1 (let ((v (make-array 4200 :element-type 'bit :initial-element 0)))
                 (dotimes (i 4200 v) (setf (sbit v i) (logand (+ i 1) 1)))))
       (du-bg2 (let ((v (make-array 4200 :element-type 'bit :initial-element 0)))
                 (dotimes (i 4200 v) (setf (sbit v i) (logand (ash i -1) 1)))))
       (du-bg3 (make-array 4200 :element-type 'bit :initial-element 0))
       (du1 (make-array 4096 :element-type 'bit :displaced-to du-bg1 :displaced-index-offset 3))
       (du2 (make-array 4096 :element-type 'bit :displaced-to du-bg2 :displaced-index-offset 11))
       (du-out (make-array 4096 :element-type 'bit :displaced-to du-bg3 :displaced-index-offset 5))
       (hof-set-fns (vector (lambda (v a i) (setf (aref a i) v))
                            (lambda (v a r c) (setf (aref a r c) v))
                            (lambda (v a i) (setf (row-major-aref a i) v))
                            (lambda (v a) (setf (fill-pointer a) v))
                            #'fill-pointer))
       (hf-f64 (make-array 64 :element-type 'double-float :initial-element 0.0d0))
       (hf-u16 (make-array '(8 8) :element-type '(unsigned-byte 16) :initial-element 0))
       (hf-c64 (make-array 64 :element-type '(complex single-float) :initial-element #C(0.0f0 0.0f0)))
       (hf-fpv (make-array 64 :element-type '(unsigned-byte 32) :adjustable t :fill-pointer 0))
       (bg-c64 (make-array 128 :element-type '(complex single-float) :initial-element #C(1.0f0 0.5f0)))
       (d1-c64 (make-array 96 :element-type '(complex single-float) :displaced-to bg-c64 :displaced-index-offset 8))
       (d2-c64 (make-array 64 :element-type '(complex single-float) :displaced-to d1-c64 :displaced-index-offset 8))
       (bg-s64 (make-array 128 :element-type '(signed-byte 64) :initial-element 0))
       (d1-s64 (make-array 96 :element-type '(signed-byte 64) :displaced-to bg-s64 :displaced-index-offset 8))
       (d2-s64 (make-array 64 :element-type '(signed-byte 64) :displaced-to d1-s64 :displaced-index-offset 8))
       (bg-u2 (make-array 128 :element-type '(unsigned-byte 2) :initial-element 0))
       (d1-u2 (make-array 96 :element-type '(unsigned-byte 2) :displaced-to bg-u2 :displaced-index-offset 8))
       (d2-u2 (make-array 64 :element-type '(unsigned-byte 2) :displaced-to d1-u2 :displaced-index-offset 8))
       (m2-u15 (make-array '(8 16) :element-type '(unsigned-byte 15) :initial-element 0))
       (d-u15 (make-array 64 :element-type '(unsigned-byte 15) :displaced-to m2-u15 :displaced-index-offset 12))
       (m2-u31 (make-array '(8 16) :element-type '(unsigned-byte 31) :initial-element 0))
       (d-u31 (make-array 64 :element-type '(unsigned-byte 31) :displaced-to m2-u31 :displaced-index-offset 12))
       (a6-disp (make-array '(2 2 2 2 2 4) :element-type '(unsigned-byte 16)
                            :adjustable t
                            :displaced-to bg-u16-128 :displaced-index-offset 0))
       (a7-simp (make-array '(2 2 2 2 2 2 2) :element-type '(unsigned-byte 8) :initial-element 1))
       (meta-fns (vector #'array-dimension #'array-total-size #'array-displacement
                         #'array-element-type #'array-rank #'adjustable-array-p
                         #'array-has-fill-pointer-p #'array-dimensions))
       (uaet25-specs (vector '(and double-float (not (double-float 0.0d0 1.0d0)))
                             '(and (complex (single-float 0.0f0 1.0f0)) complex)
                             '(and standard-char (member #\a #\b #\c))
                             '(and (or (integer 0 10) (integer 20 30)) (integer 5 25))
                             '(and (integer 0 100) (not (or (integer 0 10) (integer 90 100))))))
       (s-tok "____token____")
       (s-long1 (make-string 128 :element-type 'base-char :initial-element #\a))
       (s-long2 (let ((s (make-string 128 :element-type 'base-char :initial-element #\a)))
                  (setf (char s 120) #\b) s))
       (str-hof-fns (vector #'string= #'string-equal #'string< #'string-lessp))
       (b2k (let ((s (make-string 2100 :element-type 'base-char :initial-element #\a)))
              (dotimes (i 2100 s) (setf (char s i) (code-char (+ 97 (mod i 26)))))))
       (w2k (let ((s (make-string 2100 :element-type 'character :initial-element #\a)))
              (dotimes (i 2099) (setf (char s i) (code-char (+ 97 (mod i 26)))))
              (setf (char s 2052) #\z)
              (setf (char s 2099) (code-char #x03B1))
              s))
       (w2k-up (let ((s (make-string 2100 :element-type 'character :initial-element #\A)))
                 (dotimes (i 2099) (setf (char s i) (code-char (+ 65 (mod i 26)))))
                 (setf (char s 2099) (code-char #x03B1))
                 s))
       (db2k (make-array 2045 :element-type 'base-char :displaced-to b2k :displaced-index-offset 5))
       (dw2k (make-array 2045 :element-type 'character :displaced-to w2k :displaced-index-offset 5))
       (dw2k-up (make-array 2045 :element-type 'character :displaced-to w2k-up :displaced-index-offset 5))
       (trim-bag6 (concatenate 'string (list #\Space #\Tab #\; #\: #\, #\Newline)))
       (b-pad (concatenate 'string
                           (make-string 32 :element-type 'base-char :initial-element #\Space)
                           (make-string 448 :element-type 'base-char :initial-element #\x)
                           (make-string 32 :element-type 'base-char :initial-element #\;)))
       (w-pad (let ((s (make-string 512 :element-type 'character :initial-element #\x)))
                (dotimes (i 32)
                  (setf (char s i) (if (evenp i) #\Space (code-char #xA0)))
                  (setf (char s (- 511 i)) (if (evenp i) #\; (code-char #xA0))))
                s))
       (trim-hof-fns (vector #'string-trim #'string-left-trim #'string-right-trim))
       (ch-asc (vector #\a #\b #\c #\d #\e #\f #\g #\h #\i))
       (ch-6pg (vector #\a (code-char #xE9) (code-char #x3B1) (code-char #x430)
                       (code-char #x561) (code-char #x1E01) (code-char #xFF41)))
       (ch-2pg-list (list #\a #\b (code-char #xE9) (code-char #xF6)
                          (code-char #x3B1) (code-char #x3B2)))
       (ch-cmp-fns (vector #'char< #'char-lessp #'char-not-equal #'char/=))
       (cc-hof-fns (vector #'code-char #'char-code #'char-int))
       (bit-acc-fns (vector #'bit #'sbit
                            (lambda (v a) (setf (bit a) v))
                            (lambda (v a i0 i1 i2 i3 i4) (setf (sbit a i0 i1 i2 i3 i4) v))
                            (lambda (v a i0 i1 i2 i3 i4 i5) (setf (bit a i0 i1 i2 i3 i4 i5) v))))
       (b0-hof (make-array nil :element-type 'bit :initial-element 0))
       (b5-hof (make-array '(2 2 2 2 4) :element-type 'bit :initial-element 0))
       (b6-hof (make-array '(2 2 2 2 2 2) :element-type 'bit :initial-element 0)))

  ;; 46. [BUG] adjust-array on adjustable (array nil (*)) corrupts element-type NIL -> T
  (row25 "arr25/adjust-array-nil-element-type-corrupt-bug" 4000
    (let* ((a (make-array 0 :element-type nil :adjustable t))
           (et (array-element-type a))
           (sp (stringp a)))
      (adjust-array a 0)
      (if (and (equal (array-element-type a) et)
               (eq (stringp a) sp))
          1 0)))

  ;; 47. [BUG] name-char violates ANSI string-equal case-insensitivity on 1-char strings
  (row25 "char25/name-char-single-char-case-sensitive-bug" 40000
    (+ (if (eql (name-char (svref nc-names 0)) (name-char (svref nc-names 1))) 1 0)
       (if (eql (name-char (svref nc-names 2)) (name-char (svref nc-names 3))) 2 0)
       (if (eql (name-char (svref nc-names 4)) (name-char (svref nc-names 5))) 4 0)
       (if (eql (name-char (svref nc-names 6)) (name-char (svref nc-names 7))) 8 0)))

  ;; 48.
  (row25 "arr25/make-array-5d-and-dyn-list-dims-adj-disp" 8000
    (let* ((d2 (svref dims2-v (logand s 3)))
           (a5f (make-array '(2 2 2 2 4) :element-type 'double-float :initial-element 1.5d0))
           (a5u (make-array '(2 2 2 2 4) :element-type '(unsigned-byte 16) :initial-element (+ 7 s)))
           (ad2 (make-array d2 :element-type 'double-float :adjustable t :initial-element 2.5d0))
           (dp2 (make-array d2 :element-type '(unsigned-byte 16)
                            :displaced-to bg-u16-128 :displaced-index-offset (+ 4 (logand s 15)))))
      (+ (truncate (aref a5f 1 1 1 1 3))
         (aref a5u 1 1 1 1 3)
         (truncate (aref ad2 1 3))
         (aref dp2 1 3))))

  ;; 49.
  (row25 "arr25/make-array-ic-cross-type-bit-s16-f64-and-3level-disp" 1200
    (let ((a (make-array 128 :element-type '(unsigned-byte 8) :initial-contents bv128))
          (b (make-array 128 :element-type '(signed-byte 64) :initial-contents s16v128))
          (c (make-array 128 :initial-contents f64v128))
          (d (make-array 128 :element-type 'base-char :initial-contents wstr128))
          (e (make-array 128 :element-type '(unsigned-byte 16) :initial-contents d3-u16-src)))
      (+ (aref a 127) (logand #xff (aref b 127)) (truncate (svref c 127))
         (char-code (char d 127)) (aref e 127))))

  ;; 50.
  (row25 "arr25/adjust-array-3d-displaced-undisplace-and-grow-sv-bit-ie" 400
    (let* ((d3 (make-array '(4 8 16) :element-type 'double-float :adjustable t
                           :displaced-to f64-bg1024 :displaced-index-offset 32))
           (r3 (adjust-array d3 '(4 8 20) :initial-element 2.5d0))
           (sv2 (adjust-array sv256 2048 :initial-element s))
           (bv2 (adjust-array bv2048 8192 :initial-element 1)))
      (+ (truncate (aref r3 3 7 15))
         (truncate (aref r3 3 7 19))
         (svref sv2 2047)
         (sbit bv2 8191))))

  ;; 51.
  (row25 "arr25/vpe-3arg-u63-disp-narrow-and-displaced-grow-undisplace" 1500
    (let ((v63 (make-array 64 :element-type '(unsigned-byte 63) :adjustable t :fill-pointer 0))
          (dn15 (make-array 64 :element-type '(unsigned-byte 15) :adjustable t :fill-pointer 0
                            :displaced-to u15-scratch :displaced-index-offset 8))
          (dg (make-array 16 :element-type 'double-float :adjustable t :fill-pointer 0
                          :displaced-to f64-bg1024 :displaced-index-offset 8)))
      (dotimes (i 48)
        (vector-push-extend (+ big63 i s) v63 32)
        (vector-push-extend (logand (+ i s) #x3fff) dn15 16))
      (dotimes (i 32)
        (vector-push-extend (float (+ i s) 1.0d0) dg 32))
      (+ (logand #xff (aref v63 47)) (aref dn15 47) (truncate (aref dg 31)) (fill-pointer dg))))

  ;; 52.
  (row25 "arr25/bit-ops-5d-hof-and-unaligned-4k-displaced" 3000
    (let* ((f-and (svref bit-hof-fns 0))
           (f-xor (svref bit-hof-fns 1))
           (f-not (svref bit-hof-fns 3))
           (r5 (bit-and b5a b5b b5r))
           (rn (bit-not adj-bv200))
           (ha (funcall f-and sbv200-a sbv200-b))
           (hx (funcall f-xor sbv200-a sbv200-b))
           (hn (funcall f-not sbv200-b)))
      (bit-xor du1 du2 du-out)
      (bit-andc1 du1 du2 du-out)
      (+ (row-major-aref r5 (logand s 255))
         (* 2 (sbit rn (mod s 200)))
         (* 4 (sbit ha (mod s 200)))
         (* 8 (sbit hx (mod s 200)))
         (* 16 (sbit hn (mod s 200)))
         (* 32 (aref du-out (mod (* s 61) 4096))))))

  ;; 53.
  (row25 "arr25/hof-setf-aref-setf-rma-and-setf-fill-pointer" 35000
    (let ((fsa1 (svref hof-set-fns 0))
          (fsa2 (svref hof-set-fns 1))
          (fsr (svref hof-set-fns 2))
          (fsf (svref hof-set-fns 3))
          (ffp (svref hof-set-fns 4))
          (r (logand s 7))
          (c (logand (ash s -3) 7)))
      (funcall fsa1 (float (+ 1 s) 1.0d0) hf-f64 s)
      (funcall fsa2 (+ 10 s) hf-u16 r c)
      (funcall fsr (complex (float (+ 2 s) 1.0f0) 0.5f0) hf-c64 s)
      (funcall fsf (+ 1 (logand s 31)) hf-fpv)
      (+ (truncate (aref hf-f64 s))
         (aref hf-u16 r c)
         (truncate (realpart (row-major-aref hf-c64 s)))
         (funcall ffp hf-fpv))))

  ;; 54.
  (row25 "arr25/setf-rma-2level-disp-c64-s64-u2-and-disp-narrow" 35000
    (setf (row-major-aref d2-c64 s) (complex (float (+ 1 s) 1.0f0) 0.5f0)
          (row-major-aref d2-s64 s) (+ -1000 s)
          (row-major-aref d2-u2 s) (logand s 3)
          (row-major-aref d-u15 s) (+ 100 s)
          (row-major-aref d-u31 s) (+ #x10000 s))
    (+ (truncate (realpart (row-major-aref d2-c64 s)))
       (logand #xff (row-major-aref d2-s64 s))
       (row-major-aref d2-u2 s)
       (row-major-aref d-u15 s)
       (logand #xff (row-major-aref d-u31 s))))

  ;; 55.
  (row25 "arr25/array-meta-hof-and-6d-displaced-total-size" 25000
    (let ((f-dim (svref meta-fns 0))
          (f-tot (svref meta-fns 1))
          (f-dsp (svref meta-fns 2))
          (f-et  (svref meta-fns 3))
          (f-rk  (svref meta-fns 4))
          (f-adj (svref meta-fns 5))
          (f-fp  (svref meta-fns 6))
          (f-dms (svref meta-fns 7))
          (ax (mod s 6)))
      (multiple-value-bind (tgt off) (funcall f-dsp a6-disp)
        (+ (funcall f-dim a6-disp ax)
           (funcall f-tot a6-disp)
           (if tgt off 0)
           (if (funcall f-et a6-disp) 1 0)
           (funcall f-rk a7-simp)
           (if (funcall f-adj a6-disp) 1 0)
           (if (funcall f-fp a6-disp) 1 0)
           (length (funcall f-dms a7-simp))))))

  ;; 56.
  (row25 "arr25/uaet-not-float-complex-range-stdchar-and-disjoint-or" 1500
    (let ((sum 0))
      (dotimes (i 5 sum)
        (when (upgraded-array-element-type (svref uaet25-specs i))
          (incf sum (+ i 1))))))

  ;; 57.
  (row25 "str25/string-cmp-hof-and-literal-first-subrange-char-desig" 20000
    (let ((f-eq (svref str-hof-fns 0))
          (f-ci (svref str-hof-fns 1))
          (f-lt (svref str-hof-fns 2))
          (f-lp (svref str-hof-fns 3))
          (off (+ 4 (logand s 0))))
      (+ (if (string= "token" s-tok :start2 off :end2 (+ off 5)) 1 0)
         (if (string-equal "TOKEN" s-tok :start2 off :end2 (+ off 5)) 2 0)
         (if (string= s-tok #\t :start1 off :end1 (+ off 1)) 4 0)
         (if (string-equal s-tok #\T :start1 off :end1 (+ off 1)) 8 0)
         (if (funcall f-eq s-long1 s-long1) 16 0)
         (if (funcall f-ci s-long1 s-long1) 32 0)
         (or (funcall f-lt s-long1 s-long2) 0)
         (or (funcall f-lp s-long1 s-long2) 0))))

  ;; 58.
  (row25 "str25/string-cmp-mixed-base-wide-2kb-subrange-and-disp" 2500
    (+ (if (string= b2k w2k :start1 5 :end1 2050 :start2 5 :end2 2050) 1 0)
       (or (string< b2k w2k :start1 5 :end1 2055 :start2 5 :end2 2055) 0)
       (if (string= db2k dw2k) 2 0)
       (if (string-equal db2k dw2k-up) 4 0)))

  ;; 59.
  (row25 "str25/string-trim-char-desig-hof-and-latin1-const-bag" 3000
    (let* ((f-trim (svref trim-hof-fns 0))
           (f-lt   (svref trim-hof-fns 1))
           (t1 (string-trim " " #\Space))
           (t2 (string-trim "ab" #\c))
           (t3 (string-trim '(#\Space #\Tab #\; #\: #\, #.(code-char #xA0)) w-pad))
           (t4 (funcall f-trim trim-bag6 b-pad))
           (t5 (funcall f-lt trim-bag6 b-pad)))
      (+ (length t1) (length t2) (length t3) (length t4) (length t5))))

  ;; 60.
  (row25 "char25/char-cmp-hof-9arg-and-apply-2page-nonascii-neq" 15000
    (let ((f-lt (svref ch-cmp-fns 0))
          (f-lp (svref ch-cmp-fns 1))
          (f-ne (svref ch-cmp-fns 2))
          (a0 (svref ch-asc 0)) (a1 (svref ch-asc 1)) (a2 (svref ch-asc 2))
          (a3 (svref ch-asc 3)) (a4 (svref ch-asc 4)) (a5 (svref ch-asc 5))
          (a6 (svref ch-asc 6)) (a7 (svref ch-asc 7)) (a8 (svref ch-asc 8))
          (p0 (svref ch-6pg 0)) (p1 (svref ch-6pg 1)) (p2 (svref ch-6pg 2))
          (p3 (svref ch-6pg 3)) (p4 (svref ch-6pg 4)) (p5 (svref ch-6pg 5))
          (p6 (svref ch-6pg 6)))
      (+ (if (funcall f-lt a0 a1 a2 a3 a4 a5 a6 a7 a8) 1 0)
         (if (funcall f-lp a0 a1 a2 a3 a4 a5 a6 a7 a8) 2 0)
         (if (funcall f-ne p0 p1 p2 p3 p4 p5 p6) 4 0)
         (if (apply #'char/= ch-2pg-list) 8 0)
         (if (apply #'char-not-equal ch-2pg-list) 16 0))))

  ;; 61.
  (row25 "char25/hof-code-char-char-code-and-bit-sbit-0d-5d-6d-hof" 30000
    (let* ((f-cc (svref cc-hof-fns 0))
           (f-cd (svref cc-hof-fns 1))
           (f-ci (svref cc-hof-fns 2))
           (f-bit (svref bit-acc-fns 0))
           (f-sbit (svref bit-acc-fns 1))
           (f-bit0-set (svref bit-acc-fns 2))
           (f-sbit5-set (svref bit-acc-fns 3))
           (f-bit6-set (svref bit-acc-fns 4))
           (ch (funcall f-cc (+ 65 (mod s 26))))
           (b0 (logand s 1))
           (b1 (logand (ash s -1) 1))
           (b2 (logand (ash s -2) 1)))
      (funcall f-bit0-set b0 b0-hof)
      (funcall f-sbit5-set b1 b5-hof b0 b1 b2 b0 (logand s 3))
      (funcall f-bit6-set b2 b6-hof b0 b1 b2 b0 b1 b2)
      (+ (funcall f-cd ch)
         (funcall f-ci ch)
         (funcall f-bit b0-hof)
         (* 2 (funcall f-sbit b5-hof b0 b1 b2 b0 (logand s 3)))
         (* 4 (funcall f-bit b6-hof b0 b1 b2 b0 b1 b2))))))

;;; ============================================================================
;;; 5. SEQ25 & LIST25 — Sequences & Lists (15 rows)
;;; ============================================================================

(defun make-bstr25 (n)
  (let ((s (make-string 6 :element-type 'base-char :initial-element #\a)))
    (setf (char s 0) #\k
          (char s 1) (code-char (+ 48 (mod (floor n 100) 10)))
          (char s 2) (code-char (+ 48 (mod (floor n 10) 10)))
          (char s 3) (code-char (+ 48 (mod n 10)))
          (char s 4) #\x
          (char s 5) #\y)
    s))

(let* ((bs16 (make-string 16 :element-type 'base-char :initial-element #\a))
       (u8-512 (make-array 512 :element-type '(unsigned-byte 8)
                           :initial-contents (loop for i below 512 collect (mod (* i 17) 251))))
       (u16-512 (make-array 512 :element-type '(unsigned-byte 16)
                            :initial-contents (loop for i below 512 collect (+ 260 (mod (* i 41) 300)))))
       (s32-512 (make-array 512 :element-type '(signed-byte 32)
                            :initial-contents (loop for i below 512 collect (- (mod (* i 37) 500) 250))))
       (s32-512b (make-array 512 :element-type '(signed-byte 32)
                             :initial-contents (loop for i below 512 collect (- (mod (* i 53) 500) 250))))
       (s32-hi (make-array 512 :element-type '(signed-byte 32) :initial-element 1000))
       (f64-hi (make-array 512 :element-type 'double-float :initial-element 10000.0d0))
       (s32-disp (make-array 500 :element-type '(signed-byte 32)
                             :displaced-to s32-512 :displaced-index-offset 6))
       (s32-fp (make-array 520 :element-type '(signed-byte 32) :fill-pointer 512 :initial-element 0))
       (s32-dst-raw (make-array 520 :element-type '(signed-byte 32) :initial-element 0))
       (s32-disp-dst (make-array 500 :element-type '(signed-byte 32)
                                 :displaced-to s32-dst-raw :displaced-index-offset 6))
       (list-dst (make-list 512 :initial-element 0))
       (bv-2048 (make-array 2048 :element-type 'bit
                            :initial-contents (loop for i below 2048 collect (logand i 1))))
       (bv-disp (make-array 1900 :element-type 'bit :displaced-to bv-2048 :displaced-index-offset 7))
       (u2-1024 (make-array 1024 :element-type '(unsigned-byte 2)
                            :initial-contents (loop for i below 1024 collect (logand i 3))))
       (u2-disp (make-array 900 :element-type '(unsigned-byte 2) :displaced-to u2-1024 :displaced-index-offset 5))
       (sv-pairs-fmt (let ((v (make-array 512)))
                       (dotimes (i 512 v) (setf (svref v i) (cons (format nil "k~D" i) i)))))
       (sv-bpairs (let ((v (make-array 512)))
                    (dotimes (i 512 v) (setf (svref v i) (cons (make-bstr25 i) i)))))
       (sv-strs-fmt (let ((v (make-array 512)))
                      (dotimes (i 512 v) (setf (svref v i) (format nil "Key-~D" (mod i 64))))))
       (l60-b1 (loop for i below 60 collect (make-bstr25 i)))
       (l60-b2 (loop for i below 60 collect (make-bstr25 (+ i 30))))
       (l60-n1 (loop for i below 60 collect (list 'a i (list 'b i))))
       (l60-n2 (loop for i below 60 collect (list 'a (+ i 30) (list 'b (+ i 30)))))
       (tgt-b (make-bstr25 490))
       (tgt-b-up (string-upcase (make-bstr25 490))))

  ;; 62. [BUG] subseq/reverse/remove/remove-if/remove-duplicates/merge drop strict base-string mark
  (row25 "seq25/base-string-strictness-bug" 200
    (let ((wch (code-char 955)))
      (flet ((rejects-wide-p (st)
               (if (typep wch 'base-char)
                   1
                   (handler-case
                       (progn (setf (char st 0) wch) 0)
                     (type-error () 1)))))
        (+ (rejects-wide-p (subseq bs16 0 8))
           (* 2  (rejects-wide-p (reverse bs16)))
           (* 4  (rejects-wide-p (remove #\a bs16 :count 2)))
           (* 8  (rejects-wide-p (remove-if #'digit-char-p bs16)))
           (* 16 (rejects-wide-p (remove-duplicates bs16)))
           (* 32 (rejects-wide-p (merge 'base-string (copy-seq bs16) (copy-seq bs16) #'char<)))))))

  ;; 63.
  (row25 "seq25/every-3seq-4seq-cross-type" 10000
    (+ (if (every #'<= u8-512 u16-512 s32-hi) 1 0)
       (if (every #'<= u8-512 u16-512 s32-hi f64-hi) 2 0)
       s))

  ;; 64.
  (row25 "seq25/notany-3seq-cross-type-lambda" 8000
    (+ (if (notany (lambda (a b c) (> (+ a b) c)) u8-512 u16-512 s32-hi) 1 0)
       (if (some (lambda (a b c) (> (+ a b) (- c 200))) u8-512 u16-512 s32-hi) 2 0)
       s))

  ;; 65.
  (row25 "seq25/map-into-list-from-typed-vecs" 8000
    (map-into list-dst #'+ u16-512 s32-512)
    (let ((a (car list-dst)))
      (map-into list-dst (lambda (x y z) (+ x y z)) u8-512 u16-512 s32-512)
      (+ a (car list-dst) s)))

  ;; 66.
  (row25 "seq25/replace-bit-and-u2-overlap-backward" 80000
    (replace bv-2048 bv-2048 :start1 13 :end1 1900 :start2 5 :end2 1892)
    (replace u2-1024 u2-1024 :start1 13 :end1 900 :start2 6 :end2 893)
    (+ (sbit bv-2048 (+ 500 s)) (aref u2-1024 (+ 500 s))))

  ;; 67.
  (row25 "seq25/map-list-multi-typed-vecs" 2500
    (let ((r1 (map 'list #'+ s32-512 s32-512b))
          (r2 (map 'list (lambda (a b c) (+ a b c)) u8-512 u16-512 s32-512)))
      (+ (car r1) (car r2) s)))

  ;; 68.
  (row25 "seq25/position-sv-key-car-equal-and-string-ci" 1200
    (+ (or (position "k490" sv-pairs-fmt :key #'car :test #'equal) 0)
       (or (position tgt-b sv-bpairs :key #'car :test #'equal) 0)
       (or (position tgt-b-up sv-bpairs :key #'car :test #'string-equal) 0)
       s))

  ;; 69.
  (row25 "seq25/map-into-3src-fp-and-disp-typed" 3000
    (setf (fill-pointer s32-fp) 0)
    (map-into s32-fp (lambda (a b c) (+ a b c)) u8-512 u16-512 s32-512)
    (map-into s32-disp-dst (lambda (a b c) (+ a b c)) u8-512 u16-512 s32-512)
    (+ (fill-pointer s32-fp) (aref s32-fp s) (aref s32-disp-dst s)))

  ;; 70.
  (row25 "list25/set-ops-60x60-equal-quadratic-cliff" 1200
    (+ (length (intersection l60-b1 l60-b2 :test #'equal))
       (* 3 (length (union l60-n1 l60-n2 :test #'equal)))
       s))

  ;; 71.
  (row25 "seq25/substitute-sv-key-car-equal" 1800
    (let ((r (substitute '(hit . 7) "k490" sv-pairs-fmt :key #'car :test #'equal)))
      (+ (cdr (svref r 490)) (cdr (svref r s)))))

  ;; 72.
  (row25 "seq25/count-disp-typed-key" 5000
    (+ (count (- (logand s 31) 15) s32-disp :key #'1+) s))

  ;; 73.
  (row25 "seq25/count-sv-equalp-strings" 3000
    (+ (count "key-7" sv-strs-fmt :test #'equalp) s))

  ;; 74.
  (row25 "seq25/nreverse-displaced-u2" 3000
    (nreverse u2-disp)
    (+ (aref u2-disp s) (aref u2-disp (- 899 s))))

  ;; 75.
  (row25 "seq25/fill-displaced-bit-and-u2" 160000
    (fill bv-disp (logand s 1))
    (fill u2-disp (logand s 3))
    (+ (bit bv-disp s) (aref u2-disp s)))

  ;; 76.
  (row25 "seq25/map-nil-3seq-cross-type" 4000
    (let ((acc 0))
      (map nil (lambda (a b c) (incf acc (+ a b c))) u8-512 u16-512 s32-512)
      (+ acc s))))

;;; ============================================================================
;;; 6. HASH25 / PKG25 / PATH25 — Hash Tables, Packages & Pathnames (15 rows)
;;; ============================================================================

(setf (logical-pathname-translations "R25N")
      (list (list "R25N:**;*.*.*" "/tmp/r25n/**/*.*")))
(setf (logical-pathname-translations "R25FN")
      (list (list "R25FN:**;*.*.*" "/tmp/r25fn/**/*.*")))
(setf (logical-pathname-translations "R25PL")
      (list (list "R25PL:**;*.*.*" "/tmp/r25pl/**/*.*")))

(let* ((ht-eq-fc (make-hash-table :test #'equal :size 256))
       (chars-64 (coerce "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!?"
                         'simple-vector))
       (ht-sp-t1 (make-hash-table :test #'equal :size 4096))
       (ht-sp-t2 (make-hash-table :test #'equal :size 4096))
       (ht-sp-wneg1 (make-hash-table :test #'equal :size 4096))
       (avs-32 (make-array 32))
       (m2s-32 (make-array 32))
       (ht-eq-hdr (make-hash-table :test #'equal :size 256))
       (fns-64 (make-array 64))
       (ht-eqp-fn (make-hash-table :test #'equalp :size 256))
       (ht65-qs (make-array 32))
       (ht-of-ht65 (make-hash-table :test #'equalp :size 128))
       (pkg-wpi-int (or (find-package "R25-WPI-INT")
                        (make-package "R25-WPI-INT" :use nil)))
       (pkg-wpi-u   (or (find-package "R25-WPI-ALL-U")
                        (make-package "R25-WPI-ALL-U" :use nil)))
       (pkg-wpi-p   (or (find-package "R25-WPI-ALL-P")
                        (make-package "R25-WPI-ALL-P" :use nil)))
       (pkg-ds-u    (or (find-package "R25-DS-U")
                        (make-package "R25-DS-U" :use nil)))
       (pkg-ds-p    (or (find-package "R25-DS-P")
                        (make-package "R25-DS-P" :use nil)))
       (pn-long1 (make-pathname
                  :directory '(:absolute "very-long-directory-segment-one"
                                         "very-long-directory-segment-two"
                                         "very-long-directory-segment-three"
                                         "very-long-directory-segment-four"
                                         "very-long-directory-segment-five"
                                         "very-long-directory-segment-six")
                  :name "very-long-implementation-module-filename"
                  :type "common-lisp-source"))
       (pn-long2 (make-pathname
                  :directory '(:absolute "opt" "build-artifacts-directory-alpha"
                                         "release-arm64-darwin-v25" "sub-component-module")
                  :name "compiled-output-file-descriptor-table"
                  :type "fasl"))
       (pn-up   (make-pathname :directory '(:relative :up "src" "core") :name "foo" :type "lisp"))
       (pn-wild (make-pathname :directory '(:absolute "opt" :wild-inferiors) :name :wild :type "lisp"))
       (pn-lver (logical-pathname "R25N:SRC;CORE;BAR.LISP.7"))
       (pn-ms-src  (pathname "/a/b/aaaaaaaaaaaaaaaaaaaax.lisp"))
       (pn-ms-pat  (pathname "/a/b/*a*a*a*a*y.lisp"))
       (pn-ms-src2 (pathname "/a/b/foo_bar_baz_qux.lisp"))
       (pn-ms-pat2 (pathname "/a/b/*bar*qux.lisp"))
       (pn-td-src  (make-pathname :directory '(:absolute "alpha" "beta" "gamma") :name "module" :type "lisp"))
       (pn-td-from (make-pathname :name :wild :type "lisp"))
       (pn-td-to   (make-pathname :name :wild :type "fasl"))
       (pn-fn1 (logical-pathname "R25FN:SRC;CORE;BAR.LISP.3"))
       (pn-fn2 (logical-pathname "R25FN:SRC;CORE;BAZ.LISP.NEWEST"))
       (pn-fn3 (logical-pathname "R25FN:SRC;CORE;QUX.LISP.*"))
       (pn-pl-src  (pathname "/opt/src/core/module.lisp"))
       (pn-pl-from (pathname "/opt/src/**/*.lisp"))
       (pn-pl-to   (logical-pathname "R25PL:OUT;**;*.LISP")))

  (dotimes (i 64)
    (let ((k i))
      (setf (gethash i ht-eq-fc) (+ i 10)
            (gethash (svref chars-64 i) ht-eq-fc) (+ i 100)
            (svref fns-64 i) (lambda (x) (+ x k))
            (gethash (svref fns-64 i) ht-eqp-fn) (+ i 1))))

  (dotimes (i 13)
    (setf (gethash (format nil "sp-~D" i) ht-sp-t1) (+ i 1)
          (gethash (format nil "sp-~D" i) ht-sp-t2) (+ i 1)))
  (remhash "sp-12" ht-sp-t1)
  (remhash "sp-12" ht-sp-t2)

  (dotimes (i 5)
    (let ((s1 (make-string 140 :element-type 'base-char :initial-element #\a))
          (s2 (make-string 140 :element-type 'base-char :initial-element #\a)))
      (setf (char s1 10) (code-char (+ 65 i))
            (char s2 50) (code-char (+ 65 i))
            (gethash s1 ht-sp-wneg1) (+ i 1)
            (gethash s2 ht-sp-wneg1) (+ i 10))))

  (dotimes (i 32)
    (let ((a (make-array 4 :adjustable t :initial-element i))
          (m (make-array '(2 2) :initial-element i))
          (h1 (make-hash-table :test #'eql :size 128))
          (h2 (make-hash-table :test #'eql :size 128)))
      (setf (svref avs-32 i) a (svref m2s-32 i) m
            (gethash a ht-eq-hdr) (+ i 1)
            (gethash m ht-eq-hdr) (+ i 100))
      (dotimes (j 64)
        (setf (gethash j h1) j (gethash j h2) j))
      (setf (gethash (+ 1000 i) h1) (+ i 1)
            (gethash (+ 1000 i) h2) (+ i 1)
            (svref ht65-qs i) h2
            (gethash h1 ht-of-ht65) (+ i 1))))

  (let ((s1 (make-array 2000)) (su1 (make-array 2000)) (sp1 (make-array 2000))
        (su2 (make-array 2000)) (sp2 (make-array 2000)))
    (dotimes (i 2000)
      (setf (svref s1 i)  (intern (format nil "WI25-~D" i) pkg-wpi-int)
            (svref su1 i) (intern (format nil "WU25-~D" i) pkg-wpi-u)
            (svref sp1 i) (intern (format nil "WP25-~D" i) pkg-wpi-p)
            (svref su2 i) (intern (format nil "DU25-~D" i) pkg-ds-u)
            (svref sp2 i) (intern (format nil "DP25-~D" i) pkg-ds-p))
      (export (svref su1 i) pkg-wpi-u)
      (export (svref su2 i) pkg-ds-u))
    (dotimes (i 1996)
      (unintern (svref s1 i) pkg-wpi-int)
      (unintern (svref su1 i) pkg-wpi-u)
      (unintern (svref sp1 i) pkg-wpi-p)
      (unintern (svref su2 i) pkg-ds-u)
      (unintern (svref sp2 i) pkg-ds-p))
    (use-package pkg-wpi-u pkg-wpi-p)
    (use-package pkg-ds-u pkg-ds-p))

  ;; 77.
  (row25 "hash25/equal-ht-fixnum-char-setf-remhash" 2500
    (let ((sum 0))
      (dotimes (i 64 (logand #xffffff sum))
        (let ((k (+ i 1000)) (c (svref chars-64 i)))
          (setf (gethash k ht-eq-fc) i)
          (incf sum (or (gethash i ht-eq-fc) 0))
          (incf sum (or (gethash c ht-eq-fc) 0))
          (incf sum (or (gethash k ht-eq-fc) 0))
          (remhash k ht-eq-fc)))))

  ;; 78.
  (row25 "hash25/equal-ht-1tombstone-sparse-cap8k" 10000
    (let ((sum 0))
      (maphash (lambda (k v) (incf sum (+ (length k) v))) ht-sp-t1)
      (with-hash-table-iterator (next ht-sp-t1)
        (loop (multiple-value-bind (m k v) (next)
                (unless m (return))
                (incf sum (+ (length k) v)))))
      (when (equalp ht-sp-t1 ht-sp-t2) (incf sum 1))
      (logand #xffffff sum)))

  ;; 79.
  (row25 "hash25/equal-ht-window-neg1-sparse-cap8k" 20000
    (let ((sum 0))
      (with-hash-table-iterator (next ht-sp-wneg1)
        (loop (multiple-value-bind (m k v) (next)
                (unless m (return (logand #xffffff sum)))
                (incf sum (+ (length k) v)))))))

  ;; 80.
  (row25 "hash25/equal-ht-adj-vec-2d-arr-ops" 6000
    (let ((sum 0))
      (dotimes (i 32)
        (let ((a (svref avs-32 i)) (m (svref m2s-32 i)))
          (setf (gethash a ht-eq-hdr) (+ i 2)
                (gethash m ht-eq-hdr) (+ i 101))
          (incf sum (+ (or (gethash a ht-eq-hdr) 0) (or (gethash m ht-eq-hdr) 0)))))
      (let ((idx (logand s 31)))
        (remhash (svref avs-32 idx) ht-eq-hdr)
        (remhash (svref m2s-32 idx) ht-eq-hdr)
        (setf (gethash (svref avs-32 idx) ht-eq-hdr) (+ idx 1)
              (gethash (svref m2s-32 idx) ht-eq-hdr) (+ idx 100)))
      (logand #xffffff sum)))

  ;; 81.
  (row25 "hash25/equalp-ht-closure-pkg-identity-ops" 8000
    (let ((sum 0))
      (dotimes (i 64)
        (let ((f (svref fns-64 i)))
          (setf (gethash f ht-eqp-fn) (+ i 2))
          (incf sum (or (gethash f ht-eqp-fn) 0))))
      (let ((f0 (svref fns-64 s)))
        (remhash f0 ht-eqp-fn)
        (setf (gethash f0 ht-eqp-fn) (+ s 1)))
      (logand #xffffff sum)))

  ;; 82.
  (row25 "hash25/equalp-ht-ht-keys-65entries-collision" 60
    (let ((sum 0))
      (dotimes (i 32 (logand #xffffff sum))
        (incf sum (or (gethash (svref ht65-qs i) ht-of-ht65) 0)))))

  ;; 83.
  (row25 "pkg25/wpi-sparse-pkg-internal-4096" 4000
    (let ((sum 0))
      (with-package-iterator (next pkg-wpi-int :internal)
        (loop (multiple-value-bind (m sym) (next)
                (unless m (return (logand #xffffff sum)))
                (incf sum (length (symbol-name sym))))))))

  ;; 84.
  (row25 "pkg25/wpi-sparse-pkg-all-kinds-4096" 2500
    (let ((sum 0))
      (with-package-iterator (next pkg-wpi-p :external :internal :inherited)
        (loop (multiple-value-bind (m sym) (next)
                (unless m (return (logand #xffffff sum)))
                (incf sum (length (symbol-name sym))))))))

  ;; 85.
  (row25 "pkg25/do-symbols-sparse-pkg-and-used-4096" 2500
    (let ((sum 0))
      (do-symbols (sym pkg-ds-p (logand #xffffff sum))
        (incf sum (length (symbol-name sym))))))

  ;; 86.
  (row25 "path25/wild-pathname-p-long-ascii-dirs" 40000
    (+ (if (wild-pathname-p pn-long1) 1 2)
       (if (wild-pathname-p pn-long2) 4 8)
       (if (wild-pathname-p pn-long1 :directory) 16 32)
       (if (wild-pathname-p pn-long2 :name) 64 128)))

  ;; 87.
  (row25 "path25/namestring-wild-up-and-logical-int-ver-wots" 20000
    (+ (length (namestring pn-up))
       (length (directory-namestring pn-up))
       (length (file-namestring pn-wild))
       (length (namestring pn-lver))))

  ;; 88.
  (row25 "path25/pathname-match-real-multi-star" 60
    (+ (if (pathname-match-p pn-ms-src pn-ms-pat) 1 3)
       (if (pathname-match-p pn-ms-src2 pn-ms-pat2) 5 0)))

  ;; 89. [BUG] translate-pathname with :directory nil in to-wildcard
  (row25 "path25/translate-pathname-nil-dir-bug" 10000
    (let ((out (translate-pathname pn-td-src pn-td-from pn-td-to)))
      (+ (length (pathname-directory out))
         (length (pathname-name out))
         (length (pathname-type out)))))

  ;; 90. [BUG] file-namestring drops logical pathname version
  (row25 "path25/file-namestring-logical-version-bug" 15000
    (+ (length (file-namestring pn-fn1))
       (length (file-namestring pn-fn2))
       (length (file-namestring pn-fn3))))

  ;; 91. [BUG] translate-pathname physical -> logical leaves lowercase components
  (row25 "path25/translate-pathname-phys-to-logical-case-bug" 10000
    (let ((out (translate-pathname pn-pl-src pn-pl-from pn-pl-to)))
      (+ (if (string= (pathname-name out) "MODULE") 100 1)
         (if (equal (pathname-directory out) '(:absolute "OUT" "CORE")) 20 0)
         (if (string= (pathname-type out) "LISP") 4 0)))))

;;; ============================================================================
;;; 7. CLOS25 / TYPE25 / COND25 / LOOP25 — CLOS, Types, Conditions & Loop (16 rows)
;;; ============================================================================

(defclass r25-ce-a () ((v :initarg :v :reader r25-ce-v)))
(defclass r25-ce-b (r25-ce-a) ())
(defclass r25-ce-c (r25-ce-b) ())
(defvar *r25-ce-alt* (make-instance 'r25-ce-c :v 7))
(defvar *r25-ce-b* (make-instance 'r25-ce-b :v 5))
(defgeneric r25-gf-ce (x y))
(defmethod r25-gf-ce ((x r25-ce-a) (y integer)) (+ (r25-ce-v x) y))
(defmethod r25-gf-ce ((x r25-ce-b) (y integer)) (+ (call-next-method *r25-ce-alt* (+ y 1)) 2))
(defmethod r25-gf-ce ((x (eql :special)) (y integer)) (* y 10))
(defun r25-bench-cnm-eql (b)
  (let ((s 0))
    (dotimes (i 250000 s)
      (setq s (logand #xFFFFFF (+ s (r25-gf-ce b i)))))))

(defclass r25-e3-a () ((v :initarg :v :reader r25-e3-v)))
(defclass r25-e3-b () ((v :initarg :v :reader r25-e3-v)))
(defgeneric r25-gf-e3 (x y z))
(defmethod r25-gf-e3 ((x r25-e3-a) (y r25-e3-a) (z (eql :add))) (+ (r25-e3-v x) (r25-e3-v y)))
(defmethod r25-gf-e3 ((x r25-e3-a) (y r25-e3-b) (z (eql :add))) (+ (r25-e3-v x) (* 2 (r25-e3-v y))))
(defmethod r25-gf-e3 ((x r25-e3-b) (y r25-e3-a) (z (eql :sub))) (- (r25-e3-v x) (r25-e3-v y)))
(defmethod r25-gf-e3 ((x r25-e3-a) (y r25-e3-a) (z t)) (+ (r25-e3-v x) (r25-e3-v y) 1))
(defmethod r25-gf-e3 ((x r25-e3-b) (y r25-e3-b) (z t)) (+ (r25-e3-v x) (r25-e3-v y) 2))
(defvar *r25-e3a* (make-instance 'r25-e3-a :v 11))
(defvar *r25-e3b* (make-instance 'r25-e3-b :v 17))
(defun r25-bench-e3-funcall (fn a b)
  (let ((s 0))
    (dotimes (i 120000 s)
      (setq s (logand #xFFFFFF (+ s (funcall fn a b :add) (funcall fn b a :sub) (funcall fn a a :other)))))))

(defclass r25-nkw ()
  ((a :initarg a) (b :initarg b) (c :initarg c) (d :initarg d)))
(defun r25-bench-nkw ()
  (let ((s 0))
    (dotimes (i 250000 s)
      (let ((o (make-instance 'r25-nkw 'a i 'b 2 'c 3 'd 4)))
        (setq s (logand #xFFFFFF (+ s (slot-value o 'a) (slot-value o 'd))))))))

(defgeneric r25-gf-eql4 (x))
(defmethod r25-gf-eql4 ((x (eql 10))) 101)
(defmethod r25-gf-eql4 ((x (eql 20))) 202)
(defmethod r25-gf-eql4 ((x (eql 30))) 303)
(defmethod r25-gf-eql4 ((x (eql 40))) 404)
(defmethod r25-gf-eql4 ((x (eql #\a))) 505)
(defmethod r25-gf-eql4 ((x (eql #\b))) 606)
(defmethod r25-gf-eql4 ((x (eql #\c))) 707)
(defmethod r25-gf-eql4 ((x (eql #\d))) 808)
(defmethod r25-gf-eql4 ((x integer)) (+ x 1))
(defmethod r25-gf-eql4 ((x character)) (char-code x))
(defvar *r25-eql4-vec* (vector 10 20 30 40 #\a #\b #\c #\d))
(defun r25-bench-eql4 (vec)
  (let ((s 0))
    (dotimes (i 400000 s)
      (setq s (logand #xFFFFFF (+ s (r25-gf-eql4 (svref vec (logand i 7)))))))))

(defclass r25-2t-root () ((v :initarg :v :reader r25-2t-v)))
(defclass r25-2t-0 (r25-2t-root) ()) (defclass r25-2t-1 (r25-2t-root) ())
(defclass r25-2t-2 (r25-2t-root) ()) (defclass r25-2t-3 (r25-2t-root) ())
(defclass r25-2t-4 (r25-2t-root) ()) (defclass r25-2t-5 (r25-2t-root) ())
(defclass r25-2t-6 (r25-2t-root) ()) (defclass r25-2t-7 (r25-2t-root) ())
(defclass r25-2t-8 (r25-2t-root) ()) (defclass r25-2t-9 (r25-2t-root) ())
(defclass r25-2t-10 (r25-2t-root) ()) (defclass r25-2t-11 (r25-2t-root) ())
(defclass r25-2t-12 (r25-2t-root) ()) (defclass r25-2t-13 (r25-2t-root) ())
(defclass r25-2t-14 (r25-2t-root) ()) (defclass r25-2t-15 (r25-2t-root) ())
(defvar *r25-2t-objs*
  (vector (make-instance 'r25-2t-0 :v 1) (make-instance 'r25-2t-1 :v 2)
          (make-instance 'r25-2t-2 :v 3) (make-instance 'r25-2t-3 :v 4)
          (make-instance 'r25-2t-4 :v 5) (make-instance 'r25-2t-5 :v 6)
          (make-instance 'r25-2t-6 :v 7) (make-instance 'r25-2t-7 :v 8)
          (make-instance 'r25-2t-8 :v 9) (make-instance 'r25-2t-9 :v 10)
          (make-instance 'r25-2t-10 :v 11) (make-instance 'r25-2t-11 :v 12)
          (make-instance 'r25-2t-12 :v 13) (make-instance 'r25-2t-13 :v 14)
          (make-instance 'r25-2t-14 :v 15) (make-instance 'r25-2t-15 :v 16)))
(defgeneric r25-gf-2t (x y))
(defmethod r25-gf-2t ((x r25-2t-root) (y r25-2t-root)) (+ (r25-2t-v x) (* 3 (r25-2t-v y))))
(defmethod r25-gf-2t ((x r25-2t-0) (y r25-2t-root)) (+ (* 2 (r25-2t-v x)) (r25-2t-v y)))
(defmethod r25-gf-2t ((x r25-2t-1) (y r25-2t-root)) (+ (* 2 (r25-2t-v x)) (r25-2t-v y)))
(defmethod r25-gf-2t ((x r25-2t-2) (y r25-2t-root)) (+ (* 2 (r25-2t-v x)) (r25-2t-v y)))
(defmethod r25-gf-2t ((x r25-2t-3) (y r25-2t-root)) (+ (* 2 (r25-2t-v x)) (r25-2t-v y)))
(defmethod r25-gf-2t ((x r25-2t-root) (y r25-2t-0)) (+ (r25-2t-v x) (* 5 (r25-2t-v y))))
(defmethod r25-gf-2t ((x r25-2t-root) (y r25-2t-1)) (+ (r25-2t-v x) (* 5 (r25-2t-v y))))
(defmethod r25-gf-2t ((x r25-2t-root) (y r25-2t-2)) (+ (r25-2t-v x) (* 5 (r25-2t-v y))))
(defmethod r25-gf-2t ((x r25-2t-root) (y r25-2t-3)) (+ (r25-2t-v x) (* 5 (r25-2t-v y))))
(defun r25-bench-2arg-256 (objs)
  (let ((s 0))
    (dotimes (rep 600 s)
      (declare (ignore rep))
      (dotimes (i 16)
        (let ((x (svref objs i)))
          (dotimes (j 16)
            (setq s (logand #xFFFFFF (+ s (r25-gf-2t x (svref objs j)))))))))))

(defclass r25-ei () ((v :initarg :v :reader r25-ei-v)))
(defvar *r25-ei1* (make-instance 'r25-ei :v 11))
(defvar *r25-ei2* (make-instance 'r25-ei :v 22))
(defvar *r25-ei3* (make-instance 'r25-ei :v 33))
(defgeneric r25-gf-ei (x y))
(defmethod r25-gf-ei ((x r25-ei) (y r25-ei)) (+ (r25-ei-v x) (r25-ei-v y)))
(defmethod r25-gf-ei ((x (eql *r25-ei1*)) (y r25-ei)) (+ (* 3 (r25-ei-v x)) (r25-ei-v y)))
(defmethod r25-gf-ei ((x r25-ei) (y (eql *r25-ei2*))) (+ (r25-ei-v x) (* 5 (r25-ei-v y))))
(defmethod r25-gf-ei ((x (eql *r25-ei1*)) (y (eql *r25-ei2*))) 999)
(defun r25-bench-ei-funcall (fn a b c)
  (let ((s 0))
    (dotimes (i 120000 s)
      (setq s (logand #xFFFFFF (+ s (funcall fn a b) (funcall fn a c) (funcall fn c b) (funcall fn c c)))))))

(defclass r25-aok-base () ((v :initarg :v :reader r25-aok-v)))
(defclass r25-aok-sub1 (r25-aok-base) ())
(defclass r25-aok-sub2 (r25-aok-base) ())
(defgeneric r25-gf-aok (x &key a b &allow-other-keys))
(defmethod r25-gf-aok :before ((x r25-aok-base) &key (a 0) &allow-other-keys)
  (declare (ignore x a)) nil)
(defmethod r25-gf-aok ((x r25-aok-base) &key (a 1) (b 2) &allow-other-keys)
  (+ (r25-aok-v x) a b))
(defmethod r25-gf-aok ((x r25-aok-sub1) &key (a 1) (b 2) &allow-other-keys)
  (declare (ignore b)) (+ (call-next-method) a))
(defmethod r25-gf-aok :after ((x r25-aok-base) &key (b 0) &allow-other-keys)
  (declare (ignore x b)) nil)
(defvar *r25-aok1* (make-instance 'r25-aok-sub1 :v 10))
(defvar *r25-aok2* (make-instance 'r25-aok-sub2 :v 20))
(defun r25-bench-aok (fn o1 o2)
  (let ((s 0))
    (dotimes (i 120000 s)
      (setq s (logand #xFFFFFF (+ s (funcall fn (if (evenp i) o1 o2) :a 3 :b 5 :extra 7)))))))

(defgeneric r25-gf-tp (x))
(defmethod r25-gf-tp ((x integer)) x)
(defvar *r25-meta-objs*
  (vector #'r25-gf-tp (find-class 'standard-object)
          (first (compute-applicable-methods #'r25-gf-tp (list 1))) 42))
(defun r25-bench-typep-meta (objs)
  (let ((s 0))
    (dotimes (i 250000 s)
      (let ((o (svref objs (logand i 3))))
        (when (typep o 'generic-function) (incf s 1))
        (when (typep o 'class) (incf s 2))
        (when (typep o 'method) (incf s 4))
        (when (typep o 'standard-generic-function) (incf s 8))
        (setq s (logand #xFFFFFF s))))))

(defclass r25-st-root () ())
(defclass r25-st-a (r25-st-root) ())
(defclass r25-st-b (r25-st-root) ())
(defclass r25-st-c () ())
(defvar *r25-st-root* (find-class 'r25-st-root))
(defvar *r25-st-a* (find-class 'r25-st-a))
(defvar *r25-st-b* (find-class 'r25-st-b))
(defvar *r25-st-c* (find-class 'r25-st-c))
(defun r25-bench-subtypep-dyn (root a b c)
  (let ((s 0))
    (dotimes (i 12000 s)
      (let ((k (mod i 200)))
        (when (subtypep (list 'or a b) root) (incf s 1))
        (when (subtypep (list 'or a c) root) (incf s 2))
        (when (subtypep (list 'integer k (+ k 5))
                        (list 'or (list 'integer k (+ k 2))
                              (list 'integer (+ k 3) (+ k 5))))
          (incf s 4))
        (setq s (logand #xFFFFFF s))))))

(defvar *r25-big* (+ most-positive-fixnum 1000))
(defun r25-bench-type-of (big)
  (let ((s 0))
    (dotimes (i 500000 s)
      (let ((t1 (type-of (+ i 2)))
            (t2 (type-of big))
            (t3 (type-of #\A)))
        (when (consp t1) (incf s 1))
        (when (consp t2) (incf s 2))
        (when (symbolp t3) (incf s 4))
        (setq s (logand #xFFFFFF s))))))

(deftype r25-df () 'double-float)
(deftype r25-sf () 'single-float)
(defvar *r25-franges*
  (vector '(double-float 0.0d0 100.0d0)
          '(single-float 0.0f0 100.0f0)
          '(double-float (0.0d0) (100.0d0))
          '(single-float (0.0f0) (100.0f0))))
(defun r25-bench-coerce-dt-frange (specs)
  (let ((s 0))
    (dotimes (i 120000 s)
      (let* ((d (coerce (mod i 90) 'r25-df))
             (f (coerce (mod i 90) 'r25-sf))
             (sp1 (svref specs (logand i 3)))
             (sp2 (svref specs (logand (+ i 1) 3))))
        (when (typep d sp1) (incf s 1))
        (when (typep f sp2) (incf s 2))
        (setq s (logand #xFFFFFF (+ s (truncate d))))))))

(defun r25-bench-coerce-class-obj-bug ()
  (let ((c-flt (find-class 'float))
        (c-cpx (find-class 'complex))
        (c-chr (find-class 'character))
        (c-fn  (find-class 'function))
        (s 0))
    (dotimes (i 10000 s)
      (let ((a (coerce (mod i 100) c-flt))
            (b (coerce (float (mod i 50) 1.0f0) c-cpx))
            (ch (coerce "A" c-chr))
            (fn (coerce 'car c-fn)))
        (setq s (logand #xFFFFFF (+ s (truncate a) (truncate (realpart b))
                                    (char-code ch) (funcall fn '(7 . 0)))))))))

(defun r25-user-decline (c) (declare (ignore c)) nil)
(defun r25-bench-hbind-user-lam ()
  (let ((s 0))
    (dotimes (i 800000 s)
      (handler-bind ((error (lambda (c) (r25-user-decline c)))
                     (warning (lambda (c) (r25-user-decline c))))
        (setq s (logand #xFFFFFF (+ s i)))))))

(define-condition r25-hc-a (error) ((v :initarg :v :reader r25-hc-v)))
(define-condition r25-hc-b (error) ((v :initarg :v :reader r25-hc-v)))
(define-condition r25-hc-c (error) ((v :initarg :v :reader r25-hc-v)))
(define-condition r25-hc-d (error) ((v :initarg :v :reader r25-hc-v)))
(defun r25-bench-hc-4clause ()
  (let ((s 0)
        (c1 (make-condition 'r25-hc-c :v 3))
        (c2 (make-condition 'r25-hc-d :v 7)))
    (dotimes (i 120000 s)
      (let ((r (handler-case
                   (error (if (evenp i) c1 c2))
                 (r25-hc-a (e) (r25-hc-v e))
                 (r25-hc-b (e) (* 2 (r25-hc-v e)))
                 (r25-hc-c (e) (* 3 (r25-hc-v e)))
                 (r25-hc-d (e) (* 4 (r25-hc-v e))))))
        (setq s (logand #xFFFFFF (+ s r)))))))

(defvar *r25-pair-ht*
  (let ((ht (make-hash-table :test 'eql :size 512)))
    (dotimes (i 400 ht)
      (setf (gethash i ht) (cons (float i 1.0d0) (float (+ i 1) 1.0d0))))))
(defun r25-bench-loop-ht-destr-f64 (ht)
  (let ((tot 0.0d0))
    (declare (type double-float tot))
    (dotimes (rep 3000 (logand #xFFFFFF (truncate tot)))
      (declare (ignore rep))
      (incf tot
            (loop for (a . b) of-type (double-float . double-float) being the hash-values of ht
                  sum (+ (* a 1.5d0) (* b 0.5d0)) of-type double-float)))))

(defvar *r25-df-list* (loop for i below 2000 collect (float i 1.0d0)))
(defun r25-bench-loop-on-with-f64 (lst)
  (let ((tot 0.0d0))
    (declare (type double-float tot))
    (dotimes (rep 2500 (logand #xFFFFFF (truncate tot)))
      (declare (ignore rep))
      (incf tot
            (loop with (k1 k2) of-type (double-float double-float) = '(1.5d0 0.25d0)
                  for (a b) of-type (double-float double-float) on lst by #'cddr
                  sum (+ (* a k1) (* b k2)) of-type double-float)))))

(let ()
  ;; 92.
  (defbench "clos25/gf-cnm-diff-inst-eql-2arg" (r25-bench-cnm-eql *r25-ce-b*))
  ;; 93.
  (defbench "clos25/gf-3arg-eql-funcall-slow-dispatch" (r25-bench-e3-funcall #'r25-gf-e3 *r25-e3a* *r25-e3b*))
  ;; 94.
  (defbench "clos25/make-instance-nonkw-initargs" (r25-bench-nkw))
  ;; 95.
  (defbench "clos25/gf-1arg-eql-gt3-fixnum-char-hits" (r25-bench-eql4 *r25-eql4-vec*))
  ;; 96.
  (defbench "clos25/gf-2arg-256pair-site-thrash" (r25-bench-2arg-256 *r25-2t-objs*))
  ;; 97.
  (defbench "clos25/gf-2arg-eql-instance-funcall" (r25-bench-ei-funcall #'r25-gf-ei *r25-ei1* *r25-ei2* *r25-ei3*))
  ;; 98.
  (defbench "clos25/gf-aok-std-before-after-key" (r25-bench-aok #'r25-gf-aok *r25-aok1* *r25-aok2*))
  ;; 99.
  (defbench "type25/typep-const-metaobject-classes" (r25-bench-typep-meta *r25-meta-objs*))
  ;; 100.
  (defbench "type25/subtypep-dyn-class-objs-and-or-int"
    (r25-bench-subtypep-dyn *r25-st-root* *r25-st-a* *r25-st-b* *r25-st-c*))
  ;; 101.
  (defbench "type25/type-of-fixnum-bignum-char" (r25-bench-type-of *r25-big*))
  ;; 102.
  (defbench "type25/coerce-deftype-float-and-dyn-frange" (r25-bench-coerce-dt-frange *r25-franges*))
  ;; 103. [BUG] coerce with class objects (float/complex/character/function)
  (defbench "type25/coerce-class-object-float-char-fn-bug" (r25-bench-coerce-class-obj-bug))
  ;; 104.
  (defbench "cond25/handler-bind-non-cl-fn-lambda-hot-nosig" (r25-bench-hbind-user-lam))
  ;; 105.
  (defbench "cond25/handler-case-4clause-signal-catch" (r25-bench-hc-4clause))
  ;; 106.
  (defbench "loop25/being-hash-values-destr-of-type-f64" (r25-bench-loop-ht-destr-f64 *r25-pair-ht*))
  ;; 107.
  (defbench "loop25/for-on-typed-destr-and-with-typed-destr-f64" (r25-bench-loop-on-with-f64 *r25-df-list*)))

;;; ============================================================================
;;; 8. FMT25 / PR25 / RD25 / IO25 / EVAL25 — Format, Printer, Reader, Streams & Eval (16 rows)
;;; ============================================================================

(defun r25-fmt-hex (stream arg colon at &rest params)
  (declare (ignore params))
  (when at (write-char #\+ stream))
  (when colon (write-string "0x" stream))
  (write arg :stream stream :base 16 :radix nil :escape nil))

(defvar *r25-syn-out* nil)
(defvar *r25-bin-syn* nil)

(defparameter *e25-alist*
  (loop for i below 4000 collect (cons i (logand (* i 7) 255))))

(defparameter *e25-ht*
  (let ((ht (make-hash-table :test 'eql :size 2500)))
    (dotimes (i 2000 ht)
      (setf (gethash i ht) (logand (+ (* i 13) 5) 255)))))

(let* ((fmtr-num (formatter "~:D ~@X ~@B ~16,6,'0:R"))
       (dyn-slash (concatenate 'string "~/r25-fmt-hex/ " "~:@/cl-user::r25-fmt-hex/"))
       (fp-buf (make-array 64 :element-type 'character :fill-pointer 0 :adjustable t))
       (a2 (make-array '(2 3) :initial-contents '((1 2 3) (4 5 6))))
       (a0 (make-array nil :initial-element 42))
       (shared (list 1 2 3))
       (fpv1 (make-array 8 :fill-pointer 1
                           :initial-contents (list shared shared shared shared
                                                   shared shared shared shared)))
       (fpv2 (make-array 8 :fill-pointer 2
                           :initial-contents (list shared shared shared nil nil nil nil nil)))
       (fpv-self (make-array 4 :fill-pointer 1 :initial-element nil))
       (pstr "alpha-beta-gamma-0123456789")
       (esym1 (intern "foo bar baz"))
       (esym2 (intern "a\\b|c d"))
       (psym 'alpha-beta-gamma-delta)
       (cpx (complex 1.5f0 2.5f0))
       (tmp-pr-path "/tmp/col-r25-pr-sym.txt")
       (fd-rd-path "/tmp/col-r25-rd-sharp.lisp")
       (rd-payload
         (with-output-to-string (st)
           (write-char #\( st)
           (dotimes (i 80)
             (write-string "#| outer comment block #| nested comment block |# trailing text |# " st)
             (write-string "#'car #'cdr #'cons #'list #'append " st))
           (write-char #\) st)))
       (base-str (with-output-to-string (st)
                   (write-string "PADDING0123456789 " st)
                   (dotimes (i 24)
                     (format st "~D -~D ~D/7 ~,2F \"tok~D\" " (+ 100 i) (+ 50 i) (+ 1 i) (+ 1.25f0 (* i 0.5f0)) i))))
       (disp-str (make-array (- (length base-str) 18) :element-type 'character
                             :displaced-to base-str :displaced-index-offset 18))
       (adj-str (let ((a (make-array (length disp-str) :element-type 'character
                                     :fill-pointer 0 :adjustable t)))
                  (dotimes (i (length disp-str) a) (vector-push-extend (char disp-str i) a))))
       (vec-input
         (with-output-to-string (st)
           (write-char #\( st)
           (dotimes (i 96)
             (format st "#(alpha beta gamma ~D #:u~D) " i i))
           (write-char #\) st)))
       (p16 "/tmp/col-r25-wb16.bin")
       (p32 "/tmp/col-r25-wb32.bin")
       (seek-path "/tmp/col-r25-io-seek.bin")
       (echo-path "/tmp/col-r25-echo-fd.txt")
       (echo-data (with-output-to-string (st)
                    (dotimes (i 250)
                      (write-string "   key:val   alpha:beta
" st))))
       (cl-path "/tmp/col-r25-charlist.txt")
       (char-src (loop for i below 512 collect (code-char (+ 65 (mod i 26)))))
       (char-dst (make-list 512 :initial-element #\Space)))

  (setf (aref fpv-self 0) shared
        (aref fpv-self 2) fpv-self)

  ;; 108.
  (row25 "fmt25/format-comma-sign-radix-formatter-fallback" 300
    (let ((out (with-output-to-string (st)
                 (dotimes (i 16)
                   (let ((n (+ 100000 (* s 97) i)))
                     (funcall fmtr-num st n (+ #x1a20 i s) (+ 42 i) (+ #x1a2b s i))
                     (format st " | ~:D ~@X ~16,6,'0:R~%" n (+ #x2b0 i) (+ #x1000 s i)))))))
      (sdigest25 out)))

  ;; 109.
  (row25 "fmt25/format-slash-fn-no-pkg-and-dynamic-uncached" 300
    (let ((out (with-output-to-string (st)
                 (dotimes (i 16)
                   (let ((n (+ 100 s i)))
                     (format st "~/r25-fmt-hex/ ~:/r25-fmt-hex/ " n (+ n 7))
                     (format st dyn-slash n (+ n 13)))))))
      (sdigest25 out)))

  ;; 110.
  (row25 "fmt25/format-dollar-sfloat-ratio-and-fp-string-dest" 250
    (let ((acc 0))
      (dotimes (i 16 acc)
        (let* ((sf (+ 12.5f0 (* (logand (+ s i) 7) 0.25f0)))
               (rat (+ 13/4 (/ (logand (+ s i) 3) 4)))
               (fx (+ 7 s i))
               (s1 (format nil "~2,1,8$ ~2,1,8@$ ~2,1,6:$" sf rat (- fx))))
          (setf (fill-pointer fp-buf) 0)
          (format fp-buf "~X ~S ~,2F ~:[no~;yes~]" (+ #x100 s i) 'ok (float sf 1.0d0) (evenp i))
          (setq acc (logand #xffffff (+ acc (sdigest25 s1) (sdigest25 fp-buf))))))))

  ;; 111. *print-level* under *print-pretty* nil for nested vectors and lists
  (row25 "pr25/print-level-2d-0d-array-pretty-bug" 300
    (let ((*print-pretty* nil)
          (v1 #(1 2 3))
          (l1 '((1 2 3) (4 5 6)))
          (acc 0))
      (dotimes (i 12 acc)
        (let* ((s1 (let ((*print-level* 0)) (write-to-string v1)))
               (s2 (let ((*print-level* 1)) (write-to-string (list v1))))
               (s3 (let ((*print-level* 0)) (write-to-string l1)))
               (s4 (let ((*print-level* 1)) (write-to-string l1))))
          (setq acc (logand #xffffff (+ acc s (sdigest25 s1) (sdigest25 s2)
                                        (sdigest25 s3) (sdigest25 s4))))))))

  ;; 112. *print-circle* on fill-pointer vectors (verify active-only roundtrip & shared refs)
  (row25 "pr25/print-circle-fill-pointer-vector-bug" 400
    (let ((*print-circle* t) (*print-pretty* nil) (acc 0))
      (dotimes (i 8 acc)
        (let* ((s1 (write-to-string fpv1))
               (s2 (write-to-string fpv2))
               (s3 (write-to-string fpv-self))
               (ok1 (if (equalp (read-from-string s1) fpv1) 1 0))
               (ok3 (if (equalp (read-from-string s3) fpv-self) 2 0)))
          (setq acc (logand #xffffff (+ acc s ok1 ok3 (sdigest25 s2))))))))

  ;; 113.
  (row25 "pr25/princ-to-string-str-char-cpx-float-and-escaped-sym-fd" 60
    (unwind-protect
         (let ((acc 0) (*print-pretty* nil))
           (dotimes (i 40)
             (let ((s1 (princ-to-string pstr))
                   (s2 (princ-to-string (code-char (+ 65 (logand (+ s i) 25)))))
                   (s3 (prin1-to-string cpx)))
               (setq acc (logand #xffffff (+ acc (sdigest25 s1) (sdigest25 s2) (sdigest25 s3))))))
           (with-open-file (out tmp-pr-path :direction :output :if-exists :supersede)
             (let ((*print-case* :downcase))
               (dotimes (i 120)
                 (prin1 psym out) (write-char #\Space out)
                 (prin1 esym1 out) (write-char #\Space out)
                 (prin1 esym2 out) (terpri out))))
           (with-open-file (in tmp-pr-path :direction :input)
             (let ((line (read-line in nil "")))
               (logand #xffffff (+ acc (sdigest25 line))))))
      (ignore-errors (delete-file tmp-pr-path))))

  ;; 114.
  (row25 "rd25/read-sharp-quote-and-nested-block-comments-fd" 25
    (unwind-protect
         (progn
           (with-open-file (out fd-rd-path :direction :output :if-exists :supersede)
             (write-string rd-payload out))
           (let ((acc s))
             (dotimes (r 4 acc)
               (with-open-file (in fd-rd-path :direction :input)
                 (let ((lst (read in)))
                   (setq acc (logand #xffffff (+ acc (length lst)
                                                 (length (symbol-name (second (first lst))))
                                                 (length (symbol-name (second (car (last lst)))))))))))))
      (ignore-errors (delete-file fd-rd-path))))

  ;; 115.
  (row25 "rd25/read-from-string-displaced-and-adjustable-strings" 40
    (let ((acc s))
      (dolist (src (list disp-str adj-str) acc)
        (let ((pos 0) (len (length src)))
          (loop while (< pos len) do
            (multiple-value-bind (val next) (read-from-string src nil :eof :start pos)
              (when (eq val :eof) (return))
              (setq pos next)
              (setq acc (logand #xffffff
                                (+ acc (cond ((integerp val) (abs val))
                                             ((rationalp val) (+ (numerator val) (denominator val)))
                                             ((floatp val) (truncate (* val 4.0f0)))
                                             ((stringp val) (length val))
                                             (t 1)))))))))))

  ;; 116.
  (row25 "rd25/read-dense-sharp-vectors-token-buf-churn" 60
    (with-input-from-string (in vec-input)
      (let ((lst (read in)) (acc s))
        (dolist (v lst (logand #xffffff acc))
          (setq acc (+ acc (length v) (svref v 3) (length (symbol-name (svref v 4)))))))))

  ;; 117.
  (row25 "io25/streams-fd-binary-write-byte-via-synonym-and-twoway" 20
    (unwind-protect
         (let ((acc 0))
           (with-open-file (raw p16 :direction :output :if-exists :supersede
                                    :element-type '(unsigned-byte 16))
             (let* ((*r25-bin-syn* raw)
                    (syn (make-synonym-stream '*r25-bin-syn*)))
               (dotimes (i 2048)
                 (write-byte (logand (+ (* i 17) s) #xffff) syn))))
           (with-open-file (in p16 :direction :input :element-type '(unsigned-byte 16))
             (dotimes (i 2048)
               (setq acc (logand #xffffff (+ acc (read-byte in))))))
           (with-open-file (raw p32 :direction :io :if-exists :supersede
                                    :if-does-not-exist :create :element-type '(signed-byte 32))
             (let ((tw (make-two-way-stream raw raw)))
               (dotimes (i 1024)
                 (write-byte (- (* i 31) 10000 s) tw))
               (file-position raw 0)
               (dotimes (i 1024)
                 (setq acc (logand #xffffff (+ acc (logand (read-byte tw) #xffff)))))))
           acc)
      (ignore-errors (delete-file p16))
      (ignore-errors (delete-file p32))))

  ;; 118.
  (row25 "io25/streams-fd-direction-io-in-buffer-seek-thrash" 12
    (unwind-protect
         (progn
           (with-open-file (out seek-path :direction :output :if-exists :supersede
                                          :element-type '(unsigned-byte 8))
             (dotimes (i 4096)
               (write-byte (logand (+ (* i 13) s) 255) out)))
           (with-open-file (io seek-path :direction :io :if-exists :overwrite
                                         :element-type '(unsigned-byte 8))
             (let ((acc 0))
               (dotimes (i 1200 acc)
                 (let ((off (logand (* (+ i s) 37) 4095)))
                   (file-position io off)
                   (let ((p (file-position io))
                         (b (read-byte io)))
                     (setq acc (logand #xffffff (+ acc p b)))))))))
      (ignore-errors (delete-file seek-path))))

  ;; 119.
  (row25 "io25/streams-echo-fd-peek-read-unread-char" 20
    (unwind-protect
         (progn
           (with-open-file (out echo-path :direction :output :if-exists :supersede)
             (write-string echo-data out))
           (let ((sink (make-string-output-stream)) (acc s))
             (with-open-file (raw echo-path :direction :input)
               (let ((ec (make-echo-stream raw sink)))
                 (dotimes (i 250)
                   (let ((c1 (peek-char t ec nil nil)))
                     (unless c1 (return))
                     (setq acc (logand #xffffff (+ acc (char-code c1)))))
                   (let ((c2 (peek-char #\: ec nil nil)))
                     (unless c2 (return))
                     (let ((rc (read-char ec)))
                       (unread-char rc ec)
                       (setq acc (logand #xffffff (+ acc (char-code (read-char ec)))))))
                   (peek-char #\Newline ec nil nil)
                   (read-char ec nil nil))))
             (logand #xffffff (+ acc (sdigest25 (get-output-stream-string sink))))))
      (ignore-errors (delete-file echo-path))))

  ;; 120.
  (row25 "io25/streams-const-write-char-wide-synonym-and-fd-char-list-seq" 30
    (unwind-protect
         (let* ((sos (make-string-output-stream))
                (*r25-syn-out* sos)
                (syn (make-synonym-stream '*r25-syn-out*))
                (acc 0))
           (write-char (code-char #x03b1) sos)
           (dotimes (i 1024)
             (write-char #\a syn)
             (write-char #\b sos))
           (setq acc (sdigest25 (get-output-stream-string sos)))
           (with-open-file (out cl-path :direction :output :if-exists :supersede)
             (write-sequence char-src out))
           (with-open-file (in cl-path :direction :input)
             (let ((n (read-sequence char-dst in)))
               (logand #xffffff (+ acc s n (char-code (first char-dst))
                                   (char-code (nth 511 char-dst)))))))
      (ignore-errors (delete-file cl-path))))

  ;; 121.
  (row25 "eval25/eval-hot-loop-destructuring-in-and-hash-keys-no-tierup" 3
    (let ((r1 (eval `(loop for (k . v) in *e25-alist*
                           when (oddp k)
                           sum (logand (+ k v ,s) 255))))
          (r2 (eval `(loop for k being the hash-keys of *e25-ht* using (hash-value v)
                           when (evenp k)
                           sum (logand (+ k v ,s) 255)))))
      (logand #xffffff (+ r1 r2))))

  ;; 122.
  (row25 "eval25/eval-hot-loop-with-string-literal-env-cache-miss" 25
    (eval `(let ((acc ,s))
             (dotimes (i 2400 acc)
               (setq acc (logand #xffffff
                                 (+ acc (char-code (schar "0123456789abcdef" (logand i 15))))))))))

  ;; 123.
  (row25 "eval25/compile-lambdas-cond-when-and-or-setq-no-template-reuse" 25
    (let* ((a (+ 3 (logand s 7)))
           (b (+ 11 (logand s 15)))
           (c (+ 25 (logand s 7)))
           (fn (compile nil `(lambda (x)
                               (let ((y 0))
                                 (cond
                                   ((< x ,a) (setq y (+ x ,b)))
                                   ((and (>= x ,a) (< x ,c))
                                    (when (oddp x)
                                      (setq y (or (and (> x ,a) (* x 3)) ,b))))
                                   (t (setq y (- x ,c))))
                                 y))))
           (acc 0))
      (dotimes (i 32 (logand #xffffff acc))
        (setq acc (+ acc (funcall fn i)))))))

(dolist (b (nreverse *adv-benches*))
  (adv-run (car b) (cdr b)))
