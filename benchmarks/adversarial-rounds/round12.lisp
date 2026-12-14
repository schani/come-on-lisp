;;;; Adversarial micro-benchmarks, round 12: COL, SBCL and compiled CLISP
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

(defun adv12-tmp (file)
  (let ((impl (string-upcase (lisp-implementation-type))))
    (format nil "/tmp/adv12-~A-~A"
            (cond ((search "SBCL" impl) "sbcl") ((search "CLISP" impl) "clisp") (t "col"))
            file)))

(defmacro repeat12 (n form)
  (let ((r (gensym)))
    `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))

(defmacro row12 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat12 ,repetitions
         (let ((s (logand k 63)))
           (declare (ignorable s))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun bstr12 (s)
  (make-array (length s) :element-type 'base-char :initial-contents s))

(defun fold12 (n)
  (let* ((a (abs n)) (len (integer-length a)))
    (logand #xffffff (+ (if (minusp n) 1 0) (* 3 len)
                        (ldb (byte 16 0) a)
                        (ldb (byte 16 (max 0 (- len 16))) a)))))

(defun fdigest12 (x)
  (let ((d (float x 1d0)))
    (if (zerop d)
        0
        (multiple-value-bind (m e sign) (integer-decode-float d)
          (logand #xffffff (+ (if (minusp sign) 1 0)
                              (* 7 (logand #xfff (+ e 2048)))
                              (ash m -40)))))))

(defun sdigest12 (s)
  (let ((h (length s)))
    (dotimes (i (min 64 (length s)) (logand #xffffff h))
      (setf h (logand #xffffff (+ (* 31 h) (char-code (char s i))))))))

;;; ============================================================================
;;; 1. Compiler, Types, Control Flow, Regalloc & Codegen (comp12/) — 13 rows
;;; ============================================================================

(defparameter *cp12-u64-a*
  (let ((v (make-array 256 :element-type '(unsigned-byte 64))))
    (dotimes (i 256 v)
      (setf (aref v i) (logand #xffffffffffffffff (+ #x6123456789abcdef (* i #x0203040506070809)))))))
(defparameter *cp12-u64-b*
  (let ((v (make-array 256 :element-type '(unsigned-byte 64))))
    (dotimes (i 256 v)
      (setf (aref v i) (logand #xffffffffffffffff (+ #xa2468ace13579bdf (* i #x0105090d1115191d)))))))
(defparameter *cp12-s64*
  (let ((v (make-array 256 :element-type '(signed-byte 64))))
    (dotimes (i 256 v)
      (let ((mag (+ #x5123456789abcde0 (* i #x1020304))))
        (setf (aref v i) (if (evenp i) mag (- mag)))))))
(defparameter *cp12-f32-a*
  (let ((v (make-array 256 :element-type 'single-float)))
    (dotimes (i 256 v)
      (setf (aref v i) (if (zerop (logand i 15))
                           (if (evenp (ash i -4)) 0.0f0 (- 0.0f0))
                           (float (- (* 0.375f0 i) 48.125f0) 1f0))))))
(defparameter *cp12-f32-b*
  (let ((v (make-array 256 :element-type 'single-float)))
    (dotimes (i 256 v)
      (setf (aref v i) (if (zerop (logand i 15))
                           0.0f0
                           (float (- (* 0.375f0 i) 48.125f0 (if (zerop (logand i 3)) 0.0f0 0.5f0)) 1f0))))))
(defparameter *cp12-f64-a*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v)
      (setf (aref v i) (if (zerop (logand i 15))
                           (if (evenp (ash i -4)) 0.0d0 (- 0.0d0))
                           (- (* 0.4375d0 i) 51.3125d0))))))
(defparameter *cp12-f64-b*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v)
      (setf (aref v i) (if (zerop (logand i 15))
                           0.0d0
                           (- (* 0.4375d0 i) 51.3125d0 (if (zerop (logand i 3)) 0.0d0 0.25d0)))))))

(defstruct cp12-pt (x 0 :type fixnum) (y 0 :type fixnum))
(defstruct cp12-node (val 0 :type fixnum) (tag :a))

(defparameter *cp12-tc-mixed*
  (vector 17 3.5d0 (bstr12 "hello") (make-cp12-pt :x 3 :y 4)
          :a (cons 5 6) nil *cp12-f64-a*
          'foo (make-cp12-node :val 9 :tag :b) :c -42
          (bstr12 "world") 1.25d0 (make-cp12-pt :x 8 :y 2) :b))

(defparameter *cp12-lex-tokens*
  (let ((src #(#\a #\b #\c #\d #\e #\f #\g #\h #\i #\j #\k #\l
               #\m #\n #\o #\p #\q #\r #\s #\t #\u #\v #\w #\x
               :eof :err :bol :eol #\+ #\- #\* #\/)))
    (let ((v (make-array 256)))
      (dotimes (i 256 v) (setf (svref v i) (svref src (logand i 31)))))))
(defparameter *cp12-small-syms* #(:k0 :k1 :k2 :k3 :k4 :k5 :k6 :k7 :k8 :k9))

(defparameter *cp12-cell* (vector 0 0 0 0))
(defun cp12-cell-ref (v i) (declare (type simple-vector v) (type fixnum i)) (svref v i))
(defun cp12-cell-set (v i val) (declare (type simple-vector v) (type fixnum i)) (setf (svref v i) val))
(defsetf cp12-cell-ref cp12-cell-set)

(defun cp12-u64-loop (a b)
  (declare (type (simple-array (unsigned-byte 64) (*)) a b))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let* ((u (aref a i))
             (v (aref b i))
             (x (logxor u v))
             (y (logior u v))
             (z (logand u v))
             (c (+ (if (< u #x8000000000000000) 1 0)
                   (if (>= v #xc000000000000000) 2 0)
                   (if (= x #xdeadbeefcafebabe) 4 0))))
        (declare (type (unsigned-byte 64) u v x y z) (type fixnum c))
        (setq acc (logand #xffffff
                          (+ acc c (logand #xffff (ash x -48))
                             (logand #xffff (ash y -32))
                             (logand #xffff z))))))))

(defun cp12-s64-neg-abs (sv)
  (declare (type (simple-array (signed-byte 64) (*)) sv))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let* ((x (aref sv i))
             (nx (- x))
             (ax (abs x)))
        (declare (type (signed-byte 64) x nx ax))
        (setq acc (logand #xffffff
                          (+ acc (logand #xffff (ash nx -40))
                             (logand #xffff (ash ax -40)))))))))

(defun cp12-f32-round-mv (fv dv)
  (declare (type (simple-array single-float (*)) fv)
           (type (simple-array double-float (*)) dv))
  (let ((acc 0) (racc 0d0))
    (declare (type fixnum acc) (type double-float racc))
    (dotimes (i 256 (logand #xffffff (+ acc (fdigest12 racc))))
      (let ((f (aref fv i)) (d (aref dv i)))
        (declare (type single-float f) (type double-float d))
        (multiple-value-bind (q1 r1) (floor d)
          (multiple-value-bind (q2 r2) (ftruncate f)
            (setq acc (logand #xffffff
                              (+ acc (the fixnum (truncate f))
                                 (the fixnum (floor f))
                                 (the fixnum (round f))
                                 (the fixnum (ceiling f))
                                 (the fixnum q1)
                                 (the fixnum (truncate q2)))))
            (incf racc (+ (the double-float r1) (float (the single-float r2) 1d0)))))))))

(defun cp12-eql-floats (fa fb da db)
  (declare (type (simple-array single-float (*)) fa fb)
           (type (simple-array double-float (*)) da db))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((f1 (aref fa i)) (f2 (aref fb i))
            (d1 (aref da i)) (d2 (aref db i)))
        (declare (type single-float f1 f2) (type double-float d1 d2))
        (when (eql f1 f2) (incf acc 1))
        (when (eql f1 0.0f0) (incf acc 2))
        (when (eql d1 d2) (incf acc 4))
        (when (eql d1 0.0d0) (incf acc 8))))))

(defun cp12-typecase-rich (v)
  (declare (type simple-vector v))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((x (svref v (logand i 15))))
        (setq acc
              (logand #xffffff
                      (+ acc
                         (typecase x
                           (fixnum (+ x 3))
                           (double-float (truncate (* x 4d0)))
                           (string (length x))
                           (cp12-pt (+ (cp12-pt-x x) (cp12-pt-y x)))
                           (cp12-node (cp12-node-val x))
                           ((member :a :b :c) 19)
                           ((or cons null) (if x (+ (the fixnum (car x)) (the fixnum (cdr x))) 7))
                           ((simple-array double-float (*)) (length x))
                           (symbol (length (symbol-name x)))
                           (t 0)))))))))

(defun cp12-case-mixed (toks syms s)
  (declare (type simple-vector toks syms) (type fixnum s))
  (let ((acc s))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (let ((tk (svref toks (logand (+ i s) 255)))
            (sm (svref syms (logand (+ i s) 7))))
        (setq acc
              (logand #xffffff
                      (+ acc
                         (case tk
                           (#\a 1) (#\b 2) (#\c 3) (#\d 4) (#\e 5) (#\f 6)
                           (#\g 7) (#\h 8) (#\i 9) (#\j 10) (#\k 11) (#\l 12)
                           (#\m 13) (#\n 14) (#\o 15) (#\p 16) (#\q 17) (#\r 18)
                           (#\s 19) (#\t 20) (#\u 21) (#\v 22) (#\w 23) (#\x 24)
                           (:eof 30) (:err 31) (:bol 32) (:eol 33)
                           (otherwise 40))
                         (ecase sm
                           (:k0 (+ acc 1)) (:k1 (- acc 2)) (:k2 (logxor acc 3))
                           (:k3 (+ acc 5)) (:k4 (- acc 7)) (:k5 (logxor acc 11))
                           (:k6 (+ acc 13)) (:k7 (- acc 17)) (:k8 (+ acc 19))
                           (:k9 (- acc 23))))))))))

(defun cp12-vec-foreach (v fn)
  (declare (type simple-vector v) (type function fn))
  (dotimes (i (length v))
    (funcall fn i (svref v i))))
(declaim (notinline cp12-vec-foreach))

(defparameter *cp12-search-vec*
  (let ((v (make-array 128)))
    (dotimes (i 128 v) (setf (svref v i) (logand #xfff (+ (* i 73) 19))))))

(defun cp12-downward-search (v target)
  (declare (type simple-vector v) (type fixnum target))
  (let ((sum 0))
    (declare (type fixnum sum))
    (block found
      (flet ((step-fn (idx val)
               (declare (type fixnum idx val))
               (incf sum val)
               (when (= val target)
                 (return-from found (logand #xffffff (+ sum (* idx 7)))))))
        (declare (dynamic-extent #'step-fn))
        (cp12-vec-foreach v #'step-fn))
      (logand #xffffff sum))))

(defun cp12-kw-fn (&rest args &key (a 1) (b 2) (c 3) (d 4) (e 5) (f 6) (g 7) (h 8) &allow-other-keys)
  (declare (ignore args) (type fixnum a b c d e f g h))
  (logand #xffffff (+ a (* 2 b) (* 3 c) (* 4 d) (* 5 e) (* 6 f) (* 7 g) (* 8 h))))
(declaim (notinline cp12-kw-fn))
(defparameter *cp12-kw-names* #(:a :b :c :d :e :f :g :h))

(defparameter *cp12-sp1* 1)
(defparameter *cp12-sp2* 2)
(defparameter *cp12-sp3* 3)

(defun cp12-outer-helper (x) (declare (type double-float x)) (+ (cos x) 0.125d0))
(declaim (notinline cp12-outer-helper))

(defparameter *cp12-s5-x* (make-array 512 :element-type 'single-float :initial-element 1.25f0))
(defparameter *cp12-s5-y* (make-array 512 :element-type 'single-float :initial-element 2.5f0))
(defparameter *cp12-s5-z* (make-array 512 :element-type 'single-float :initial-element 0.75f0))
(defparameter *cp12-s5-w* (make-array 512 :element-type 'single-float :initial-element 0.5f0))
(defparameter *cp12-s5-out* (make-array 512 :element-type 'single-float :initial-element 0.0f0))

(defun cp12-5vec-sqrt (x y z w out)
  (declare (type (simple-array single-float (*)) x y z w out))
  (let ((sum 0.0f0))
    (declare (type single-float sum))
    (dotimes (i 512 (fdigest12 sum))
      (let* ((a (aref x i)) (b (aref y i)) (c (aref z i)) (d (aref w i))
             (r (sqrt (+ (* a a) (* b b) (* c c) d))))
        (declare (type single-float a b c d r))
        (setf (aref out i) r)
        (incf sum r)))))

(defun cp12-fp-nested-regalloc (a b c d e f)
  (declare (type (simple-array double-float (*)) a b c d e f))
  (let ((o0 0.1d0) (o1 0.2d0) (o2 0.3d0) (o3 0.4d0) (o4 0.5d0) (o5 0.6d0))
    (declare (type double-float o0 o1 o2 o3 o4 o5))
    (dotimes (outer 16 (fdigest12 (+ o0 o1 o2 o3 o4 o5)))
      (let ((h (cp12-outer-helper (+ o0 (* 0.05d0 outer))))
            (s0 0d0) (s1 0d0) (s2 0d0) (s3 0d0) (s4 0d0) (s5 0d0)
            (s6 0d0) (s7 0d0) (s8 0d0) (s9 0d0) (s10 0d0) (s11 0d0))
        (declare (type double-float h s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
        (dotimes (i 64)
          (let ((va (aref a i)) (vb (aref b i)) (vc (aref c i))
                (vd (aref d i)) (ve (aref e i)) (vf (aref f i)))
            (declare (type double-float va vb vc vd ve vf))
            (incf s0 (* va h)) (incf s1 (* vb o0))
            (incf s2 (* vc o1)) (incf s3 (* vd o2))
            (incf s4 (* ve o3)) (incf s5 (* vf o4))
            (incf s6 (+ va vb)) (incf s7 (- vc vd))
            (incf s8 (+ ve vf)) (incf s9 (* va vc))
            (incf s10 (* vb vd)) (incf s11 (* ve o5))))
        (incf o0 (* 0.001d0 (+ s0 s6)))
        (incf o1 (* 0.001d0 (+ s1 s7)))
        (incf o2 (* 0.001d0 (+ s2 s8)))
        (incf o3 (* 0.001d0 (+ s3 s9)))
        (incf o4 (* 0.001d0 (+ s4 s10)))
        (incf o5 (* 0.001d0 (+ s5 s11)))))))

(defparameter *cp12-syms* #(alpha beta gamma delta epsilon zeta eta theta))
(defparameter *cp12-deep-list* '(10 20 30 40 50 60 70 80 90 100))
(defparameter *cp12-tree* '((1 2 3) (4 5 6) (7 8 9)))
(defparameter *cp12-u8*
  (let ((v (make-array 256 :element-type '(unsigned-byte 8))))
    (dotimes (i 256 v) (setf (aref v i) (logand (+ (* i 17) 3) 255)))))

(row12 "comp12/u64-cmp-const-and-unmasked-bitwise" 300
  (cp12-u64-loop *cp12-u64-a* *cp12-u64-b*))

(row12 "comp12/s64-unary-neg-and-abs" 300
  (cp12-s64-neg-abs *cp12-s64*))

(row12 "comp12/f32-rounding-and-mv-floor" 200
  (cp12-f32-round-mv *cp12-f32-a* *cp12-f64-a*))

(row12 "comp12/eql-single-and-double-float" 400
  (cp12-eql-floats *cp12-f32-a* *cp12-f32-b* *cp12-f64-a* *cp12-f64-b*))

(row12 "comp12/typecase-string-struct-or-member" 250
  (cp12-typecase-rich *cp12-tc-mixed*))

(row12 "comp12/case-mixed-char-sym-and-small-sym" 250
  (cp12-case-mixed *cp12-lex-tokens* *cp12-small-syms* s))

(row12 "comp12/rotatef-shiftf-values-and-user-place" 250
  (let ((a s) (b (+ s 1)) (c (+ s 2)) (d (+ s 3))
        (x (+ s 4)) (y (+ s 5)) (z (+ s 6)) (w (+ s 7))
        (cell *cp12-cell*) (acc 0))
    (declare (type fixnum a b c d x y z w acc))
    (setf (svref cell 0) s (svref cell 1) (+ s 1))
    (dotimes (i 128 acc)
      (rotatef (values a b) (values c d))
      (multiple-value-bind (o1 o2) (shiftf (values x y) (values z w) (values i s))
        (declare (type fixnum o1 o2))
        (let ((prev (shiftf (cp12-cell-ref cell 0) (cp12-cell-ref cell 1) i)))
          (declare (type fixnum prev))
          (setq acc (logand #xffffff (+ acc a b o1 o2 prev))))))))

(row12 "comp12/downward-closure-and-escaping-block" 200
  (let ((v *cp12-search-vec*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 16 acc)
      (let ((tgt (svref v (logand (+ (* i 7) s) 127))))
        (setq acc (logand #xffffff (+ acc (cp12-downward-search v tgt))))))))

(row12 "comp12/key-dyn-and-allow-other-keys-rest" 200
  (let ((ks *cp12-kw-names*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 64 acc)
      (let ((k1 (svref ks (logand i 7)))
            (k2 (svref ks (logand (+ i 3) 7))))
        (setq acc (logand #xffffff
                          (+ acc (cp12-kw-fn k1 i k2 (+ i 5) :allow-other-keys t :extra-ignored i))))))))

(row12 "comp12/progv-and-catch-throw-loop" 150
  (let ((vars '(*cp12-sp1* *cp12-sp2* *cp12-sp3*)) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 64 acc)
      (let ((r (catch 'r12-tag
                 (progv vars (list i (+ i 1) (+ i 2))
                   (when (zerop (logand i 3))
                     (throw 'r12-tag (+ *cp12-sp1* *cp12-sp2* *cp12-sp3*)))
                   (+ *cp12-sp1* (* 2 *cp12-sp2*) *cp12-sp3*)))))
        (setq acc (logand #xffffff (+ acc (the fixnum r))))))))

(row12 "comp12/fp-regalloc-nested-loop-spill-cost" 150
  (cp12-fp-nested-regalloc *cp12-f64-a* *cp12-f64-b* *cp12-f64-a*
                           *cp12-f64-b* *cp12-f64-a* *cp12-f64-b*))

(row12 "comp12/array-loop-versioning-5vecs-and-sqrt" 250
  (cp12-5vec-sqrt *cp12-s5-x* *cp12-s5-y* *cp12-s5-z* *cp12-s5-w* *cp12-s5-out*))

(row12 "comp12/symbol-name-cxxxr-and-reduce-subrange" 200
  (let ((syms *cp12-syms*) (lst *cp12-deep-list*) (tr *cp12-tree*)
        (fv *cp12-f64-a*) (uv *cp12-u8*) (acc 0))
    (declare (type simple-vector syms) (type fixnum acc))
    (dotimes (i 64)
      (let ((sym (svref syms (logand i 7))))
        (declare (type symbol sym))
        (setq acc (logand #xffffff (+ acc (length (symbol-name sym))
                                      (the fixnum (fifth lst))
                                      (the fixnum (sixth lst))
                                      (the fixnum (cadadr tr)))))))
    (let ((r1 (reduce #'+ fv :start 8 :end 248 :initial-value 0.0d0))
          (r2 (reduce #'+ uv :from-end t :initial-value 0)))
      (logand #xffffff (+ acc (fdigest12 r1) (the fixnum r2))))))

;;; ============================================================================
;;; 2. Arrays, Multi-Dim, Displaced, Adjustable, Narrow-Int & Bit (arr12/) — 9 rows
;;; ============================================================================

(defparameter *a12-f64-2d* (make-array '(16 16) :element-type 'double-float :adjustable t :initial-element 1.0d0))
(defparameter *a12-f32-2d* (make-array '(16 16) :element-type 'single-float :adjustable t :initial-element 1.0f0))
(defparameter *a12-u64-2d* (make-array '(16 16) :element-type '(unsigned-byte 64) :adjustable t :initial-element 1))
(defparameter *a12-c128-2d* (make-array '(16 16) :element-type '(complex double-float) :adjustable t :initial-element #C(1.0d0 0.5d0)))

(defun a12-aset2-typed (mf ms mu mc seed)
  (declare (type (array double-float (* *)) mf)
           (type (array single-float (* *)) ms)
           (type (array (unsigned-byte 64) (* *)) mu)
           (type (array (complex double-float) (* *)) mc)
           (type fixnum seed))
  (dotimes (i 16)
    (dotimes (j 16)
      (let ((k (+ (* i 16) j seed)))
        (declare (type fixnum k))
        (setf (aref mf i j) (float k 1d0))
        (setf (aref ms i j) (float k 1f0))
        (setf (aref mu i j) (+ #x8000000000000000 k))
        (setf (aref mc i j) (complex (float i 1d0) (float (+ j seed) 1d0))))))
  (logand #xffffff (+ (fdigest12 (aref mf 15 15))
                      (fdigest12 (aref ms 15 15))
                      (logand #xffff (aref mu 15 15))
                      (fdigest12 (realpart (aref mc 15 15))))))

(defparameter *a12-f64-3d* (make-array '(10 10 10) :element-type 'double-float :adjustable t :initial-element 0.5d0))
(defparameter *a12-u8-3d-base* (make-array 1200 :element-type '(unsigned-byte 8) :initial-element 3))
(defparameter *a12-u8-3d-disp*
  (make-array '(10 10 10) :element-type '(unsigned-byte 8) :displaced-to *a12-u8-3d-base* :displaced-index-offset 17))

(defun a12-3d-adj-disp (a3 u3 seed)
  (declare (type (array double-float (* * *)) a3)
           (type (array (unsigned-byte 8) (* * *)) u3)
           (type fixnum seed))
  (let ((dsum 0d0) (usum 0))
    (declare (type double-float dsum) (type fixnum usum))
    (dotimes (i 10 (logand #xffffff (+ (fdigest12 dsum) usum)))
      (dotimes (j 10)
        (dotimes (k 10)
          (let ((nv (float (+ i j k seed) 1d0))
                (ub (logand (+ i (* 3 j) (* 7 k) seed) 255)))
            (setf (aref a3 i j k) nv
                  (aref u3 i j k) ub)
            (incf dsum (aref a3 i j k))
            (incf usum (aref u3 i j k))))))))

(defparameter *a12-u31* (make-array 256 :element-type '(unsigned-byte 31) :initial-element 0))
(defparameter *a12-u15* (make-array 256 :element-type '(unsigned-byte 15) :initial-element 0))
(defparameter *a12-u7*  (make-array 256 :element-type '(unsigned-byte 7)  :initial-element 0))

(defun a12-narrow-loop (v31 v15 v7 seed)
  (declare (type (simple-array (unsigned-byte 31) (*)) v31)
           (type (simple-array (unsigned-byte 15) (*)) v15)
           (type (simple-array (unsigned-byte 7) (*)) v7)
           (type fixnum seed))
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (setf (aref v31 i) (logand #x7fffffff (+ (* i 10007) seed))
            (aref v15 i) (logand #x7fff (+ (* i 131) seed))
            (aref v7 i)  (logand #x7f (+ (* i 13) seed)))
      (setq acc (logand #xffffff (+ acc (aref v31 i) (aref v15 i) (aref v7 i)))))))

(defparameter *a12-bit-list* (loop for i below 256 collect (logand i 1)))
(defparameter *a12-u64-list* (loop for i below 128 collect (+ #x9000000000000000 (* i 97))))
(defparameter *a12-u8-src* (let ((v (make-array 256 :element-type '(unsigned-byte 8))))
                             (dotimes (i 256 v) (setf (aref v i) (logand (* i 11) 255)))))

(defparameter *a12-adj-f64* (make-array 256 :element-type 'double-float :adjustable t :initial-element 1.5d0))
(defparameter *a12-adj-3d-bit* (make-array '(8 8 8) :element-type 'bit :adjustable t :initial-element 1))
(defparameter *a12-adj-u8-base* (make-array 512 :element-type '(unsigned-byte 8) :initial-element 7))
(defparameter *a12-adj-2d-u8* (make-array '(16 16) :element-type '(unsigned-byte 8) :adjustable t
                                          :displaced-to *a12-adj-u8-base* :displaced-index-offset 16))

(defparameter *a12-b2-base1* (make-array 600 :element-type 'bit :initial-element 1))
(defparameter *a12-b2-base2* (make-array 600 :element-type 'bit :initial-element 0))
(defparameter *a12-b2-base3* (make-array 600 :element-type 'bit :initial-element 0))
(dotimes (i 600)
  (setf (sbit *a12-b2-base1* i) (logand i 1)
        (sbit *a12-b2-base2* i) (logand (ash i -1) 1)))
(defparameter *a12-b2-d1* (make-array '(16 16) :element-type 'bit :displaced-to *a12-b2-base1* :displaced-index-offset 13))
(defparameter *a12-b2-d2* (make-array '(16 16) :element-type 'bit :displaced-to *a12-b2-base2* :displaced-index-offset 29))
(defparameter *a12-b2-d3* (make-array '(16 16) :element-type 'bit :displaced-to *a12-b2-base3* :displaced-index-offset 19))
(defparameter *a12-b3-1* (make-array '(8 8 8) :element-type 'bit :initial-element 1))
(defparameter *a12-b3-2* (make-array '(8 8 8) :element-type 'bit :initial-element 0))
(defparameter *a12-b3-3* (make-array '(8 8 8) :element-type 'bit :initial-element 0))

(defparameter *a12-s16-base* (make-array 400 :element-type '(signed-byte 16) :initial-element 5))
(defparameter *a12-s16-2d-disp* (make-array '(16 16) :element-type '(signed-byte 16)
                                            :displaced-to *a12-s16-base* :displaced-index-offset 11))

(defparameter *a12-vpe-u64* (make-array 64 :element-type '(unsigned-byte 64) :fill-pointer 0 :adjustable t))
(defparameter *a12-vpe-c128* (make-array 64 :element-type '(complex double-float) :fill-pointer 0 :adjustable t))
(defparameter *a12-vpe-u2* (make-array 64 :element-type '(unsigned-byte 2) :fill-pointer 0 :adjustable t))
(defparameter *a12-vp-full* (make-array 16 :element-type '(unsigned-byte 8) :fill-pointer 16))

(defparameter *a12-meta-3d* (make-array '(8 8 8) :element-type 'double-float :initial-element 0d0))
(defparameter *a12-meta-5d* (make-array '(4 4 4 4 4) :element-type '(unsigned-byte 8) :initial-element 0))

(row12 "arr12/aset2-typed-arr2-f64-f32-u64-c128" 250
  (a12-aset2-typed *a12-f64-2d* *a12-f32-2d* *a12-u64-2d* *a12-c128-2d* s))

(row12 "arr12/3d-adjustable-and-displaced-typed-aref-setf" 120
  (a12-3d-adj-disp *a12-f64-3d* *a12-u8-3d-disp* s))

(row12 "arr12/narrow-int-typed-vec-u7-u15-u31-aref-setf" 250
  (a12-narrow-loop *a12-u31* *a12-u15* *a12-u7* s))

(row12 "arr12/make-array-i64-init-and-init-contents-bit-u64-vec" 100
  (let ((v1 (make-array 512 :element-type '(signed-byte 64) :initial-element (+ #x5000000000000000 s)))
        (v2 (make-array 256 :element-type 'bit :initial-contents *a12-bit-list*))
        (v3 (make-array 128 :element-type '(unsigned-byte 64) :initial-contents *a12-u64-list*))
        (v4 (make-array 256 :element-type '(unsigned-byte 8) :initial-contents *a12-u8-src*)))
    (logand #xffffff (+ (logand #xffff (aref v1 511))
                        (sbit v2 127)
                        (logand #xffff (aref v3 127))
                        (aref v4 255)))))

(row12 "arr12/adjust-array-1d-adj-and-3d-bit-and-disp" 80
  (let* ((a (adjust-array *a12-adj-f64* (if (evenp s) 512 256) :initial-element 2.25d0))
         (b (adjust-array *a12-adj-3d-bit* (if (evenp s) '(10 10 10) '(8 8 8)) :initial-element 0))
         (c (adjust-array *a12-adj-2d-u8* (if (evenp s) '(20 20) '(16 16))
                          :displaced-to *a12-adj-u8-base* :displaced-index-offset (if (evenp s) 8 16))))
    (logand #xffffff (+ (length a) (array-total-size b) (aref c 0 0)))))

(row12 "arr12/bit-ops-3d-and-2d-disp-bit-not-eqv-nor" 200
  (bit-not *a12-b2-d1* *a12-b2-d3*)
  (bit-eqv *a12-b2-d3* *a12-b2-d2* *a12-b2-d3*)
  (bit-nor *a12-b2-d3* *a12-b2-d1* *a12-b2-d3*)
  (bit-andc2 *a12-b2-d3* *a12-b2-d2* *a12-b2-d3*)
  (bit-nand *a12-b3-1* *a12-b3-2* *a12-b3-3*)
  (bit-orc1 *a12-b3-3* *a12-b3-1* *a12-b3-3*)
  (bit-orc2 *a12-b3-3* *a12-b3-2* *a12-b3-3*)
  (+ (aref *a12-b2-d3* 7 7) (* 2 (aref *a12-b3-3* 3 3 3))))

(row12 "arr12/row-major-aref-setf-3d-and-2d-disp-s16-bit" 150
  (let ((a3 *a12-f64-3d*) (s2 *a12-s16-2d-disp*) (b2 *a12-b2-d3*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 256 acc)
      (setf (row-major-aref a3 i) (float (+ i s) 1d0)
            (row-major-aref s2 i) (- (logand (+ (* i 17) s) 1023) 512)
            (row-major-aref b2 i) (logand (+ i s) 1))
      (setq acc (logand #xffffff (+ acc (truncate (the double-float (row-major-aref a3 i)))
                                    (the fixnum (row-major-aref s2 i))
                                    (the fixnum (row-major-aref b2 i))))))))

(row12 "arr12/vector-push-pop-vpe-bit-u2-high-u64-c128" 150
  (let ((vu *a12-vpe-u64*) (vc *a12-vpe-c128*) (v2 *a12-vpe-u2*)
        (vb (make-array 8 :element-type 'bit :fill-pointer 0 :adjustable t))
        (vf *a12-vp-full*) (acc 0))
    (declare (type fixnum acc))
    (setf (fill-pointer vu) 0 (fill-pointer vc) 0 (fill-pointer v2) 0)
    (dotimes (i 48)
      (vector-push-extend (+ #x9000000000000000 i s) vu)
      (vector-push-extend (complex (float i 1d0) (float s 1d0)) vc)
      (vector-push-extend (logand i 3) v2)
      (vector-push-extend (logand i 1) vb)
      (when (null (vector-push (logand i 255) vf)) (incf acc)))
    (dotimes (i 48 acc)
      (setq acc (logand #xffffff
                        (+ acc (logand #xffff (vector-pop vu))
                           (truncate (realpart (vector-pop vc)))
                           (vector-pop v2)
                           (vector-pop vb)))))))

(row12 "arr12/array-meta-3d-total-size-and-5d-inbounds-rmi" 250
  (let ((a3 *a12-meta-3d*) (a5 *a12-meta-5d*) (acc 0))
    (declare (type (simple-array double-float (8 8 8)) a3)
             (type (simple-array (unsigned-byte 8) (4 4 4 4 4)) a5)
             (type fixnum acc))
    (dotimes (i 128 acc)
      (let ((x (logand i 7)) (y (logand (+ i s) 7)) (z (logand (ash i -1) 7))
            (p (logand i 3)) (q (logand (+ i 1) 3)) (r (logand (+ i 2) 3))
            (u (logand (+ i 3) 3)) (v (logand s 3)))
        (setq acc (logand #xffffff
                          (+ acc (array-total-size a3)
                             (if (array-in-bounds-p a3 x y z) (array-row-major-index a3 x y z) 0)
                             (if (array-in-bounds-p a5 p q r u v) (array-row-major-index a5 p q r u v) 0))))))))

;;; ============================================================================
;;; 3. Characters, Unicode & Strings (str12/) — 6 rows
;;; ============================================================================

(defparameter *st12-base-cap* (bstr12 "the quick brown fox jumps over the lazy dog 123 times in a row!"))
(defparameter *st12-wide-mixed*
  (concatenate 'string "Hello World " (string (code-char #x00E9)) " Alpha Beta "
               (string (code-char #x03B1)) " Gamma Delta " (string (code-char #x00FC)) " Omega!"))
(defparameter *st12-disp-backing* (bstr12 "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"))

(defparameter *st12-long-a*
  (bstr12 (concatenate 'string "prefix0000000000" (make-string 180 :initial-element #\a) "xyz_end")))
(defparameter *st12-long-b*
  (bstr12 (concatenate 'string "xxxx" (make-string 180 :initial-element #\a) "xyz_enf")))
(defparameter *st12-long-b-up*
  (bstr12 (concatenate 'string "XXXX" (make-string 180 :initial-element #\A) "XYZ_END")))
(defparameter *st12-long-wide*
  (concatenate 'string "XXXX" (make-string 180 :initial-element #\A) "XYZ_END" (string (code-char #x03B1))))
(defparameter *st12-disp-a* (make-array 120 :element-type 'base-char :displaced-to *st12-long-a* :displaced-index-offset 16))
(defparameter *st12-disp-b* (make-array 120 :element-type 'base-char :displaced-to *st12-long-b* :displaced-index-offset 4))

(defparameter *st12-scan-str*
  (bstr12 (concatenate 'string
                       "The quick brown fox (0123456789) jumps over \"lazy\" dogs!"
                       (string #\Tab) (string #\Newline)
                       "Alpha-Beta-Gamma 9876543210; end.")))
(defparameter *st12-512*
  (let ((v (make-array 512 :element-type 'base-char)))
    (dotimes (i 512 v) (setf (schar v i) (code-char (+ 32 (mod (* i 37) 95)))))))
(defparameter *st12-char-inputs* (vector #\a (bstr12 "Z") 'x #\9 (bstr12 "q") 'm #\K (bstr12 "!")))

(defparameter *st12-uni-bag* (list #\Space #\Tab (code-char #x00A0) (code-char #x3000)))
(defparameter *st12-adj-bag* (make-array 4 :element-type 'character :adjustable t :initial-contents (list #\Space #\Tab #\- #\_)))
(defparameter *st12-uni-padded*
  (concatenate 'string (string (code-char #x3000)) "  " (string (code-char #x00A0))
               "CorePayloadContent12345" (string (code-char #x00A0)) "  " (string (code-char #x3000))))
(defparameter *st12-adj-padded* (bstr12 "  --__CorePayloadContent12345__--  "))

(defparameter *st12-nc-backing* (bstr12 "xxSpaceReturnBackspaceNewlineTabNoSuchyy"))
(defparameter *st12-nc-disps*
  (vector (make-array 5 :element-type 'base-char :displaced-to *st12-nc-backing* :displaced-index-offset 2)
          (make-array 6 :element-type 'base-char :displaced-to *st12-nc-backing* :displaced-index-offset 7)
          (make-array 9 :element-type 'base-char :displaced-to *st12-nc-backing* :displaced-index-offset 13)
          (make-array 7 :element-type 'base-char :displaced-to *st12-nc-backing* :displaced-index-offset 22)
          (make-array 3 :element-type 'base-char :displaced-to *st12-nc-backing* :displaced-index-offset 29)
          (make-array 6 :element-type 'base-char :displaced-to *st12-nc-backing* :displaced-index-offset 32)))
(defparameter *st12-wide-num*
  (concatenate 'string "987654321098765432101234" (string (code-char #x03B1))))
(defparameter *st12-big640*
  (let ((s (make-string 640 :initial-element #\0)))
    (dotimes (i 640 s) (setf (char s i) (code-char (+ 49 (mod (* i 7) 9)))))))

(row12 "str12/nstring-case-wide-unicode-and-displaced" 150
  (let* ((b (copy-seq *st12-base-cap*))
         (w (copy-seq *st12-wide-mixed*))
         (bk (copy-seq *st12-disp-backing*))
         (d (make-array 40 :element-type 'base-char :displaced-to bk :displaced-index-offset 10)))
    (nstring-capitalize b :end 60 :start 0)
    (nstring-upcase w :end 46 :start 2)
    (nstring-downcase w :end 44 :start 4)
    (nstring-upcase d :end 36 :start 4)
    (nstring-capitalize d :end 36 :start 4)
    (logand #xffffff (+ (sdigest12 b) (sdigest12 w) (sdigest12 d)))))

(row12 "str12/string-cmp-unequal-starts-and-displaced" 250
  (let ((a *st12-long-a*) (b *st12-long-b*) (bu *st12-long-b-up*) (bw *st12-long-wide*)
        (da *st12-disp-a*) (db *st12-disp-b*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 32 acc)
      (let ((r1 (string< a b :start1 16 :end1 203 :start2 4 :end2 191))
            (r2 (string-lessp a b :start1 16 :end1 203 :start2 4 :end2 191))
            (r3 (if (string-equal a bu :start1 16 :end1 203 :start2 4 :end2 191) 1 0))
            (r4 (if (string-equal a bw :start1 16 :end1 203 :start2 4 :end2 191) 2 0))
            (r5 (if (string<= da db) 4 0))
            (r6 (if (string-not-greaterp da db) 8 0)))
        (setq acc (logand #xffffff (+ acc (or r1 0) (or r2 0) r3 r4 r5 r6)))))))

(row12 "str12/char-cmp-5arg-ci-and-7arg-char-neq" 200
  (let ((str *st12-scan-str*) (acc 0))
    (declare (type simple-base-string str) (type fixnum acc))
    (dotimes (i (- (length str) 3) acc)
      (let ((c0 (schar str i)) (c1 (schar str (+ i 1))) (c2 (schar str (+ i 2))))
        (when (char-not-greaterp #\a c0 c1 c2 #\z) (incf acc 1))
        (when (char-lessp #\0 c0 c1 c2 #\z) (incf acc 2))
        (when (char/= c0 #\Space #\Tab #\Newline #\Return #\" #\\) (incf acc 4))
        (when (char-not-equal c0 #\a #\e #\i #\o #\u #\y) (incf acc 8))))))

(row12 "str12/graphic-standard-character-and-ascii-alpha" 200
  (let ((str *st12-512*) (ci *st12-char-inputs*) (acc 0))
    (declare (type simple-base-string str) (type simple-vector ci) (type fixnum acc))
    (dotimes (i 512)
      (let ((c (schar str i)))
        (when (graphic-char-p c) (incf acc 1))
        (when (standard-char-p c) (incf acc 2))
        (when (alpha-char-p c) (incf acc 4))
        (when (alphanumericp c) (incf acc 8))))
    (dotimes (j 32 (logand #xffffff acc))
      (incf acc (char-code (character (svref ci (logand (+ j s) 7))))))))

(row12 "str12/string-trim-unicode-bag-and-adj-bag" 150
  (let ((ub *st12-uni-bag*) (ab *st12-adj-bag*)
        (up *st12-uni-padded*) (ap *st12-adj-padded*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 16 acc)
      (let ((t1 (string-trim ub up))
            (t2 (string-left-trim ub up))
            (t3 (string-right-trim ab ap))
            (t4 (string-trim ab ap)))
        (setq acc (logand #xffffff (+ acc (length t1) (length t2) (length t3) (length t4))))))))

(row12 "str12/name-char-displaced-and-parse-integer-wide-big" 80
  (let ((ds *st12-nc-disps*) (wn *st12-wide-num*) (b640 *st12-big640*) (acc 0))
    (declare (type simple-vector ds) (type fixnum acc))
    (dotimes (i 24)
      (let ((ch (name-char (svref ds (mod i 6)))))
        (when ch (incf acc (char-code ch)))))
    (dotimes (i 8)
      (multiple-value-bind (v1 p1) (parse-integer wn :start 0 :end 24)
        (multiple-value-bind (v2 p2) (parse-integer wn :start 5 :end 5 :junk-allowed t)
          (setq acc (logand #xffffff (+ acc (fold12 v1) p1 (or v2 0) p2))))))
    (logand #xffffff (+ acc (fold12 (parse-integer b640))))))

;;; ============================================================================
;;; 4. Garbage Collector & Runtime Allocation (gc12/) — 4 rows
;;; ============================================================================

(defparameter *gc12-old-f64* (make-array 524288 :element-type 'double-float :initial-element 1.0d0))
;; Promote *gc12-old-f64* to old-gen at load time via transient churn
(let ((tmp nil))
  (dotimes (i 80000) (setq tmp (cons i tmp)))
  (setq *adv-sink* (car tmp)))

(defparameter *gc12-retained*
  (let ((v (make-array 4096)))
    (dotimes (i 4096 v)
      (setf (svref v i) (make-array 128 :initial-element i)))))

(defun gc12-deep-catch (depth acc)
  (declare (type fixnum depth acc))
  (if (<= depth 0)
      (let ((s acc))
        (declare (type fixnum s))
        (dotimes (i 8000 s)
          (let ((c (cons i (cons (+ i 1) nil))))
            (setq s (logand #xffffff (+ s (the fixnum (car c))))))))
      (let ((live1 (+ depth 1)) (live2 (+ depth 2)))
        (declare (type fixnum live1 live2))
        (catch 'gc12-unused-tag
          (logand #xffffff (+ live1 live2 (gc12-deep-catch (1- depth) acc)))))))

(row12 "gc12/old-gen-raw-array-mutation-mprotect-thrash" 3
  (let ((arr *gc12-old-f64*) (acc 0d0))
    (declare (type (simple-array double-float (*)) arr) (type double-float acc))
    (dotimes (round 6 (fdigest12 acc))
      ;; Touch every 16KB page (stride 2048 doubles) of the 4MB old-gen raw array
      (dotimes (p 256)
        (let ((idx (* p 2048)))
          (setf (aref arr idx) (float (+ idx round s) 1d0))
          (incf acc (aref arr idx))))
      ;; Allocate transient conses to trigger minor GC
      (let ((c 0))
        (declare (type fixnum c))
        (dotimes (j 40000)
          (let ((pair (cons j nil)))
            (incf c (the fixnum (car pair)))))
        (incf acc (float (logand c 255) 1d0))))))

(row12 "gc12/non-cons-boxed-float-and-small-vec-graph-gc" 3
  (let ((ring (make-array 2048 :initial-element nil)) (acc 0))
    (declare (type simple-vector ring) (type fixnum acc))
    (dotimes (i 40000 acc)
      (let ((df (+ 1.25d0 (* 0.01d0 i)))
            (cx (complex (float i 1d0) 0.5d0))
            (sv (vector i (+ i 1) (+ i 2))))
        (setf (svref ring (logand i 2047)) (vector df cx sv))
        (incf acc (the fixnum (svref sv 0)))))))

(row12 "gc12/large-scratch-alloc-nursery-overflow-major-gc" 3
  (let ((ret *gc12-retained*) (acc 0))
    (declare (type simple-vector ret) (type fixnum acc))
    (dotimes (r 4 acc)
      (dotimes (j 24)
        (let ((small (make-array 8192 :element-type '(unsigned-byte 8) :initial-element (logand j 255))))
          (incf acc (aref small 0))))
      (let ((big (make-array 655360 :element-type '(unsigned-byte 8) :initial-element (logand r 255))))
        (setq acc (logand #xffffff (+ acc (aref big 0) (aref big 655359)
                                      (the fixnum (svref (svref ret (logand (+ r s) 4095)) 0)))))))))

(row12 "gc12/deep-catch-block-unwind-stack-minor-gc" 10
  (gc12-deep-catch 160 s))

;;; ============================================================================
;;; 5. Numerics (num12/) — 7 rows
;;; ============================================================================

(defparameter *n12-f32-rat*
  (let ((v (make-array 64 :element-type 'single-float)))
    (dotimes (i 64 v)
      (setf (aref v i) (float (/ (+ (* i 17) 3) (+ (* i 101) 1300)) 1f0)))))
(defparameter *n12-f64-rat*
  (let ((v (make-array 64 :element-type 'double-float)))
    (dotimes (i 64 v)
      (setf (aref v i) (/ (float (+ (* i 31) 7) 1d0) (float (+ (* i 100003) 500000) 1d0))))))
(defparameter *n12-f32-s*
  (let ((v (make-array 256 :element-type 'single-float)))
    (dotimes (i 256 v)
      (let ((m (float (+ 0.5f0 (* 0.125f0 i)) 1f0)))
        (setf (aref v i) (if (evenp i) m (- m)))))))
(defparameter *n12-f64-s*
  (let ((v (make-array 256 :element-type 'double-float)))
    (dotimes (i 256 v)
      (let ((m (+ 1.25d0 (* 0.375d0 i))))
        (setf (aref v i) (if (zerop (logand i 3)) (- m) m))))))
(defparameter *n12-divs* #(3 -5 7 -9))

(defparameter *n12-c128*
  (let ((v (make-array 32)))
    (dotimes (i 32 v)
      (setf (svref v i) (complex (+ 0.15d0 (* 0.04d0 i)) (- (* 0.05d0 i) 0.75d0))))))
(defparameter *n12-c64*
  (let ((v (make-array 32)))
    (dotimes (i 32 v)
      (setf (svref v i) (complex (float (+ 0.15f0 (* 0.04f0 i)) 1f0)
                                 (float (- (* 0.05f0 i) 0.75f0) 1f0))))))
(defparameter *n12-rstate* (make-random-state t))
(defparameter *n12-decode-vec*
  (let ((v (make-array 64)))
    (dotimes (i 64 v)
      (setf (svref v i)
            (if (evenp i)
                (float (+ 0.25f0 (* 1.375f0 i)) 1f0)
                (* least-positive-double-float (+ 1 (* i 17))))))))

(row12 "num12/rationalize-f32-and-small-f64" 60
  (let ((fv *n12-f32-rat*) (dv *n12-f64-rat*) (acc 0))
    (declare (type (simple-array single-float (*)) fv)
             (type (simple-array double-float (*)) dv)
             (type fixnum acc))
    (dotimes (i 64 acc)
      (let ((r1 (rationalize (aref fv i)))
            (r2 (rationalize (aref dv i))))
        (setq acc (logand #xffffff (+ acc (fold12 (numerator r1)) (fold12 (denominator r1))
                                      (fold12 (numerator r2)) (fold12 (denominator r2)))))))))

(row12 "num12/float-sign-mixed-f32-f64" 300
  (let ((fv *n12-f32-s*) (dv *n12-f64-s*) (sum 0d0))
    (declare (type (simple-array single-float (*)) fv)
             (type (simple-array double-float (*)) dv)
             (type double-float sum))
    (dotimes (i 256 (fdigest12 sum))
      (let ((f (aref fv i)) (d (aref dv i)))
        (declare (type single-float f) (type double-float d))
        (incf sum (+ (float-sign f d) (float-sign d f)))))))

(row12 "num12/mixed-float-int-floor-ceil-round" 150
  (let ((dv *n12-f64-s*) (ds *n12-divs*) (acc 0) (rsum 0d0))
    (declare (type (simple-array double-float (*)) dv)
             (type simple-vector ds)
             (type fixnum acc) (type double-float rsum))
    (dotimes (i 128 (logand #xffffff (+ acc (fdigest12 rsum))))
      (let ((d (aref dv i)) (k (svref ds (logand i 3))))
        (declare (type double-float d) (type fixnum k))
        (multiple-value-bind (q1 r1) (floor d k)
          (multiple-value-bind (q2 r2) (ceiling d k)
            (multiple-value-bind (q3 r3) (round d k)
              (setq acc (logand #xffffff (+ acc (the fixnum q1) (the fixnum q2) (the fixnum q3))))
              (incf rsum (+ (the double-float r1) (the double-float r2) (the double-float r3))))))))))

(row12 "num12/complex-tan-tanh-sinh-cosh" 120
  (let ((v128 *n12-c128*) (v64 *n12-c64*) (sum 0d0))
    (declare (type simple-vector v128 v64) (type double-float sum))
    (dotimes (i 32 (logand #xffffff (round (* 64d0 sum))))
      (let* ((z (svref v128 i)) (w (svref v64 i))
             (a (tan z)) (b (tanh z)) (c (sinh z)) (d (cosh z))
             (e (tan w)) (f (tanh w)) (g (sinh w)) (h (cosh w)))
        (incf sum (+ (realpart a) (imagpart b) (realpart c) (imagpart d)
                     (float (realpart e) 1d0) (float (imagpart f) 1d0)
                     (float (realpart g) 1d0) (float (imagpart h) 1d0)))))))

(row12 "num12/complex-and-branchcut-inv-trig" 100
  (let ((v128 *n12-c128*) (sum 0d0))
    (declare (type simple-vector v128) (type double-float sum))
    (dotimes (i 32 (logand #xffffff (round (* 64d0 sum))))
      (let* ((z (svref v128 i))
             (a (asin z)) (b (acos z)) (c (asinh z)) (d (acosh z))
             (e (asin (+ 1.25d0 (* 0.05d0 i))))
             (f (acos (- -1.25d0 (* 0.05d0 i))))
             (g (acosh (+ 0.1d0 (* 0.02d0 i))))
             (h (atanh (+ 1.5d0 (* 0.05d0 i)))))
        (incf sum (+ (realpart a) (imagpart a) (realpart b) (imagpart c)
                     (realpart d) (imagpart e) (imagpart f) (imagpart g) (imagpart h)))))))

(row12 "num12/random-dyn-f32-and-small" 150
  (let ((rs (make-random-state *n12-rstate*)) (acc 0.0f0))
    (declare (type single-float acc))
    (dotimes (i 128)
      (let* ((b1 (float (+ 1.0f0 (* 0.25f0 (1+ (logand (+ i s) 31)))) 1f0))
             (b2 (float (* 1.0f-32 (1+ (logand i 15))) 1f0)))
        (declare (type single-float b1 b2))
        (incf acc (+ (random b1 rs) (random b2 rs)))))
    (setq *adv-sink* acc)
    (+ s 128)))

(row12 "num12/decode-float-subnormal-and-untyped-f32" 250
  (let ((v *n12-decode-vec*) (acc 0))
    (declare (type simple-vector v) (type fixnum acc))
    (dotimes (i 64 acc)
      (multiple-value-bind (sig exp sign) (decode-float (svref v i))
        (setq acc (logand #xffffff (+ acc (fdigest12 sig) exp (truncate sign))))))))

;;; ============================================================================
;;; 6. Sequences (seq12/) — 7 rows
;;; ============================================================================

(defparameter *sq12-f64* (let ((v (make-array 256 :element-type 'double-float)))
                           (dotimes (i 256 v) (setf (aref v i) (- (* 0.5d0 i) 40d0)))))
(defparameter *sq12-u32* (let ((v (make-array 256 :element-type '(unsigned-byte 32))))
                           (dotimes (i 256 v) (setf (aref v i) (+ (* i 97) 13)))))
(defparameter *sq12-u8*  (let ((v (make-array 256 :element-type '(unsigned-byte 8))))
                           (dotimes (i 256 v) (setf (aref v i) (logand (* i 29) 255)))))
(defparameter *sq12-bstr* (let ((v (make-array 256 :element-type 'base-char)))
                            (dotimes (i 256 v) (setf (schar v i) (code-char (+ 65 (mod i 26)))))))

(defparameter *sq12-bit* (let ((v (make-array 256 :element-type 'bit)))
                           (dotimes (i 256 v) (setf (sbit v i) (logand (+ i (ash i -2)) 1)))))
(defparameter *sq12-u2*  (let ((v (make-array 256 :element-type '(unsigned-byte 2))))
                           (dotimes (i 256 v) (setf (aref v i) (logand (+ i (ash i -1)) 3)))))
(defparameter *sq12-u8-fp* (make-array 128 :element-type '(unsigned-byte 8) :fill-pointer 128 :adjustable t
                                       :initial-contents (loop for i below 128 collect (logand i 255))))

(defparameter *sq12-f64-dup* (let ((v (make-array 64 :element-type 'double-float)))
                               (dotimes (i 64 v) (setf (aref v i) (float (mod i 17) 1d0)))))
(defparameter *sq12-u32-dup* (let ((v (make-array 64 :element-type '(unsigned-byte 32))))
                               (dotimes (i 64 v) (setf (aref v i) (+ 100000 (mod i 19))))))
(defparameter *sq12-str-dup*
  (let ((pool (coerce (loop for i below 16 collect (bstr12 (format nil "key-~D" i))) 'simple-vector))
        (v (make-array 64)))
    (dotimes (i 64 v) (setf (svref v i) (copy-seq (svref pool (mod i 16)))))))

(defparameter *sq12-u64* (let ((v (make-array 128 :element-type '(unsigned-byte 64))))
                           (dotimes (i 128 v) (setf (aref v i) (+ #x8000000000000000 (* i 31))))))
(defparameter *sq12-c128* (let ((v (make-array 128 :element-type '(complex double-float))))
                            (dotimes (i 128 v) (setf (aref v i) (complex (float i 1d0) (float (- i 64) 1d0))))))
(defparameter *sq12-f64-disp* (make-array 128 :element-type 'double-float :displaced-to *sq12-f64* :displaced-index-offset 16))

(defparameter *sq12-list128* (loop for i below 128 collect (+ i 1)))
(defparameter *sq12-sv128* (coerce (loop for i below 128 collect (cons i (+ i 10))) 'simple-vector))

(defparameter *sq12-s32-a* (let ((v (make-array 64 :element-type '(signed-byte 32))))
                             (dotimes (i 64 v) (setf (aref v i) (if (evenp i) (* i 3) (- (* i 3)))))))
(defparameter *sq12-s32-b* (let ((v (make-array 64 :element-type '(signed-byte 32))))
                             (dotimes (i 64 v) (setf (aref v i) (if (evenp i) (+ (* i 3) 1) (- (+ (* i 3) 1)))))))
(defparameter *sq12-f64-list* (loop for i below 64 collect (float (* i 2) 1d0)))
(defparameter *sq12-f64-sort* (let ((v (make-array 64 :element-type 'double-float)))
                                (dotimes (i 64 v) (setf (aref v i) (float (+ (* i 2) 1) 1d0)))))

(row12 "seq12/count-if-typed-and-closure" 200
  (let ((thresh (float (- s 20) 1d0))
        (u32-t (+ 1000 (* s 50)))
        (u8-t (logand (* s 3) 127))
        (ch-t (code-char (+ 65 (mod s 13)))))
    (logand #xffffff
            (+ (count-if (lambda (x) (> x thresh)) *sq12-f64* :start 8 :end 248)
               (count-if-not (lambda (x) (< x u32-t)) *sq12-u32* :start 4 :end 250)
               (count-if (lambda (x) (> x u8-t)) *sq12-u8* :start 10 :end 240)
               (count-if (lambda (c) (char>= c ch-t)) *sq12-bstr* :start 5 :end 250)))))

(row12 "seq12/remove-delete-if-bit-u2-adj" 150
  (let ((fp (make-array 128 :element-type '(unsigned-byte 8) :fill-pointer 128 :adjustable t
                        :initial-contents *sq12-u8-fp*))
        (u2c (copy-seq *sq12-u2*)))
    (let ((r1 (remove 1 *sq12-bit* :start 8 :end 240))
          (r2 (delete-if (lambda (x) (= x 3)) u2c))
          (r3 (delete-if (lambda (x) (zerop (logand x 3))) fp)))
      (logand #xffffff (+ (length r1) (length r2) (length r3) (aref r3 0))))))

(row12 "seq12/remove-duplicates-f64-u32-equal-sv" 120
  (let ((r1 (remove-duplicates *sq12-f64-dup*))
        (r2 (remove-duplicates *sq12-u32-dup* :from-end t))
        (r3 (remove-duplicates *sq12-str-dup* :test #'equal))
        (r4 (delete-duplicates (copy-seq *sq12-u32-dup*))))
    (logand #xffffff (+ (length r1) (length r2) (length r3) (length r4)))))

(row12 "seq12/position-find-if-u64-c128-bit-disp" 150
  (let ((ut (+ #x8000000000000000 (* (+ 40 (logand s 31)) 31))))
    (let ((p1 (position-if (lambda (x) (>= x ut)) *sq12-u64* :start 4 :end 124))
          (p2 (find-if (lambda (z) (> (imagpart z) 10d0)) *sq12-c128* :from-end t))
          (p3 (position-if (lambda (b) (= b 1)) *sq12-bit* :from-end t :start 10 :end 240))
          (p4 (find-if-not (lambda (d) (< d 5d0)) *sq12-f64-disp* :start 4 :end 120)))
      (logand #xffffff (+ (or p1 0) (if p2 (truncate (realpart p2)) 0)
                          (or p3 0) (if p4 (truncate p4) 0))))))

(row12 "seq12/reduce-from-end-list-and-key-typed" 150
  (let ((r1 (reduce (lambda (a b) (logand #xffffff (+ (* 3 b) a))) *sq12-list128*
                    :from-end t :start 4 :end 124 :initial-value s))
        (r2 (reduce #'+ *sq12-sv128* :key #'cdr :initial-value 0))
        (r3 (reduce #'+ *sq12-f64* :key #'abs :initial-value 0d0)))
    (logand #xffffff (+ (the fixnum r1) (the fixnum r2) (fdigest12 r3)))))

(row12 "seq12/reverse-u2-and-replace-list-overlap" 150
  (let ((ru2 (reverse *sq12-u2*))
        (lst (copy-list *sq12-list128*))
        (u2c (copy-seq *sq12-u2*)))
    (replace lst lst :start1 16 :end1 120 :start2 4 :end2 108)
    (replace lst *sq12-f64* :start1 0 :end1 32 :start2 8 :end2 40)
    (replace u2c *sq12-u2* :start1 16 :end1 240 :start2 0 :end2 224)
    (logand #xffffff (+ (aref ru2 0) (truncate (first lst)) (the fixnum (nth 40 lst)) (aref u2c 100)))))

(row12 "seq12/merge-typed-custom-key-and-mixed" 120
  (let ((m1 (merge '(vector (signed-byte 32)) (copy-seq *sq12-s32-a*) (copy-seq *sq12-s32-b*) #'< :key #'abs))
        (m2 (merge '(vector double-float) (copy-list *sq12-f64-list*) (copy-seq *sq12-f64-sort*) #'<)))
    (logand #xffffff (+ (length m1) (aref m1 64) (length m2) (fdigest12 (aref m2 100))))))

;;; ============================================================================
;;; 7. Lists & Symbols (list12/) — 5 rows
;;; ============================================================================

(defparameter *l12-al12-a* (loop for i below 12 collect (cons i (* i 10))))
(defparameter *l12-al12-b* (loop for i from 6 below 18 collect (cons i (* i 10))))
(defparameter *l12-sub12*  (loop for i from 2 below 10 collect (cons i (* i 10))))

(defparameter *l12-sym20-a*
  '(s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19))
(defparameter *l12-sym20-b*
  '(s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29))
(defparameter *l12-str20-a* (loop for i below 20 collect (bstr12 (format nil "sym-~D" i))))
(defparameter *l12-str20-b* (loop for i from 10 below 30 collect (bstr12 (format nil "sym-~D" i))))

(defun l12-make-str-tree (depth seed)
  (if (<= depth 0)
      (bstr12 (format nil "leaf-~D" seed))
      (cons (l12-make-str-tree (1- depth) (* 2 seed))
            (l12-make-str-tree (1- depth) (1+ (* 2 seed))))))
(defparameter *l12-tree-a* (l12-make-str-tree 6 1))
(defparameter *l12-tree-b* (l12-make-str-tree 6 1))

(defun l12-make-num-tree (depth seed)
  (if (<= depth 0)
      (cons seed (* seed 3))
      (cons (l12-make-num-tree (1- depth) (* 2 seed))
            (l12-make-num-tree (1- depth) (1+ (* 2 seed))))))
(defparameter *l12-ntree* (l12-make-num-tree 5 1))
(defparameter *l12-salist24*
  (loop for i below 24 collect (cons (bstr12 (format nil "leaf-~D" (+ 64 i))) (bstr12 (format nil "rep-~D" i)))))

(defparameter *l12-list64-a* (loop for i below 64 collect (+ i 1)))
(defparameter *l12-list64-b* (loop for i below 64 collect (+ i 2)))
(defparameter *l12-list64-c* (loop for i below 64 collect (+ i 3)))
(defparameter *l12-list64-d* (loop for i below 64 collect (+ i 4)))
(defparameter *l12-list128*  (loop for i below 128 collect i))

(row12 "list12/small-set-ops-and-subsetp-key" 150
  (let ((u (union *l12-al12-a* *l12-al12-b* :key #'car :test #'eql))
        (n (intersection *l12-al12-a* *l12-al12-b* :key #'car :test #'eql))
        (d (set-difference *l12-al12-a* *l12-al12-b* :key #'car :test #'eql))
        (ni (nintersection (copy-list *l12-al12-a*) *l12-al12-b* :key #'car :test #'eql))
        (sb (if (subsetp *l12-sub12* *l12-al12-a* :key #'car :test #'eql) 1 0)))
    (logand #xffffff (+ (length u) (* 3 (length n)) (* 5 (length d)) (* 7 (length ni)) sb))))

(row12 "list12/medium-symbol-set-ops-ht-overhead" 150
  (let ((u1 (union *l12-sym20-a* *l12-sym20-b* :test #'eq))
        (i1 (intersection *l12-sym20-a* *l12-sym20-b* :test #'eql))
        (d1 (set-difference *l12-sym20-a* *l12-sym20-b* :test #'eq))
        (u2 (union *l12-str20-a* *l12-str20-b* :test #'string=))
        (i2 (intersection *l12-str20-a* *l12-str20-b* :test #'string=)))
    (logand #xffffff (+ (length u1) (length i1) (length d1) (length u2) (length i2)))))

(row12 "list12/tree-equal-custom-test-and-test-not" 150
  (let ((e1 (if (tree-equal *l12-tree-a* *l12-tree-b* :test #'string=) 1 0))
        (e2 (if (tree-equal *l12-tree-a* *l12-tree-b* :test #'equal) 2 0))
        (e3 (if (tree-equal *l12-tree-a* *l12-tree-b* :test-not #'string/=) 4 0)))
    (+ e1 e2 e3)))

(row12 "list12/subst-if-key-and-nsublis-string-eq" 80
  (let ((s1 (subst-if 999 (lambda (x) (and (integerp x) (evenp x))) *l12-ntree*
                      :key (lambda (n) (if (and (consp n) (integerp (car n))) (car n) nil))))
        (s2 (nsubst-if 777 (lambda (x) (and (integerp x) (oddp x))) (copy-tree *l12-ntree*)
                       :key (lambda (n) (if (and (consp n) (integerp (car n))) (car n) nil))))
        (s3 (nsublis *l12-salist24* (copy-tree *l12-tree-a*) :test #'equal))
        (s4 (nsublis *l12-salist24* (copy-tree *l12-tree-a*)
                     :test (lambda (a b) (and (stringp a) (stringp b) (string= a b))))))
    (logand #xffffff (+ (if (consp s1) 1 0) (if (consp s2) 2 0) (if (consp s3) 4 0) (if (consp s4) 8 0)))))

(row12 "list12/butlast-two-pass-and-4list-mapcan-mapl" 150
  (let ((b1 (butlast *l12-list128* 1))
        (b2 (butlast *l12-list128* 5))
        (acc 0))
    (declare (type fixnum acc))
    (mapl (lambda (a b c d)
            (setq acc (logand #xffffff (+ acc (the fixnum (car a)) (the fixnum (car b))
                                          (the fixnum (car c)) (the fixnum (car d))))))
          *l12-list64-a* *l12-list64-b* *l12-list64-c* *l12-list64-d*)
    (let ((mc (mapcan (lambda (a b c d)
                        (when (evenp a) (list (+ a b c d))))
                      *l12-list64-a* *l12-list64-b* *l12-list64-c* *l12-list64-d*)))
      (logand #xffffff (+ acc (length b1) (length b2) (length mc) (the fixnum (car mc)))))))

;;; ============================================================================
;;; 8. CLOS, Structs & Conditions (clos12/) — 6 rows
;;; ============================================================================

(defclass cl12-a ()
  ((x :initarg :x :initform 1 :accessor cl12-x)
   (y :initarg :y :initform 2 :accessor cl12-y)))
(defclass cl12-b ()
  ((x :initarg :x :initform 1 :accessor cl12-x)
   (z :initarg :z :initform 3 :accessor cl12-z)
   (w :initarg :w :initform 4 :accessor cl12-w)))
(defparameter *cl12-objs* (coerce (loop for i below 32 collect (make-instance 'cl12-a :x i :y (+ i 1))) 'simple-vector))

(defclass cl12-cls-slot ()
  ((a :initarg :a :initform 10)
   (b :initarg :b :initform 20)
   (c :initarg :c :initform 30)
   (shared :initarg :shared :initform 100 :allocation :class)))
(defparameter *cl12-dyn-inst* (make-instance 'cl12-cls-slot :a 1 :b 2 :c 3))
(defparameter *cl12-slot-names* #(a b c shared))

(defvar *cl12-counter* 0)
(defclass cl12-definit ()
  ((a :initarg :a :initform (incf *cl12-counter*) :accessor cl12-da)
   (b :initarg :b :initform 42 :accessor cl12-db)
   (c :initarg :c :initform 7 :accessor cl12-dc))
  (:default-initargs :b 99 :c 11))

(defstruct (cl12-lrec (:type list) :named) (a 1) (b 2) (c 3) (d 4) (e 5) (f 6))
(defstruct (cl12-vrec (:type vector) :named) (a 1) (b 2) (c 3) (d 4) (e 5) (f 6))

(define-condition cl12-note (condition)
  ((val :initarg :val :reader cl12-note-val)))
(define-condition cl12-other (condition) ())
(defparameter *cl12-cond* (make-condition 'cl12-note :val 7))

(row12 "clos12/change-class-with-initargs" 40
  (let ((objs *cl12-objs*) (acc 0))
    (declare (type simple-vector objs) (type fixnum acc))
    (dotimes (i 32 acc)
      (let ((o (svref objs i)))
        (change-class o 'cl12-b :z (+ i s) :w (+ i 2))
        (incf acc (+ (the fixnum (cl12-x o)) (the fixnum (cl12-z o))))
        (change-class o 'cl12-a :y (+ i 3))
        (incf acc (the fixnum (cl12-y o)))))))

(row12 "clos12/dynamic-slot-value-and-class-alloc" 200
  (let ((inst *cl12-dyn-inst*) (names *cl12-slot-names*) (acc 0))
    (declare (type simple-vector names) (type fixnum acc))
    (dotimes (i 128 acc)
      (let ((sn (svref names (logand i 3))))
        (setf (slot-value inst sn) (+ i s))
        (setq acc (logand #xffffff (+ acc (the fixnum (slot-value inst sn)))))))))

(row12 "clos12/make-instance-default-initargs-and-alt-keys" 100
  (let ((*cl12-counter* 0) (cls (find-class 'cl12-definit)) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 48 acc)
      (let ((o (cond ((zerop (mod i 3)) (make-instance 'cl12-definit :a i))
                     ((= (mod i 3) 1)   (make-instance 'cl12-definit :b (+ i 10)))
                     (t                 (make-instance cls :a i :c (+ i 20))))))
        (setq acc (logand #xffffff (+ acc (the fixnum (cl12-da o))
                                      (the fixnum (cl12-db o))
                                      (the fixnum (cl12-dc o)))))))))

(row12 "clos12/defstruct-list-and-named-vector" 200
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 64 acc)
      (let* ((lr (make-cl12-lrec :a i :e (+ i 4) :f (+ i 5)))
             (vr (make-cl12-vrec :a i :e (+ i 4) :f (+ i 5)))
             (lc (copy-cl12-lrec lr))
             (vc (copy-cl12-vrec vr)))
        (setf (cl12-lrec-f lc) (+ i s)
              (cl12-vrec-f vc) (+ i s 1))
        (when (and (cl12-lrec-p lc) (cl12-vrec-p vc))
          (setq acc (logand #xffffff (+ acc (the fixnum (cl12-lrec-e lc))
                                        (the fixnum (cl12-lrec-f lc))
                                        (the fixnum (cl12-vrec-e vc))
                                        (the fixnum (cl12-vrec-f vc))))))))))

(row12 "clos12/handler-bind-signal-and-restart-bind" 150
  (let ((cond-obj *cl12-cond*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 64 acc)
      (let ((r (block done
                 (restart-bind ((r12-use (lambda (v) (return-from done v)))
                                (r12-alt (lambda () (return-from done 0))))
                   (handler-bind ((cl12-other (lambda (c) (declare (ignore c)) nil))
                                  (cl12-note  (lambda (c)
                                                (incf acc (the fixnum (cl12-note-val c)))
                                                (when (zerop (logand i 7))
                                                  (let ((rst (find-restart 'r12-use)))
                                                    (when rst (invoke-restart rst (+ i 3))))))))
                     (signal cond-obj)
                     (+ i 1))))))
        (setq acc (logand #xffffff (+ acc (the fixnum r))))))))

(row12 "clos12/ignore-errors-and-check-type-loop" 200
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 128 acc)
      (let ((x (+ i s)))
        (let ((v (ignore-errors
                   (check-type x (integer 0 1000))
                   (assert (>= x 0))
                   (+ x 1))))
          (setq acc (logand #xffffff (+ acc (the fixnum v)))))))))

;;; ============================================================================
;;; 9. Hash Tables, Packages & Pathnames (hash12/) — 6 rows
;;; ============================================================================

(defparameter *h12-syms* (coerce (loop for i below 512 collect (make-symbol (format nil "H12S-~D" i))) 'simple-vector))
(defparameter *h12-strs* (coerce (loop for i below 512 collect (bstr12 (format nil "H12Key-~D" i))) 'simple-vector))
(defparameter *h12-conses* (coerce (loop for i below 256 collect (cons (svref *h12-strs* i) i)) 'simple-vector))

(defparameter *h12-ht-eq*
  (let ((ht (make-hash-table :test 'eq :size 300)))
    (dotimes (i 256 ht) (setf (gethash (svref *h12-syms* i) ht) (+ i 1)))))
(defparameter *h12-ht-equal*
  (let ((ht (make-hash-table :test 'equal :size 300)))
    (dotimes (i 256 ht) (setf (gethash (svref *h12-strs* i) ht) (+ i 10)))))

(defparameter *h12-sx-objs*
  (let* ((bv (make-array 64 :element-type 'bit :initial-element 1))
         (dbv (make-array 32 :element-type 'bit :displaced-to bv :displaced-index-offset 7)))
    (vector 'multiple-value-bind 'with-hash-table-iterator 'destructuring-bind 'restart-case
            (make-cp12-pt :x 11 :y 22) (make-cp12-node :val 33 :tag :z)
            dbv #C(1.5d0 -2.25d0))))

(defparameter *h12-pkg-u1* (or (find-package "R12-U1") (make-package "R12-U1" :use nil)))
(defparameter *h12-pkg-u2* (or (find-package "R12-U2") (make-package "R12-U2" :use nil)))
(defparameter *h12-pkg-work* (or (find-package "R12-WORK") (make-package "R12-WORK" :use (list *h12-pkg-u1* *h12-pkg-u2*))))
(dotimes (i 32)
  (export (intern (format nil "U1-S~D" i) *h12-pkg-u1*) *h12-pkg-u1*)
  (export (intern (format nil "U2-S~D" i) *h12-pkg-u2*) *h12-pkg-u2*))
(defparameter *h12-pkg-names* (coerce (loop for i below 32 collect (bstr12 (format nil "W-S~D" i))) 'simple-vector))
(defparameter *h12-pkg-imp* (or (find-package "R12-IMP") (make-package "R12-IMP" :use nil)))

(setf (logical-pathname-translations "R12HOST")
      (list (list "**;*.*.*" "/tmp/r12root/**/*.*")))
(defparameter *h12-pn-big* (bstr12 "xxxx/usr/local/share/col/module/sub/file-alpha.lispzzzz"))
(defparameter *h12-lp-src* (logical-pathname "R12HOST:SRC;CORE;ARRAYS.LISP"))
(defparameter *h12-lp-from* (logical-pathname "R12HOST:**;*.*"))
(defparameter *h12-phys-to* (pathname "/tmp/r12out/**/*.*"))

(row12 "hash12/remhash-tombstone-churn-eq-eql-equalp" 60
  (let ((ht-eq (make-hash-table :test 'eq :size 128))
        (ht-eql (make-hash-table :test 'eql :size 128))
        (ht-ep (make-hash-table :test 'equalp :size 128))
        (syms *h12-syms*) (strs *h12-strs*) (acc 0))
    (declare (type simple-vector syms strs) (type fixnum acc))
    (dotimes (i 64)
      (setf (gethash (svref syms i) ht-eq) i
            (gethash i ht-eql) i
            (gethash (svref strs i) ht-ep) i))
    (dotimes (i 256 acc)
      (let ((add-i (+ i 64)) (del-i i))
        (remhash (svref syms del-i) ht-eq)
        (remhash del-i ht-eql)
        (remhash (svref strs del-i) ht-ep)
        (setf (gethash (svref syms add-i) ht-eq) add-i
              (gethash add-i ht-eql) add-i
              (gethash (svref strs add-i) ht-ep) add-i)
        (setq acc (logand #xffffff (+ acc (the fixnum (gethash (svref syms add-i) ht-eq 0))
                                      (the fixnum (gethash add-i ht-eql 0))
                                      (the fixnum (gethash (svref strs add-i) ht-ep 0)))))))))

(row12 "hash12/ht-growth-rehash-from-small" 40
  (let ((ht1 (make-hash-table :test 'equal :size 8))
        (ht2 (make-hash-table :test 'equalp :size 8))
        (cs *h12-conses*) (strs *h12-strs*) (acc 0))
    (declare (type simple-vector cs strs) (type fixnum acc))
    (dotimes (i 192)
      (setf (gethash (svref cs i) ht1) i
            (gethash (svref strs i) ht2) (+ i 1)))
    (dotimes (i 64 acc)
      (setq acc (logand #xffffff (+ acc (the fixnum (gethash (svref cs i) ht1 0))
                                    (the fixnum (gethash (svref strs i) ht2 0))))))))

(row12 "hash12/maphash-named-fn-and-ht-iterator" 150
  (let ((acc 0))
    (declare (type fixnum acc))
    (let ((fn (lambda (k v) (declare (ignore k)) (setq acc (logand #xffffff (+ acc (the fixnum v)))))))
      (maphash fn *h12-ht-eq*)
      (maphash fn *h12-ht-equal*))
    (with-hash-table-iterator (nxt *h12-ht-equal*)
      (loop
        (multiple-value-bind (more k v) (nxt)
          (declare (ignore k))
          (unless more (return))
          (setq acc (logand #xffffff (+ acc (the fixnum v)))))))
    acc))

(row12 "hash12/sxhash-symbols-structs-and-disp-vecs" 250
  (let ((objs *h12-sx-objs*) (hacc 0))
    (declare (type simple-vector objs) (type fixnum hacc))
    (dotimes (i 128)
      (setq hacc (logand #xffffff (logxor hacc (the fixnum (sxhash (svref objs (logand i 7))))))))
    (setq *adv-sink* hacc)
    (+ s 128)))

(row12 "hash12/pkg-import-export-unintern-and-do-symbols-multi" 40
  (let ((pw *h12-pkg-work*) (pi-pkg *h12-pkg-imp*) (nms *h12-pkg-names*) (acc 0))
    (declare (type simple-vector nms) (type fixnum acc))
    (dotimes (i 24)
      (let ((sym (intern (svref nms i) pw)))
        (export sym pw)
        (import sym pi-pkg)
        (unexport sym pw)
        (unintern sym pi-pkg)
        (unintern sym pw)
        (incf acc 1)))
    (do-symbols (sym pw) (declare (ignore sym)) (incf acc 1))
    (do-external-symbols (sym *h12-pkg-u1*) (declare (ignore sym)) (incf acc 2))
    (logand #xffffff acc)))

(row12 "hash12/parse-namestring-subrange-and-logical-translate" 100
  (let ((big *h12-pn-big*) (lp *h12-lp-src*) (lf *h12-lp-from*) (pt *h12-phys-to*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 16 acc)
      (multiple-value-bind (pn pos) (parse-namestring big nil *default-pathname-defaults* :start 4 :end 51)
        (declare (ignore pos))
        (let ((tr (translate-pathname lp lf pt)))
          (setq acc (logand #xffffff (+ acc (length (pathname-type pn)) (length (pathname-name pn))
                                        (length (pathname-name tr))
                                        (if (wild-pathname-p lf) 1 0)))))))))

;;; ============================================================================
;;; 10. Streams, Reader, Printer & Format (io12/) — 6 rows
;;; ============================================================================

(defparameter *io12-u8-backing*
  (let ((v (make-array 600 :element-type '(unsigned-byte 8))))
    (dotimes (i 600 v) (setf (aref v i) (logand (+ (* i 13) 7) 255)))))
(defparameter *io12-u8-disp-out* (make-array 512 :element-type '(unsigned-byte 8) :displaced-to *io12-u8-backing* :displaced-index-offset 20))
(defparameter *io12-u8-disp-in*  (make-array 512 :element-type '(unsigned-byte 8) :displaced-to (make-array 600 :element-type '(unsigned-byte 8)) :displaced-index-offset 20))
(defparameter *io12-char-sv* (coerce "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!?" 'simple-vector))
(defparameter *io12-tmp-bin* (adv12-tmp "binseq.dat"))
(defparameter *io12-tmp-txt* (adv12-tmp "peektxt.dat"))
(with-open-file (out *io12-tmp-txt* :direction :output :if-exists :supersede)
  (dotimes (i 16) (write-string "  alpha:beta  gamma:delta  " out)))

(defparameter *io12-dyn-str* (bstr12 "The quick brown fox jumps over the lazy dog 0123456789!"))
(defparameter *io12-read-str*
  (bstr12 "(#C(1.5d0 -2.25d0) #C(0.5 -0.25) #x1a2b #b101101 |Foo Bar| (a . b) #1=(x y) (#1# #1#))"))
(defparameter *io12-tree* '(alpha (beta (gamma (delta 1 2 3 4 5))) (epsilon 6 7 8 9 10)))
(defparameter *io12-items* '(alpha beta gamma delta epsilon zeta eta theta))
(defparameter *io12-f64-fmt* (let ((v (make-array 16 :element-type 'double-float)))
                               (dotimes (i 16 v) (setf (aref v i) (+ 1.25d0 (* 0.125d0 i))))))
(defparameter *io12-f32-fmt* (let ((v (make-array 16 :element-type 'single-float)))
                               (dotimes (i 16 v) (setf (aref v i) (float (+ 0.5f0 (* 0.0625f0 i)) 1f0)))))
(defparameter *io12-f64-small* (let ((v (make-array 16 :element-type 'double-float)))
                                 (dotimes (i 16 v) (setf (aref v i) (* 1.25d-7 (+ 1 i))))))

(row12 "io12/write-read-seq-disp-and-sv-bcast" 40
  (let ((path *io12-tmp-bin*) (dout *io12-u8-disp-out*) (din *io12-u8-disp-in*) (acc 0))
    (declare (type fixnum acc))
    (with-open-file (st path :direction :io :element-type '(unsigned-byte 8)
                             :if-exists :supersede :if-does-not-exist :create)
      (write-sequence dout st)
      (file-position st 0)
      (let ((n (read-sequence din st)))
        (incf acc (+ n (aref din 0) (aref din 511))))
      (let ((bcast (make-broadcast-stream st)))
        (write-sequence dout bcast)))
    (let ((s (with-output-to-string (out)
               (dotimes (i 8) (write-sequence *io12-char-sv* out)))))
      (logand #xffffff (+ acc (length s))))))

(row12 "io12/write-char-dyn-compound-and-peek-fd" 30
  (let* ((str *io12-dyn-str*)
         (n (length str))
         (out1 (make-string-output-stream))
         (bcast (make-broadcast-stream out1))
         (acc 0))
    (declare (type simple-base-string str) (type fixnum n acc))
    (let ((*standard-output* out1))
      (let ((syn (make-synonym-stream '*standard-output*)))
        (dotimes (r 6)
          (dotimes (i n)
            (let ((c (schar str i)))
              (write-char c bcast)
              (write-char c syn))))))
    (incf acc (length (get-output-stream-string out1)))
    (with-open-file (in *io12-tmp-txt* :direction :input)
      (dotimes (i 16)
        (let ((c1 (peek-char t in nil nil)))
          (when c1 (incf acc (char-code c1))))
        (let ((c2 (read-char in nil nil)))
          (when c2 (unread-char c2 in) (read-char in nil nil)))
        (let ((c3 (peek-char #\: in nil nil)))
          (when c3 (incf acc (char-code c3)) (read-char in nil nil)))))
    (logand #xffffff acc)))

(row12 "io12/read-complex-float-escaped-sym-and-sharp-eq" 80
  (let ((s *io12-read-str*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 8 acc)
      (let ((form (read-from-string s)))
        (setq acc (logand #xffffff
                          (+ acc (truncate (realpart (first form)))
                             (third form) (fourth form)
                             (length (symbol-name (fifth form)))
                             (if (eq (first (eighth form)) (second (eighth form))) 1 0))))))))

(row12 "io12/write-princ-to-string-radix-base-and-str" 100
  (let ((acc 0) (tr *io12-tree*) (str *io12-dyn-str*))
    (declare (type fixnum acc))
    (dotimes (i 16 acc)
      (let* ((n (+ 1000 (* i 73) s))
             (s1 (write-to-string n :base 16 :radix t))
             (s2 (write-to-string tr :length 4 :level 3))
             (s3 (princ-to-string str))
             (s4 (let ((*print-base* 8) (*print-radix* t)) (prin1-to-string n))))
        (setq acc (logand #xffffff (+ acc (sdigest12 s1) (sdigest12 s2) (length s3) (sdigest12 s4))))))))

(row12 "io12/format-colon-d-p-and-pprint-directives" 80
  (let ((items *io12-items*) (acc 0))
    (declare (type fixnum acc))
    (dotimes (i 12 acc)
      (let* ((n (+ 123456 (* i 97) s))
             (s1 (format nil "~12:D item~:P (~@D, ~8,'0X, ~8,'0B)" n (- i 5) n (logand n 255)))
             (s2 (let ((*print-pretty* t) (*print-right-margin* 40))
                   (format nil "~<(~;~@{~W~^ ~_~}~;)~:>" items))))
        (setq acc (logand #xffffff (+ acc (sdigest12 s1) (sdigest12 s2))))))))

(row12 "io12/format-f32-highprec-f-width-e-and-g" 60
  (let ((df *io12-f64-fmt*) (sf *io12-f32-fmt*) (sm *io12-f64-small*))
    (let ((out (with-output-to-string (st)
                 (dotimes (i 16)
                   (format st "~12,8F ~12,4,2E ~10,4G ~8,4F~%"
                           (aref df i) (aref sm i) (aref df i) (aref sf i))))))
      (sdigest12 out))))

;;; ============================================================================
;;; 11. Loop & Eval/JIT (eval12/) — 4 rows
;;; ============================================================================

(defparameter *e12-plist*
  (loop for i below 64 append (list (intern (format nil "K~D" i) "KEYWORD") (+ i 10))))
(defparameter *e12-alist*
  (loop for i below 64 collect (cons i (+ (* i 3) 5))))
(defparameter *e12-sp* 0)

(row12 "eval12/loop-by-cddr-hash-kv-and-multi-pkg-syms" 150
  (let ((s1 (loop for (k v) on *e12-plist* by #'cddr
                  when (and k (evenp (the fixnum v))) sum (the fixnum v)))
        (s2 (loop for (a . b) in *e12-alist*
                  when (evenp (the fixnum a)) sum (the fixnum b)
                  and maximize (the fixnum b) into mx
                  and minimize (the fixnum b) into mn
                  finally (return (+ mx mn))))
        (s3 (loop for k being the hash-keys of *h12-ht-eq* using (hash-value v)
                  sum (the fixnum v)))
        (s4 (loop for sym being the symbols of *h12-pkg-work* count sym)))
    (logand #xffffff (+ s1 s2 s3 s4))))

(row12 "eval12/eval-let-with-function-lambda-and-loop" 40
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 12 acc)
      (let ((r1 (eval `(let ((xs '(,i ,(+ i 1) ,(+ i 2) ,(+ i 3))))
                         (reduce #'+ (mapcar #'1+ xs)))))
            (r2 (eval `(let ((k ,(+ i s)))
                         (funcall (lambda (x) (+ x k)) 7))))
            (r3 (eval `(loop for j below 16 sum (+ j ,i)))))
        (setq acc (logand #xffffff (+ acc (the fixnum r1) (the fixnum r2) (the fixnum r3))))))))

(row12 "eval12/eval-alternating-loops-and-setf-places" 40
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 12 acc)
      (let ((r1 (eval (if (evenp i)
                          `(let ((sum 0))
                             (dotimes (j 16 sum) (setq sum (+ sum j ,i))))
                          `(let ((sum 0))
                             (dolist (x '(1 2 3 4 5 6 7 8) sum) (setq sum (+ sum x ,i)))))))
            (r2 (eval `(let ((x ,(+ (* i 17) s)))
                         (setf (ldb (byte 8 4) x) 5)
                         x)))
            (r3 (eval `(progv '(*e12-sp*) (list ,(+ i s))
                         (catch 'e12-c
                           (unwind-protect (throw 'e12-c (+ *e12-sp* 9))
                             (setq *e12-sp* 0)))))))
        (setq acc (logand #xffffff (+ acc (the fixnum r1) (the fixnum r2) (the fixnum r3))))))))

(row12 "eval12/compile-alternating-small-lambdas-with-let" 30
  (let ((acc 0))
    (declare (type fixnum acc))
    (dotimes (i 8 acc)
      (let* ((f1 (compile nil `(lambda (x)
                                 (let ((y (+ x ,(+ i s))))
                                   (if (> y 10) (* y 2) (- y 1))))))
             (f2 (compile nil `(lambda (a b) (+ (* a 3) b ,i)))))
        (setq acc (logand #xffffff (+ acc (the fixnum (funcall f1 12))
                                      (the fixnum (funcall f2 5 7)))))))))

;;; ============================================================================
;;; Runner
;;; ============================================================================

(dolist (entry (reverse *adv-benches*))
  (adv-run (car entry) (cdr entry)))
