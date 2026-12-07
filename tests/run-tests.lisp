;;;; Come On Lisp — Comprehensive ANSI Common Lisp Test Suite
;;;; Runs identically on COL (col.core / col2.core) and SBCL!

(in-package #:cl-user)

(defvar *test-pass* 0)
(defvar *test-fail* 0)
(defvar *test-failures* nil)

(defmacro deftest (name &body body)
  `(progn
     (handler-case
         (progn
           ,@body
           (incf *test-pass*))
       (error (e)
         (incf *test-fail*)
         (push (cons ',name e) *test-failures*)
         (format t "~&  [FAIL] ~A: ~A~%" ',name e)
         (finish-output)))))

(defmacro check (expr)
  `(unless ,expr
     (error "Assertion failed: ~S" ',expr)))

(defmacro check= (a b)
  (let ((va (gensym)) (vb (gensym)))
    `(let ((,va ,a) (,vb ,b))
       (unless (equal ,va ,vb)
         (error "Expected ~S = ~S, got ~S vs ~S" ',a ',b ,va ,vb)))))

(defmacro check-equalp (a b)
  (let ((va (gensym)) (vb (gensym)))
    `(let ((,va ,a) (,vb ,b))
       (unless (equalp ,va ,vb)
         (error "Expected (EQUALP ~S ~S), got ~S vs ~S" ',a ',b ,va ,vb)))))

(format t "~&============================================================~%")
(format t " Come On Lisp — Comprehensive ANSI CL Test Suite~%")
(format t "============================================================~%")
(finish-output)

;;; ----------------------------------------------------------------------------
;;; 1. Control Flow & Binding Forms
;;; ----------------------------------------------------------------------------
(deftest control-conditionals
  (check= (if t 1 2) 1)
  (check= (if nil 1 2) 2)
  (check= (if nil 1) nil)
  (check= (cond (nil 1) ((= 2 2) 2) (t 3)) 2)
  (check= (cond ((+ 1 2))) 3)
  (check= (case 'b (a 1) ((b c) 2) (otherwise 3)) 2)
  (check= (case 'z (a 1) (otherwise 99)) 99)
  (check= (ecase 2 (1 :one) (2 :two)) :two)
  (check= (when t 1 2 3) 3)
  (check= (when nil 1 2 3) nil)
  (check= (unless nil 1 2 3) 3)
  (check= (unless t 1 2 3) nil)
  (check= (and 1 2 3) 3)
  (check= (and 1 nil 3) nil)
  (check= (and) t)
  (check= (or nil nil 42 99) 42)
  (check= (or) nil)
  (check= (prog1 10 20 30) 10)
  (check= (prog2 10 20 30) 20))

(deftest control-let-and-places
  (let ((x 1) (y 2))
    (check= (+ x y) 3)
    (psetq x (+ y 10) y (+ x 10))
    (check= x 12)
    (check= y 11)
    (rotatef x y)
    (check= x 11)
    (check= y 12)
    (check= (shiftf x y 99) 11)
    (check= x 12)
    (check= y 99)
    (incf x 5)
    (decf y 9)
    (check= x 17)
    (check= y 90))
  (let* ((a 10) (b (+ a 5)) (c (* b 2)))
    (check= c 30)))

(deftest control-block-tagbody-do
  (check= (block b 1 (return-from b 42) 2) 42)
  (let ((acc nil) (i 0))
    (tagbody
     top
       (when (>= i 5) (go done))
       (push i acc)
       (incf i)
       (go top)
     done)
    (check= (nreverse acc) '(0 1 2 3 4)))
  (check= (do ((i 0 (1+ i)) (s 0 (+ s i)))
              ((= i 10) s))
          45)
  (check= (do* ((i 1 (1+ i)) (sq (* i i) (* i i)) (acc nil (cons sq acc)))
               ((> i 4) (nreverse acc)))
          '(4 9 16 25))
  (let ((s 0))
    (dotimes (i 10) (incf s i))
    (check= s 45))
  (let ((s 0))
    (dolist (x '(10 20 30)) (incf s x))
    (check= s 60)))

;;; ----------------------------------------------------------------------------
;;; 2. Functions, Lambda Lists, Closures & Deep Tail-Call Optimization
;;; ----------------------------------------------------------------------------
(defun %test-ll (a &optional (b 10 bp) &rest r &key (k 20 kp) (m 30) &allow-other-keys)
  (list a b bp r k kp m))

(deftest functions-lambda-lists
  (check= (%test-ll 1) '(1 10 nil nil 20 nil 30))
  (check= (%test-ll 1 2) '(1 2 t nil 20 nil 30))
  (check= (%test-ll 1 2 :k 99 :extra 7) '(1 2 t (:k 99 :extra 7) 99 t 30))
  (check= (funcall (lambda (a b &aux (c (+ a b))) (* c 2)) 3 4) 14)
  (check= (apply #'+ 1 2 '(3 4 5)) 15)
  (check= (apply (lambda (a b c d e f g h) (+ a b c d e f g h)) '(1 2 3 4 5 6 7 8)) 36)
  (dotimes (n 9)
    (let ((args (loop for i below n collect i)))
      (check= (multiple-value-list (apply 'values args)) args)
      (check= (multiple-value-list (apply #'values :first args)) (cons :first args))))
  (check (handler-case (progn (apply #'list 1 '(2 . 3)) nil) (type-error () t)))
  (check (handler-case (progn (apply #'+ 1 '(2 . 3)) nil) (type-error () t)))
  (check (handler-case (progn (apply #'list 1 2 #()) nil) (type-error () t)))
  (let ((args (make-list (1- call-arguments-limit) :initial-element 1)))
    (check= (apply #'+ 0 (cdr args)) (- call-arguments-limit 2))
    (check (handler-case (progn (apply #'+ 0 args) nil) (program-error () t)))
    (check= (apply (lambda (&rest xs) (length xs)) args) (length args))
    (check (handler-case (progn (apply #'list 0 args) nil) (program-error () t))))
  (flet ((rest-count (a &optional b c &rest xs)
           (declare (ignore a b c))
           (length xs)))
    (check= (rest-count 0) 0)
    (check= (rest-count 0 1 2 3 4 5 6 7) 5))
  (let ((args (list 1 2 3)))
    (check= (apply (lambda (&rest xs) (rplacd xs nil) (length xs)) args) 1)
    (check= args '(1 2 3)))
  (let ((args (list 1 2 3)))
    (rplaca args :changed)
    (check= (multiple-value-list (apply #'values 0 args)) '(0 :changed 2 3))
    (rplacd args (list 4))
    (check= (multiple-value-list (apply #'values 0 args)) '(0 :changed 4)))
  (check (handler-case (progn (multiple-value-call #'+ (values :bad)) nil) (type-error () t)))
  (check= (multiple-value-call #'+ (values most-positive-fixnum 1) (values 1/2))
          (+ most-positive-fixnum 3/2))
  (check= (multiple-value-call #'list (values (floor 9 2)) (values) (values 1 2)) '(4 1 2))
  (check= (multiple-value-call #'list (floor 9 2) (values 1 2)) '(4 1 1 2))
  (check= (funcall (complement #'evenp) 3) t)
  (check= (funcall (constantly 77) 1 2 3) 77))

(deftest functions-closures-and-flet-labels
  ;; Mutable shared closure state
  (let* ((make-counter (lambda (start)
                         (let ((n start))
                           (cons (lambda () (incf n))
                                 (lambda (v) (setq n v))))))
         (c (funcall make-counter 10)))
    (check= (funcall (car c)) 11)
    (check= (funcall (car c)) 12)
    (funcall (cdr c) 100)
    (check= (funcall (car c)) 101))
  ;; Loop-captured closures (fresh binding per iteration)
  (let ((fns nil))
    (dotimes (i 5)
      (let ((k i))
        (push (lambda () (* k k)) fns)))
    (check= (mapcar #'funcall (nreverse fns)) '(0 1 4 9 16)))
  ;; FLET & LABELS mutual recursion
  (check= (flet ((f (x) (+ x 1)))
            (flet ((f (x) (* (f x) 10)))
              (f 4)))
          50)
  (check= (labels ((my-even (n) (if (= n 0) t (my-odd (1- n))))
                   (my-odd  (n) (if (= n 0) nil (my-even (1- n)))))
            (list (my-even 100) (my-odd 100) (my-odd 99)))
          '(t nil t)))

(defun %tco-sum (n acc)
  (declare (type fixnum n acc))
  (if (= n 0)
      acc
      (%tco-sum (- n 1) (+ acc n))))

(deftest functions-tco-million-frames
  (check= (%tco-sum 1000000 0) 500000500000))

;;; ----------------------------------------------------------------------------
;;; 3. Multiple Values
;;; ----------------------------------------------------------------------------
(deftest multiple-values
  (check= (multiple-value-list (values)) nil)
  (check= (multiple-value-list (values 1)) '(1))
  (check= (multiple-value-list (values 1 2 3 4)) '(1 2 3 4))
  (check= (multiple-value-list (values 1 2 3 4 5 6 7 8)) '(1 2 3 4 5 6 7 8))
  (check= (multiple-value-list (values-list '(10 20 30 40 50 60))) '(10 20 30 40 50 60))
  (check= (multiple-value-bind (a b c d e f) (values 1 2 3 4 5)
            (list a b c d e f))
          '(1 2 3 4 5 nil))
  (check= (multiple-value-call #'list (values 1 2) 3 (values 4 5 6))
          '(1 2 3 4 5 6))
  (check= (multiple-value-list
           (multiple-value-prog1 (values 'a 'b 'c 'd 'e)
             (values 1 2 3)))
          '(a b c d e))
  (let ((x 0) (y 0) (z 0))
    (multiple-value-setq (x y z) (values 7 8 9))
    (check= (list x y z) '(7 8 9)))
  (check= (nth-value 0 (values :a :b :c :d :e)) :a)
  (check= (nth-value 4 (values :a :b :c :d :e)) :e)
  (check= (nth-value 9 (values :a :b)) nil)
  ;; High-register-pressure multiple-value-call (exercises x8..x13 allocation)
  (let* ((fn (compile nil '(lambda (f a b c d e g h)
                             (let ((v1 (values a b))
                                   (v2 (values c d)))
                               (list v1 v2
                                     (multiple-value-call f
                                       (values a b)
                                       (values c d)
                                       (values e g)
                                       (values h (+ a b) (+ c d) (+ e g)))))))))
    (check= (funcall fn #'list 1 2 3 4 5 6 7)
            '(1 3 (1 2 3 4 5 6 7 3 7 11)))))

;;; ----------------------------------------------------------------------------
;;; 4. Dynamic Bindings, CATCH/THROW, UNWIND-PROTECT & Non-Local Exits
;;; ----------------------------------------------------------------------------
(defvar *dyn-a* :outer-a)
(defvar *dyn-b* :outer-b)

(deftest dynamic-bindings-and-unwind
  (check= *dyn-a* :outer-a)
  (let ((*dyn-a* :inner-a))
    (check= *dyn-a* :inner-a)
    (check= (progv '(*dyn-a* *dyn-b*) '(:p-a :p-b)
              (list *dyn-a* *dyn-b*))
            '(:p-a :p-b))
    (check= *dyn-a* :inner-a)
    (check= *dyn-b* :outer-b))
  (check= *dyn-a* :outer-a)
  ;; Catch/throw + unwind-protect + dynamic binding restoration
  (let ((log nil))
    (let ((res (catch 'tag
                 (let ((*dyn-a* :during-catch))
                   (unwind-protect
                       (progn
                         (push *dyn-a* log)
                         (throw 'tag :thrown-val))
                     (push (list :cleanup *dyn-a*) log))))))
      (check= res :thrown-val)
      (check= *dyn-a* :outer-a)
      (check= (nreverse log) '(:during-catch (:cleanup :during-catch)))))
  ;; Non-local return-from through closure + unwind-protect
  (let ((cleaned nil))
    (let ((res (block out
                 (unwind-protect
                     (funcall (lambda () (return-from out :escaped)))
                   (setq cleaned t)))))
      (check= res :escaped)
      (check= cleaned t)))
  ;; Multiple values preserved across non-local return-from, catch/throw, and unwind-protect
  (check= (multiple-value-list
           (block out
             (funcall (lambda () (return-from out (values 1 2 3))))))
          '(1 2 3))
  (check= (multiple-value-list
           (block out
             (funcall (lambda () (return-from out (values))))))
          '())
  (check= (multiple-value-list
           (block out
             (funcall (lambda () (return-from out (values 'a 'b 'c 'd 'e 'f))))))
          '(a b c d e f))
  (check= (multiple-value-list
           (block out
             (funcall (lambda () (return-from out (truncate 17 5))))))
          '(3 2))
  (check= (multiple-value-list
           (catch 'k
             (funcall (lambda () (throw 'k (values 10 20 30 40 50))))))
          '(10 20 30 40 50))
  (check= (multiple-value-list
           (catch 'k
             (funcall (lambda () (throw 'k (values))))))
          '())
  (check= (multiple-value-list
           (block out
             (unwind-protect
                 (funcall (lambda () (return-from out (values 'x 'y 'z 'w 'v))))
               (values 9 8 7))))
          '(x y z w v))
  (check= (multiple-value-list
           (catch 'k
             (unwind-protect
                 (funcall (lambda () (throw 'k (values 'p 'q 'r))))
               (values 1 2 3 4 5))))
          '(p q r))
  (check= (multiple-value-bind (a b c)
              (block out
                (funcall (lambda () (return-from out (values 11 22 33))))
                99)
            (list a b c))
          '(11 22 33)))

;;; ----------------------------------------------------------------------------
;;; 5. Full Numeric Tower (Fixnums, Bignums, Ratios, Floats, Complex, Bitwise)
;;; ----------------------------------------------------------------------------
(defun %fact (n)
  (if (<= n 1) 1 (* n (%fact (1- n)))))

(deftest numbers-bignums-and-fixnums
  (check= (+ 1 2 3 4 5) 15)
  (check= (- 10 3 2) 5)
  (check= (- 5) -5)
  (check= (* 2 3 4 5) 120)
  (check= (* most-positive-fixnum 2) (+ most-positive-fixnum most-positive-fixnum))
  (check= (- (+ most-positive-fixnum 1000) 1000) most-positive-fixnum)
  (let ((f50 (%fact 50)))
    (check= f50 30414093201713378043612608166064768844377641568960512000000000000)
    (check= (/ f50 (%fact 49)) 50)
    (check= (mod f50 47) 0)
    (check= (mod f50 97) 65))
  (check= (expt 2 100) 1267650600228229401496703205376)
  (check= (isqrt 100000000000000000000) 10000000000)
  (let* ((root (expt -3 101))
         (square (* root root)))
    (check (< root most-negative-fixnum))
    (check (> most-negative-fixnum root))
    (check (< most-positive-fixnum square))
    (check= (isqrt (1- square)) (1- (- root)))
    (check= (isqrt (1+ square)) (- root)))
  (dolist (bits '(63 64 127 128 511))
    (let* ((n (1- (ash 1 bits)))
           (square (* n n)))
      (check= (isqrt (1- square)) (1- n))
      (check= (isqrt square) n)
      (check= (multiple-value-list (floor (1- square) n))
              (list (1- n) (1- n)))
      (check= (logcount (logand (ash n -63) n)) (- bits 63))))
  (check= (gcd 48 180) 12)
  (check= (lcm 12 18) 36)
  (check= (multiple-value-list (floor -7 3)) '(-3 2))
  (check= (multiple-value-list (ceiling -7 3)) '(-2 -1))
  (check= (multiple-value-list (truncate -7 3)) '(-2 -1))
  (check= (mod -7 3) 2)
  (check= (rem -7 3) -1))

(deftest numeric-projection-boundaries
  (dolist (x (list 0d0 -0d0 least-positive-double-float
                   least-positive-normalized-double-float most-positive-double-float))
    (check= (denominator (rational x)) (denominator (funcall (symbol-function 'rational) x)))
    (check= (float (rationalize x) 1d0) (abs x)))
  (dolist (i '(0 1 2 3 8 15 16 9007199254740993 -9007199254740993))
    (check= (denominator (rational (/ (float i 1d0) 8d0)))
            (denominator (/ (rational (float i 1d0)) 8)))
    (check= (coerce (/ i 7) 'double-float)
            (float (funcall (symbol-function '/) i 7) 1d0)))
  (dolist (i '(0 1))
    (let ((x (- (float i 1d0))))
      (check= (float-sign (imagpart (sqrt x)))
              (float-sign (funcall (symbol-function 'imagpart)
                                   (funcall (symbol-function 'sqrt) x))))))
  (let ((z #c(0.5d0 -0.25d0)))
    (dotimes (i 2)
      (setq z (* z #c(1d0 1d0))))
    (check= z #c(0.5d0 1d0))
    (check= (realpart z) 0.5d0)
    (check= (imagpart z) 1d0)))

(deftest numbers-ratios-floats-complex-bitwise
  (check= (+ 1/3 1/6) 1/2)
  (check= (* 3/4 8/9) 2/3)
  (check= (- 5/6 1/2) 1/3)
  (check= (/ 2/3 4/9) 3/2)
  (check= (numerator 6/9) 2)
  (check= (denominator 6/9) 3)
  (check (< (abs (- (sin 0.0d0) 0.0d0)) 1d-12))
  (check (< (abs (- (cos 0.0d0) 1.0d0)) 1d-12))
  (check (< (abs (- (sqrt 2.0d0) 1.4142135623730951d0)) 1d-12))
  (check (< (abs (- (log (exp 2.5d0)) 2.5d0)) 1d-12))
  (let ((z1 (complex 3 4))
        (z2 (complex 1 -2)))
    (check= (+ z1 z2) #C(4 2))
    (check= (* z1 z2) #C(11 -2))
    (check (< (abs (- (abs z1) 5.0d0)) 1d-12)))
  ;; Bitwise
  (check= (logand #xF0F0 #xFF00) #xF000)
  (check= (logior #xF000 #x000F) #xF00F)
  (check= (logxor #xFF #x0F) #xF0)
  (check= (lognot 0) -1)
  (check= (ash 1 10) 1024)
  (check= (ash 1024 -3) 128)
  (check= (ash 1 80) (expt 2 80))
  (check= (ash (expt 2 80) -70) 1024)
  (check= (logcount #b10110110) 5)
  (check= (integer-length 255) 8)
  (check= (ldb (byte 4 4) #xAB) #xA)
  (check= (dpb #x5 (byte 4 4) #xAB) #x5B))

(deftest numbers-gcd-and-ratio-cancellation
  (let* ((factor (ash (+ (ash 1 137) 17) 71))
         (a (* factor (+ (ash 1 263) 7)))
         (b (* factor (+ (ash 1 263) 8))))
    (check= (gcd a (- b)) factor)
    (check= (gcd 0 (- a)) a)
    (check= (gcd a 7) (gcd (rem a 7) 7))
    (check= (gcd most-negative-fixnum) (- most-negative-fixnum)))
  (let* ((g (+ (ash 1 193) 1))
         (a (/ 1 (* 2 g)))
         (b (/ 1 (* 3 g))))
    (check= (+ a b) (/ 5 (* 6 g)))
    (check= (- a b) (/ 1 (* 6 g)))
    (check= (+ a (- a)) 0)
    (check= (- (+ a 1) a) 1))
  (dolist (i '(32 62 63 64 65 1024))
    (let ((p (ash 1 i)))
      (check= (integer-length p) (1+ i))
      (check= (integer-length (- p)) i)
      (check= (integer-length (- (1+ p))) (1+ i)))))

(deftest numbers-unit-float-rounding
  (check= (multiple-value-list (floor -1.25d0)) '(-2 0.75d0))
  (check= (multiple-value-list (ceiling 1.25f0)) '(2 -0.75f0))
  (check= (multiple-value-list (truncate -1.25f0)) '(-1 -0.25f0))
  (check= (multiple-value-list (round -2.5d0)) '(-2 -0.5d0))
  (check= (multiple-value-list (round -3.5d0)) '(-4 0.5d0))
  (check= (floor 4611686018427387904d0) 4611686018427387904)
  (check= (floor -4611686018427387904d0) -4611686018427387904)
  (check= (floor least-positive-double-float) 0)
  (check= (ceiling least-positive-double-float) 1))

(deftest numbers-print-round-trip
  (dolist (base '(2 3 10 16 36))
    (let ((*print-base* base) (*print-radix* t))
      (dolist (n (list 0 -1 most-negative-fixnum most-positive-fixnum
                       (- (expt 10 99)) (+ (expt 10 100) 3)))
        (check= (read-from-string (prin1-to-string n)) n))))
  (dolist (default '(single-float double-float))
    (let ((*read-default-float-format* default))
      (dolist (f (list 1d23 0.1d0 -0.0d0 least-positive-double-float
                       least-positive-normalized-double-float most-positive-double-float
                       1.0000001f0 -0.0f0 least-positive-single-float
                       least-positive-normalized-single-float most-positive-single-float))
        (check (eql f (read-from-string (prin1-to-string f))))))))

(deftest numbers-random-state-round-trip
  (let* ((a (make-random-state nil))
         (b (let ((*print-readably* t)) (read-from-string (prin1-to-string a)))))
    (dolist (limit (list 1 997 most-positive-fixnum (+ (ash 1 129) 23)
                         1.0d0 1.0f0))
      (dotimes (i 50)
        (let ((r (random limit a)))
          (check (<= 0 r))
          (check (< r limit))
          (check (eql r (random limit b))))))))

(deftest numbers-decimal-fast-paths
  (let* ((power (expt 10 10000))
         (n (+ power (expt 10 4300) 91))
         (s (princ-to-string (- n))))
    (check= (length s) 10002)
    (check= (read-from-string s) (- n)))
  (dolist (f (list -0.0d0 (- least-positive-double-float)
                   least-positive-double-float 1d23 0.1d0
                   9007199254740991d0 most-positive-double-float))
    (let ((r (read-from-string (prin1-to-string f))))
      (check (eql f r))
      (check= (float-sign f) (float-sign r))))
  (check= (multiple-value-list (read-from-string "x-0.5d0x" t nil :start 1 :end 7))
          '(-0.5d0 7))
  (let ((*readtable* (copy-readtable)))
    (set-macro-character #\3 (lambda (s ch) (declare (ignore s ch)) :digit))
    (check= (read-from-string "3.14159265358979d0") :digit)))

(deftest numbers-compiled-fast-paths
  (let ((fast (compile nil '(lambda (a b) (mod (* a b) 18446744073709551629)))))
    (dolist (a '(0 1 18446744073709551628 -18446744073709551628
                 2305843009213693952 18446744073709551631 5d0))
      (dolist (b '(0 -2349 7 4611686018427387903 2305843009213693952 1d0))
        (check= (funcall fast a b) (mod (* a b) 18446744073709551629)))))
  (let ((fast (compile nil '(lambda (x) (floor (* 1.25d0 x))))))
    (dolist (x (list -0.0d0 1 -33 least-negative-double-float
                     most-negative-fixnum most-positive-fixnum 7/13))
      (check= (multiple-value-list (funcall fast x))
              (multiple-value-list (funcall #'floor (* 1.25d0 x))))))
  (let ((fast (compile nil '(lambda (s) (values (random 377 s) (random 1.25d0 s)))))
        (a (make-random-state))
        (b (make-random-state)))
    (dotimes (i 100)
      (let* ((n (funcall #'random 377 a))
             (d (funcall #'random 1.25d0 a)))
        (check= (multiple-value-list (funcall fast b)) (list n d))))))

(deftest compiled-word-arithmetic
  (let ((shift (compile nil '(lambda (x n)
                               (declare (type (unsigned-byte 64) x) (fixnum n))
                               (logand #xffffffffffffffff (ash x n)))))
        (signed (compile nil '(lambda (x n)
                                (declare (type (signed-byte 64) x) (fixnum n))
                                (logand #xffffffffffffffff (ash x n)))))
        (shared (compile nil '(lambda (x)
                                (declare (integer x))
                                (let ((y (* x x))) (values (logand (+ y x) #xff) y))))))
    (dolist (n '(-128 -64 -63 -1 0 1 63 64 128))
      (check= (funcall shift #x8000000000000001 n)
              (ldb (byte 64 0) (ash #x8000000000000001 n)))
      (check= (funcall signed -4611686018427387905 n)
              (ldb (byte 64 0) (ash -4611686018427387905 n))))
    (check= (multiple-value-list (funcall shared #x10000000000000001))
            '(2 #x100000000000000020000000000000001))))

(deftest compiled-float-arithmetic
  (let ((mul (compile nil '(lambda (a b) (declare (double-float a b)) (* a b))))
        (div (compile nil '(lambda (a b) (declare (double-float a b)) (/ a b))))
        (stepper (compile nil '(lambda (x)
                                 (declare (single-float x))
                                 (dotimes (i 3 x) (setf x (+ (* x 2f0) 1f0)))))))
    (check (handler-case (progn (funcall mul most-positive-double-float 2d0) nil)
             (floating-point-overflow () t)))
    (check (handler-case (progn (funcall div 1d0 -0d0) nil)
             (division-by-zero () t)))
    (check= (funcall stepper 1f0) 15f0))
  (let ((f (compile nil '(lambda (a b)
                           (declare (double-float a b))
                           (multiple-value-bind (x y) (* a b) (list x y))))))
    (check= (funcall f 4d0 2d0) '(8d0 nil))))

(deftest compiled-loop-arithmetic
  (let ((offset (compile nil '(lambda (n)
                                (let ((s 3))
                                  (dotimes (i n s)
                                    (incf s most-positive-fixnum)
                                    (setq s (- s most-positive-fixnum -2)))))))
        (shift (compile nil '(lambda (x delta)
                               (declare (integer x) (fixnum delta))
                               (values (+ x delta) (- x delta)))))
        (products (compile nil '(lambda (a b c d)
                                  (declare (double-float a b c d))
                                  (- (* a b) (* c d))))))
    (check= (funcall offset 7) 17)
    (check= (multiple-value-list (funcall shift #x4000000000000000 1))
            '(#x4000000000000001 #x3fffffffffffffff))
    (check= (multiple-value-list (funcall shift (- (ash 1 63)) -1))
            '(-9223372036854775809 -9223372036854775807))
    (check= (funcall products 3d0 4d0 2d0 8d0) -4d0)
    (dolist (a (list 1d0 most-positive-double-float))
      (check (handler-case
                 (progn (funcall products a 2d0 most-positive-double-float 3d0) nil)
               (floating-point-overflow (c)
                 (equal (arithmetic-error-operands c)
                        (list most-positive-double-float (if (= a 1d0) 3d0 2d0)))))))))

(deftest compiled-numeric-arrays
  (let ((read-twice (compile nil '(lambda (a resize)
                                    (let ((first (row-major-aref a 1)))
                                      (funcall resize)
                                      (list first (row-major-aref a 1))))))
        (a (make-array '(2 2) :adjustable t :initial-element 7)))
    (check= (funcall read-twice a
                     (lambda ()
                       (adjust-array a '(2 2) :displaced-to #(10 11 12 13 14)
                                     :displaced-index-offset 1)))
            '(7 12)))
  (let ((read-at (compile nil '(lambda (a i j)
                                 (declare (optimize (safety 0)) (fixnum i j)
                                          (type (simple-array (signed-byte 64) (2 3)) a))
                                 (aref a i j)))))
    (let ((a (make-array '(2 3) :element-type '(signed-byte 64)
                         :initial-contents '((0 1 2) (3 -9223372036854775808 9223372036854775807)))))
      (check= (funcall read-at a 1 1) -9223372036854775808)
      (check= (funcall read-at a 1 2) 9223372036854775807)))
  (let ((f (compile nil '(lambda (x)
                           (declare (type (simple-array double-float (2 3)) x) (optimize (safety 0)))
                           (let ((x (make-array '(3 2) :initial-contents '((1 2) (3 4) (5 6)))))
                             (aref x 1 0))))))
    (check= (funcall f (make-array '(2 3) :element-type 'double-float)) 3))
  (let ((f (compile nil '(lambda (x n)
                           (declare (fixnum n) (optimize (safety 0)))
                           (dotimes (i n 7)
                             (locally (declare (type (simple-array fixnum (1 1)) x))
                               (return (aref x 0 0))))))))
    (check= (funcall f 0 0) 7)))

;;; ----------------------------------------------------------------------------
;;; 6. Conses & Lists
;;; ----------------------------------------------------------------------------
(deftest lists-operations
  (check= (append '(1 2) '(3 4) '(5)) '(1 2 3 4 5))
  (check= (reverse '(1 2 3 4)) '(4 3 2 1))
  (check= (nreverse (list 1 2 3 4)) '(4 3 2 1))
  (check= (member 'b '(a b c d)) '(b c d))
  (check= (assoc 'b '((a . 1) (b . 2) (c . 3))) '(b . 2))
  (check= (rassoc 2 '((a . 1) (b . 2) (c . 3))) '(b . 2))
  (check= (subst 'x 'b '(a (b c) (d b))) '(a (x c) (d x)))
  (check= (mapcar #'+ '(1 2 3) '(10 20 30)) '(11 22 33))
  (check= (mapcan (lambda (x) (if (evenp x) (list x (* x 10)) nil)) '(1 2 3 4))
          '(2 20 4 40))
  (check= (nth 2 '(a b c d)) 'c)
  (check= (nthcdr 2 '(a b c d)) '(c d))
  (check= (last '(a b c d)) '(d))
  (check= (butlast '(a b c d)) '(a b c))
  (check= (sort (copy-list (intersection '(1 2 3 4) '(3 4 5 6))) #'<) '(3 4))
  (check= (sort (copy-list (set-difference '(1 2 3 4) '(2 4))) #'<) '(1 3))
  (check= (subsetp '(1 3) '(1 2 3 4)) t)
  (check= (tree-equal '(1 (2 . 3) 4) '(1 (2 . 3) 4)) t))

;;; ----------------------------------------------------------------------------
;;; 7. Arrays, Specialized Vectors, Strings & Sequences
;;; ----------------------------------------------------------------------------
(deftest arrays-and-specialized-vectors
  ;; Simple vector
  (let ((v (make-array 5 :initial-element 0)))
    (dotimes (i 5) (setf (svref v i) (* i i)))
    (check= (svref v 4) 16))
  ;; Multi-dimensional array
  (let ((m (make-array '(3 4) :initial-element 0)))
    (setf (aref m 2 3) 99)
    (check= (aref m 2 3) 99)
    (check= (array-dimensions m) '(3 4))
    (check= (array-total-size m) 12))
  ;; Fill-pointer & vector-push-extend
  (let ((v (make-array 2 :fill-pointer 0 :adjustable t)))
    (dotimes (i 20) (vector-push-extend i v))
    (check= (length v) 20)
    (check= (aref v 19) 19))
  ;; Double-float specialized vector
  (let ((fv (make-array 4 :element-type 'double-float :initial-element 0.0d0)))
    (setf (aref fv 0) 1.5d0 (aref fv 3) 4.25d0)
    (check= (+ (aref fv 0) (aref fv 3)) 5.75d0))
  ;; Byte specialized vector
  (let ((bv (make-array 4 :element-type '(unsigned-byte 8) :initial-element 0)))
    (setf (aref bv 1) 255 (aref bv 2) 42)
    (check= (aref bv 1) 255)
    (check= (aref bv 2) 42))
  ;; Bit vector
  (let ((bits #*10110))
    (check= (length bits) 5)
    (check= (bit bits 0) 1)
    (check= (bit bits 1) 0)
    (check= (bit bits 3) 1)))

(deftest array-read-paths
  (let* ((ref (symbol-function 'aref))
         (backing (make-array 7 :adjustable t :initial-contents '(0 1 2 3 4 5 6)))
         (view (make-array 5 :displaced-to backing :displaced-index-offset 1))
         (nested (make-array '(2 2) :displaced-to view :displaced-index-offset 1)))
    (check= (funcall ref view 3) 4)
    (check= (funcall ref nested 1 1) 5)
    (check= (aref nested 1 1) 5)
    (adjust-array backing 7 :initial-contents '(7 8 9 10 11 12 13))
    (check= (funcall ref nested 1 1) 12)
    (check (handler-case (progn (funcall ref nested 0 2) nil)
             (type-error () t))))
  (let* ((backing (vector 0 1 2 3 4 5))
         (view (make-array 3 :displaced-to backing :displaced-index-offset 2))
         (matrix (make-array '(2 3) :initial-contents '((0 1 2) (3 4 5)))))
    (check= (aref view 2) 4)
    (check= (aref matrix 1 2) 5)
    (check (handler-case (progn (aref view 3) nil) (type-error () t)))
    (check (handler-case (progn (aref matrix -1 0) nil) (type-error () t))))
  (let* ((marker (list :element))
         (v (make-array 1025 :initial-element marker)))
    (check (every (lambda (elt) (eq marker elt)) v))))

(deftest packed-bit-operations
  (dolist (dims '(0 1 31 32 33 63 64 65 128 193 (3 43) ()))
    (let* ((a (make-array dims :element-type 'bit :initial-element 1))
           (b (make-array dims :element-type 'bit :initial-element 0))
           (out (make-array dims :element-type 'bit :initial-element 1))
           (n (array-total-size a)))
      (dotimes (i n)
        (setf (row-major-aref b i) (mod i 2)))
      (when (bit-vector-p b)
        (check= (count 1 b) (floor n 2))
        (check= (count 0 b) (ceiling n 2)))
      (let ((inverted (bit-not b)))
        (check (not (eq inverted b)))
        (check (eq (bit-xor a b t) a))
        (check-equalp inverted a))
      (dotimes (i n)
        (setf (row-major-aref a i) (mod (floor i 2) 2)))
      (loop for (op ref) in (list (list #'bit-and #'logand) (list #'bit-ior #'logior)
                                 (list #'bit-xor #'logxor) (list #'bit-eqv #'logeqv)
                                 (list #'bit-nand #'lognand) (list #'bit-nor #'lognor)
                                 (list #'bit-andc1 #'logandc1) (list #'bit-andc2 #'logandc2)
                                 (list #'bit-orc1 #'logorc1) (list #'bit-orc2 #'logorc2))
            do (check (eq (funcall op a b out) out))
               (dotimes (i n)
                 (check= (row-major-aref out i)
                         (logand 1 (funcall ref (mod (floor i 2) 2) (mod i 2))))))))
  #+col
  (let* ((backing (copy-seq #*1001011))
         (from (make-array 5 :element-type 'bit :displaced-to backing))
         (into (make-array 5 :element-type 'bit :displaced-to backing :displaced-index-offset 1)))
    (check (eq (bit-not from into) into))
    (check= backing #*1011011)))

(deftest strings-and-sequences
  (check (string= "hello" "hello"))
  (check (string-equal "HeLLo" "hello"))
  (check (string< "abc" "abd"))
  (check= (string-upcase "Hello, World!") "HELLO, WORLD!")
  (check= (string-downcase "Hello, World!") "hello, world!")
  (check= (string-trim '(#\Space #\Tab) "  hi there  ") "hi there")
  (check= (concatenate 'string "foo" "-" "bar") "foo-bar")
  (check= (subseq "abcdef" 1 4) "bcd")
  (check= (search "cde" "abcdef") 2)
  (check= (mismatch "abcdef" "abcxyz") 3)
  (check= (sort (list 5 1 4 2 3) #'<) '(1 2 3 4 5))
  (check-equalp (sort (vector 5 1 4 2 3) #'<) #(1 2 3 4 5))
  (check= (reduce #'+ '(1 2 3 4 5)) 15)
  (check= (reduce #'- '(10 3 2)) 5)
  (check= (remove 2 '(1 2 3 2 4)) '(1 3 4))
  (check= (remove-if #'oddp '(1 2 3 4 5 6)) '(2 4 6))
  (check= (substitute 9 2 '(1 2 3 2)) '(1 9 3 9))
  (check= (find-if #'evenp '(1 3 4 6)) 4)
  (check= (position #\l "hello") 2)
  (check= (count #\l "hello") 2)
  (check (every #'plusp '(1 2 3)))
  (check (some #'evenp '(1 3 4 5)))
  (check (notany #'minusp '(0 1 2)))
  (check= (map 'list #'* '(1 2 3) '(4 5 6)) '(4 10 18)))

(deftest string-and-vector-fast-paths
  (let ((a (make-string 17 :initial-element #\京))
        (b (make-string 18 :initial-element #\京)))
    (check= (char a 16) #\京)
    (check= (string< a b) 17)
    (check= (string< a b :end1 3 :start2 4) 3)
    (check (not (string< b a))))
  (let* ((s (make-array 15 :element-type 'base-char :initial-contents "abcdefghijklmno"))
         (copy (copy-seq s)))
    (check (string= s copy))
    (setf (char copy 7) #+col (code-char 232) #-col #\X)
    (check (not (string= s copy)))
    (check (string= s copy :end1 7 :end2 7)))
  (let ((s (make-array 12 :element-type 'character :initial-contents "abáaab京aabcz")))
    (check= (string-upcase s) "ABÁAAB京AABCZ")
    (check= (search "aab" s :start2 2) 3)
    (check= (search "aab" s :from-end t) 7))
  (let ((s (make-array 13 :element-type 'character :initial-contents "a[@Z~bxy{012q")))
    (check= (string-upcase s) "A[@Z~BXY{012Q")
    (check= s "a[@Z~bxy{012q"))
  (dolist (n '(0 1 16 64 65))
    (let* ((list (make-list n :initial-element :x))
           (vector (coerce list 'simple-vector)))
      (check= (length vector) n)
      (check (every (lambda (x) (eq x :x)) vector))))
  (let ((v (coerce '((2 . a) (1 . b) (2 . c) (0 . d) (1 . e)) 'simple-vector)))
    (check (eq v (stable-sort v #'< :key #'car)))
    (check-equalp v #((0 . d) (1 . b) (1 . e) (2 . a) (2 . c)))))

(deftest string-case-ranges
  (let* ((s (make-array 9 :element-type 'character :initial-contents "xáBC-2fOo"))
         (view (make-array 8 :element-type 'character :displaced-to s :displaced-index-offset 1
                            :fill-pointer 7)))
    (check= (string-capitalize s :start 1 :end 8) "xÁbc-2foo")
    (check= s "xáBC-2fOo")
    (check (eq (nstring-upcase view :start 0 :end 1) view))
    (check= s "xÁBC-2fOo")
    (check= (string-downcase view) "ábc-2fo"))
  (check= (string-upcase "á×÷京") "Á×÷京"))

;;; ----------------------------------------------------------------------------
;;; 8. Characters
;;; ----------------------------------------------------------------------------
(deftest characters
  (check= (char-code #\A) 65)
  (check= (code-char 65) #\A)
  (check (char= #\a #\a))
  (check (char-equal #\a #\A))
  (check (char< #\a #\b))
  (check= (char-upcase #\z) #\Z)
  (check= (char-downcase #\Z) #\z)
  (check (alpha-char-p #\m))
  (check (not (alpha-char-p #\5)))
  (check= (digit-char-p #\7) 7)
  (check= (digit-char-p #\F 16) 15)
  (check (upper-case-p #\Q))
  (check (lower-case-p #\q)))

;;; ----------------------------------------------------------------------------
;;; 9. Hash Tables
;;; ----------------------------------------------------------------------------
#+col
(defun %weak-test-entry (table root retain)
  (let ((key (list :key)) (value (list :value)))
    (setf (gethash key table) value)
    (case retain
      (:key (setf (svref root 0) key))
      (:value (setf (svref root 1) value))
      (:both (setf (svref root 0) key (svref root 1) value)))))

#+col
(deftest weak-hash-tables
  (check (null (col:hash-table-weakness (make-hash-table))))
  (dolist (mode '(:key :value :key-and-value :key-or-value))
    (dolist (retain '(nil :key :value :both))
      (let ((table (make-hash-table :test 'eq :weakness mode))
            (root (vector nil nil)))
        (check= (col:hash-table-weakness table) mode)
        (%weak-test-entry table root retain)
        (col:gc :full t)
        (let ((live (case mode
                      (:key (member retain '(:key :both)))
                      (:value (member retain '(:value :both)))
                      (:key-and-value (eq retain :both))
                      (:key-or-value retain))))
          (check= (hash-table-count table) (if live 1 0))
          (check= (loop for v being the hash-values of table collect v)
                  (if live '((:value)) nil))
          (with-hash-table-iterator (next table)
            (multiple-value-bind (found key value) (next)
              (check= found (not (null live)))
              (when found
                (check= key '(:key))
                (check= (gethash key table) value)
                (when (svref root 0) (check (eq key (svref root 0))))
                (when (svref root 1) (check (eq value (svref root 1))))
                (check (remhash key table))
                (check= (hash-table-count table) 0)))))))))

#+col
(defun %weak-test-chain (table root)
  (let ((next (list :next)))
    (setf (gethash (svref root 0) table) next
          (gethash next table) (list :end))))

#+col
(deftest weak-hash-conditional-edges
  (let ((table (make-hash-table :test 'eq :weakness :key))
        (root (vector (list :start))))
    (%weak-test-chain table root)
    (col:gc :full t)
    (check= (hash-table-count table) 2)
    (check= (gethash (gethash (svref root 0) table) table) '(:end))
    (setf (svref root 0) nil)
    (col:gc :full t)
    (check= (hash-table-count table) 0)))

#+col
(defun %weak-test-allocation-gc ()
  (let ((epoch (%gc-count)))
    (loop
      (let ((buffer (make-array 65536 :element-type '(unsigned-byte 8))))
        (unless (= epoch (%gc-count))
          (return buffer))))))

#+col
(defun %weak-test-replace-value (table key)
  (setf (gethash key table) (list :nursery-value))
  nil)

#+col
(deftest weak-hash-nursery
  (let ((table (make-hash-table :test 'eq :weakness :value))
        (key (list :old-key)))
    (setf (gethash key table) :immediate)
    (col:gc :full t)
    ;; The first allocation-triggered collection starts the nursery.
    (%weak-test-allocation-gc)
    (%weak-test-replace-value table key)
    (%weak-test-allocation-gc)
    (check= (hash-table-count table) 0)
    (check (not (nth-value 1 (gethash key table))))))

(defvar *signal-init-count* 0)

(define-condition signal-default-probe (simple-condition)
  ((observed :initform (incf *signal-init-count*) :reader signal-default-observed)))

(deftest signal-literal-constructor
  (let ((*signal-init-count* 0)
        (seen nil))
    (check (null (signal 'signal-default-probe :format-control "probe")))
    (check= *signal-init-count* 1)
    (handler-bind ((simple-condition (lambda (c) (setq seen c))))
      (signal 'simple-condition :format-control "literal"))
    (check= (simple-condition-format-control seen) "literal")
    (check= (simple-condition-format-arguments seen) nil)
    (handler-bind ((signal-default-probe (lambda (c) (setq seen c))))
      (signal 'signal-default-probe :format-control "probe"))
    (check= (signal-default-observed seen) 2)))

#+col
(deftest weak-hash-clear-after-growth
  (let ((table (make-hash-table :weakness :key)))
    (dotimes (i 128) (setf (gethash i table) i))
    (check= (hash-table-count table) 128)
    (with-hash-table-iterator (next table)
      (let ((count 0))
        (loop
          (multiple-value-bind (found key value) (next)
            (unless found (return))
            (check= key value)
            (incf count)))
        (check= count 128)))
    (clrhash table)
    (check= (hash-table-count table) 0)
    (check (not (nth-value 1 (gethash 127 table))))))

(deftest decode-gregorian-calendar
  (check= (multiple-value-list (decode-universal-time 0 1))
          '(0 0 23 31 12 1899 6 nil 1))
  (check= (encode-universal-time 0 0 23 31 12 1899 1) 0)
  (check= (multiple-value-list (decode-universal-time (* 1000000000000 146097 86400) 0))
          '(0 0 0 1 1 400000000001900 0 nil 0))
  (dolist (date '((28 2 1900) (29 2 2000) (1 3 2100) (29 2 2400)))
    (destructuring-bind (day month year) date
      (let ((time (encode-universal-time 59 58 23 day month year 0)))
        (check= (subseq (multiple-value-list (decode-universal-time time 0)) 0 6)
                (list 59 58 23 day month year))))))

(deftest hash-string-representations
  (let ((table (make-hash-table :test 'equal)))
    (dotimes (i 128)
      (let* ((base (format nil "Test key ~D" i))
             (wide (make-array (length base) :element-type 'character :initial-contents base))
             (displaced (make-array (length base) :element-type 'character :displaced-to wide)))
        (check= (sxhash base) (sxhash wide))
        (check= (sxhash base) (sxhash displaced))
        (setf (gethash base table) i)
        (check= (gethash wide table) i)
        (check= (gethash displaced table) i)))))

(deftest hash-tables
  (let ((ht (make-hash-table :test 'equal)))
    (dotimes (i 1500)
      (setf (gethash (format nil "k~D" i) ht) (* i 3)))
    (check= (hash-table-count ht) 1500)
    (check= (gethash "k0" ht) 0)
    (check= (gethash "k999" ht) 2997)
    (check= (gethash "missing" ht :nope) :nope)
    (remhash "k500" ht)
    (check= (hash-table-count ht) 1499)
    (multiple-value-bind (val present) (gethash "k500" ht)
      (check= val nil)
      (check= present nil))
    (let ((sum 0))
      (maphash (lambda (k v) (declare (ignore k)) (incf sum v)) ht)
      (check= sum (- (* 3 (/ (* 1499 1500) 2)) 1500)))
    (clrhash ht)
    (check= (hash-table-count ht) 0)))

(deftest string-and-bignum-hash-keys
  (let* ((wide (make-array 6 :element-type 'character :initial-contents "_ABC!_"))
         (view (make-array 4 :element-type 'character :displaced-to wide :displaced-index-offset 1
                            :fill-pointer 3))
         (base (make-array 3 :element-type 'base-char :initial-contents "ABC"))
         (same (make-array 3 :element-type 'character :initial-contents "ABC"))
         (equal (make-hash-table :test 'equal))
         (equalp (make-hash-table :test 'equalp)))
    (check= (sxhash base) (sxhash view))
    (check= (sxhash base) (sxhash same))
    (setf (gethash view equal) 1
          (gethash "Ábc" equalp) 2)
    (check= (gethash base equal) 1)
    (check= (gethash "áBC" equalp) 2)
    (check= (gethash #(#\á #\B #\C) equalp) 2)
    (check (remhash #(#\Á #\b #\c) equalp))
    (check= (hash-table-count equalp) 0))
  (let ((ht (make-hash-table))
        (base (expt 2 95)))
    (setf (gethash (+ base 13) ht) :positive
          (gethash (- -13 base) ht) :negative)
    (check= (gethash (+ base 13) ht) :positive)
    (check= (gethash (- -13 base) ht) :negative)))

;;; ----------------------------------------------------------------------------
;;; 10. Packages & Symbols
;;; ----------------------------------------------------------------------------
(deftest packages-and-symbols
  (let ((p (or (find-package "COL-TEST-PKG")
               (make-package "COL-TEST-PKG" :use '("CL")))))
    (let ((s (intern "ALPHA" p)))
      (export s p)
      (multiple-value-bind (sym status) (find-symbol "ALPHA" p)
        (check (eq sym s))
        (check (eq status :external)))))
  (let ((g1 (gensym "G")) (g2 (gensym "G")))
    (check (not (eq g1 g2)))
    (check (null (symbol-package g1)))
    (setf (get g1 :color) :blue)
    (check= (get g1 :color) :blue)
    (remprop g1 :color)
    (check= (get g1 :color) nil)))

;;; ----------------------------------------------------------------------------
;;; 11. DEFSTRUCT (with :include inheritance)
;;; ----------------------------------------------------------------------------
(defstruct pt (x 0) (y 0))
(defstruct (pt3 (:include pt)) (z 0))

(deftest structs-and-inheritance
  (let ((p (make-pt3 :x 1 :y 2 :z 3)))
    (check (pt3-p p))
    (check (pt-p p))
    (check= (list (pt-x p) (pt-y p) (pt3-z p)) '(1 2 3))
    (setf (pt-x p) 10 (pt3-z p) 30)
    (check= (list (pt-x p) (pt-y p) (pt3-z p)) '(10 2 30))
    (let ((q (copy-pt3 p)))
      (check (equalp p q))
      (setf (pt-x q) 99)
      (check (not (equalp p q)))
      (check= (pt-x p) 10)
      (check= (pt-x q) 99))))

;;; ----------------------------------------------------------------------------
;;; 12. CLOS (Classes, MI, Methods, :before/:after/:around, EQL Specializers)
;;; ----------------------------------------------------------------------------
(defclass t-base () ((id :initarg :id :accessor t-id :initform 0)))
(defclass t-left (t-base) ((l :initarg :l :accessor t-l :initform 1)))
(defclass t-right (t-base) ((r :initarg :r :accessor t-r :initform 2)))
(defclass t-diam (t-left t-right) ((d :initarg :d :accessor t-d :initform 3)))

(defgeneric t-eval (obj))
(defvar *t-clos-trace* nil)
(defmethod t-eval :before ((obj t-base)) (push :before-base *t-clos-trace*))
(defmethod t-eval :after ((obj t-base)) (push :after-base *t-clos-trace*))
(defmethod t-eval ((obj t-left)) (+ (t-id obj) (t-l obj)))
(defmethod t-eval ((obj t-right)) (+ (t-id obj) (t-r obj)))
(defmethod t-eval ((obj t-diam))
  (+ (call-next-method) (t-r obj) (t-d obj)))
(defmethod t-eval :around ((obj t-diam))
  (push :around-in *t-clos-trace*)
  (let ((v (call-next-method)))
    (push :around-out *t-clos-trace*)
    (* v 10)))

(defgeneric t-eql-dispatch (x))
(defmethod t-eql-dispatch ((x t)) :default)
(defmethod t-eql-dispatch ((x (eql :special))) :hit-special)

(deftest clos-full
  (setq *t-clos-trace* nil)
  (let ((o (make-instance 't-diam :id 10 :l 20 :r 30 :d 40)))
    ;; (10+20) + 30 + 40 = 100, *10 = 1000
    (check= (t-eval o) 1000)
    (check= (nreverse *t-clos-trace*)
            '(:around-in :before-base :after-base :around-out))
    (check (slot-boundp o 'id))
    (check= (with-slots (id l r d) o (+ id l r d)) 100))
  (check= (t-eql-dispatch :special) :hit-special)
  (check= (t-eql-dispatch :other) :default))

(defclass t-cache-point () ((x :accessor t-cache-x :initarg :x)
                            (y :accessor t-cache-y :initarg :y)))
(defclass t-cache-empty () ())
(defun t-cache-point (x y) (make-instance 't-cache-point :x x :y y))
(defgeneric t-cache-kind (obj))
(defmethod t-cache-kind ((obj t-cache-point)) :point)
(defmethod t-cache-kind ((obj t-cache-empty)) :empty)
(defvar *t-cache-object* nil)

(deftest clos-cache-invalidation
  (let ((p (t-cache-point 3 5)))
    (check= (t-cache-x p) 3)
    (let ((m (eval '(defmethod initialize-instance :after ((p t-cache-point) &key)
                      (incf (t-cache-x p))))))
      (unwind-protect (check= (t-cache-x (t-cache-point 3 5)) 4)
        (remove-method #'initialize-instance m)))
    (check= (t-cache-x (t-cache-point 3 5)) 3)
    (eval '(defclass t-cache-point () ((y :initarg :y :accessor t-cache-y)
                                       (x :initarg :x :accessor t-cache-x)
                                       (z :initform 7))))
    (check= (list (t-cache-x p) (t-cache-y p) (slot-value p 'z)) '(3 5 7))
    (setf (t-cache-y p) 9)
    (check= (slot-value p 'y) 9)
    (let* ((*t-cache-object* p)
           (m (eval '(defmethod t-cache-kind ((obj (eql *t-cache-object*)))
                       (list :same (call-next-method))))))
      (unwind-protect
          (progn
            (check= (t-cache-kind p) '(:same :point))
            (change-class p 't-cache-empty)
            (check= (t-cache-kind p) '(:same :empty))
            (check= (t-cache-kind (make-instance 't-cache-empty)) :empty))
        (remove-method #'t-cache-kind m)))))

(defclass t-shared-cache ()
  ((state :allocation :class :initform 2 :accessor t-shared-state)
   (x :initarg :x :initform 1)))

(deftest clos-construction-and-shared-slot-invalidation
  (flet ((fresh (class x) (make-instance class :x x))
         (reset (obj x) (reinitialize-instance obj :x x))
         (read-state (obj) (t-shared-state obj)))
    (let* ((class (find-class 't-shared-cache))
           (old (fresh class 3)))
      (dotimes (i 4)
        (let ((new (fresh class i)))
          (check= (slot-value new 'x) i)
          (setf (t-shared-state new) i)
          (check= (read-state old) i)
          (reset old i)))
      (let ((method (eval '(defmethod reinitialize-instance :after ((o t-shared-cache) &key)
                            (incf (slot-value o 'x))))))
        (unwind-protect
             (progn (reset old 7) (check= (slot-value old 'x) 8))
          (remove-method #'reinitialize-instance method)))
      (eval '(defclass t-shared-cache ()
               ((x :initarg :x :initform 1)
                (state :initform 11 :accessor t-shared-state))))
      (let ((new (fresh class 4)))
        (check= (read-state new) 11)
        (setf (t-shared-state old) 17)
        (check= (read-state new) 11)))))

(defgeneric t-cache-builtin (object))
(defmethod t-cache-builtin ((object vector)) :vector)
(defmethod t-cache-builtin (object) :other)
(defun t-cache-builtin-call (object) (t-cache-builtin object))

(deftest clos-call-site-redefinition
  (let ((class (find-class 't-cache-point)))
    (check= (mapcar #'t-cache-builtin-call (list #(1) class #(2))) '(:vector :other :vector)))
  (let ((method (eval '(defmethod t-cache-builtin ((object (eql :changed)))
                         (values :new :secondary)))))
    (unwind-protect
         (check= (multiple-value-list (t-cache-builtin-call :changed)) '(:new :secondary))
      (remove-method #'t-cache-builtin method)))
  (check= (t-cache-builtin-call :changed) :other))

#+col
(deftest clos-value-dependent-applicability
  (let* ((gf #'t-eql-dispatch)
         (classes (eval '(defmethod col-mop:compute-applicable-methods-using-classes
                             ((gf (eql #'t-eql-dispatch)) classes)
                           (declare (ignore classes))
                           (values nil nil))))
         (values-method
           (eval '(defmethod compute-applicable-methods ((gf (eql #'t-eql-dispatch)) args)
                    (if (eq (car args) :alias)
                        (call-next-method gf '(:special))
                        (call-next-method))))))
    (unwind-protect
        (progn (check= (funcall gf :other) :default)
               (check= (funcall gf :alias) :hit-special)
               (check= (funcall gf :other) :default))
      (remove-method #'compute-applicable-methods values-method)
      (remove-method #'col-mop:compute-applicable-methods-using-classes classes))
    (check= (funcall gf :alias) :default)))

;;; ----------------------------------------------------------------------------
;;; 13. Conditions & Restarts
;;; ----------------------------------------------------------------------------
(define-condition t-cond (error) ((code :initarg :code :reader t-cond-code)))

(deftest conditions-and-restarts
  (check= (handler-case (error 't-cond :code 404)
            (t-cond (c) (t-cond-code c)))
          404)
  (check= (multiple-value-bind (v err) (ignore-errors (error "boom"))
            (and (null v) (typep err 'error)))
          t)
  (check= (handler-bind ((t-cond (lambda (c)
                                   (invoke-restart 'recover (+ (t-cond-code c) 1)))))
            (restart-case (error 't-cond :code 41)
              (recover (x) x)))
          42)
  (check= (handler-case (error "boom ~A" 42)
            (simple-error (e) (simple-condition-format-arguments e)))
          '(42))
  (labels ((nested (depth)
             (handler-case (if (zerop depth) (error "first") (nested (1- depth)))
               (error (c)
                 (if (= depth 2) (simple-condition-format-arguments c)
                     (error "next ~D" depth))))))
    (check= (nested 2) '(1)))
  (check= (handler-bind ((warning #'muffle-warning)) (warn "hidden ~D" 42)) nil))

;;; ----------------------------------------------------------------------------
;;; 14. Reader, Backquote, Printer & FORMAT
;;; ----------------------------------------------------------------------------
(deftest reader-printer-format
  (let ((x 10) (ys '(20 30)))
    (check= `(a ,x ,@ys . z) '(a 10 20 30 . z)))
  (check-equalp (read-from-string "(#x10 #o10 #b101 3/4 #| c |# #(1 2))")
                '(16 8 5 3/4 #(1 2)))
  (check= (prin1-to-string '(1 "ab" :k)) "(1 \"ab\" :K)")
  (check= (format nil "~D ~X ~O ~B" 42 255 8 5) "42 FF 10 101")
  (check= (format nil "~{~A~^|~}" '(a b c)) "A|B|C")
  (check= (format nil "~[a~;b~;c~]" 2) "c")
  (check= (format nil "~(~A~) ~:@(~A~)" "HeLLo" "world") "hello WORLD")
  (check= (format nil "~D item~:P" 1) "1 item")
  (check= (format nil "~D item~:P" 3) "3 items")
  (check= (multiple-value-list (parse-integer "123456789012345678")) '(123456789012345678 18))
  (check= (multiple-value-list (parse-integer " -123  ")) '(-123 7))
  (check= (multiple-value-list (parse-integer "+5Fa" :radix 16)) '(1530 4))
  (check= (multiple-value-list (parse-integer " -5Fa " :radix 16)) '(-1530 6))
  (check= (parse-integer (write-to-string most-negative-fixnum :base 2) :radix 2)
          most-negative-fixnum)
  (check= (parse-integer (write-to-string (1+ most-positive-fixnum) :base 16) :radix 16)
          (1+ most-positive-fixnum))
  (check= (format nil "x~B~O/~X!" -5 0 255) "x-1010/FF!")
  (check= (format nil "~:D" -123456789) "-123,456,789")
  (check= (format nil "~,,'*,2:@D" 123456789) "+1*23*45*67*89")
  (check= (read-from-string "-999999999999999999") -999999999999999999)
  (check= (format nil "k~D/~A" -12 "x") "k-12/x")
  (let ((*print-radix* t))
    (check= (format nil "k~D/~A" -12 12) "k-12/12."))
  (check= (format nil "~@R ~:@R ~:R" 944 944 21000) "CMXLIV DCCCCXXXXIIII twenty-one thousandth")
  (check= (format nil "~,1F ~,1F ~,1F" 1.15d0 1.25d0 1.05d0) "1.1 1.2 1.1")
  (flet ((render (args flag width)
           (format nil "~{~A~^, ~} ~:[no~;yes~] ~vD ~#A" args flag width 7 "x")))
    (check= (render '(1 2) t 3) "1, 2 yes   7 x")
    (check= (render '(3) nil 1) "3 no 7 x"))
  (let ((control (copy-seq "~A")))
    (check= (format nil control 15) "15")
    (setf (char control 1) #\X)
    (check= (format nil control 15) "F")))

;;; ----------------------------------------------------------------------------
;;; 15. LOOP
;;; ----------------------------------------------------------------------------
(deftest loop-comprehensive
  (check= (loop for i from 1 to 5 collect (* i i)) '(1 4 9 16 25))
  (check= (loop for i from 10 downto 2 by 2 sum i) 30)
  (check= (loop for x in '(1 2 3 4 5) when (oddp x) collect x into odds else collect x into evens finally (return (list odds evens)))
          '((1 3 5) (2 4)))
  (check= (loop for i = 1 then (* i 2) while (< i 100) collect i)
          '(1 2 4 8 16 32 64))
  (check= (loop for c across "abcde" count (find c "aeiou")) 2)
  (check (loop for x in '(2 4 6) always (evenp x)))
  (check (loop for x in '(1 3 4 5) thereis (and (evenp x) x))))

;;; ----------------------------------------------------------------------------
;;; 16. Streams, Files & Pathnames
;;; ----------------------------------------------------------------------------
(deftest streams-files-pathnames
  (check= (with-output-to-string (s)
            (write-string "hello" s)
            (write-char #\Space s)
            (prin1 123 s))
          "hello 123")
  (let* ((s (make-string-output-stream))
         (prefix (make-string 40 :initial-element #\a)))
    (write-string prefix s)
    (write-char #\λ s)
    (write-string prefix s)
    (check= (file-position s) 81)
    (check= (get-output-stream-string s) (concatenate 'string prefix "λ" prefix))
    (check= (file-position s) 0)
    (write-line "next" s)
    (check (not (fresh-line s)))
    (check= (get-output-stream-string s) (format nil "next~%")))
  (let ((buf (make-array 4 :element-type 'character :fill-pointer 0 :adjustable t)))
    (with-output-to-string (s buf)
      (write-string "hello λ" s))
    (check= buf "hello λ"))
  (check= (with-input-from-string (s "10 20 30")
            (list (read s) (read s) (read s)))
          '(10 20 30))
  (let ((tmp "/tmp/col-test-io.txt"))
    (with-open-file (out tmp :direction :output :if-exists :supersede)
      (format out "line1~%line2~%"))
    (check (probe-file tmp))
    (with-open-file (in tmp :direction :input)
      (check= (read-line in) "line1")
      (check= (read-line in) "line2"))
    (with-open-file (out tmp :direction :output :if-exists :supersede)
      (write-line (make-string 17000 :initial-element #\a) out)
      (write-line "λ" out)
      (write-string "last" out))
    (with-open-file (in tmp)
      (check= (length (read-line in)) 17000)
      (check= (multiple-value-list (read-line in)) '("λ" nil))
      (check= (multiple-value-list (read-line in)) '("last" t)))
    (with-open-file (out tmp :direction :output :if-exists :supersede :element-type '(unsigned-byte 8))
      (dotimes (i 16385) (write-byte (mod i 256) out)))
    (with-open-file (in tmp :element-type '(unsigned-byte 8))
      (dotimes (i 16385) (check= (read-byte in) (mod i 256)))
      (check= (read-byte in nil :eof) :eof))
    (delete-file tmp)
    (check (null (probe-file tmp))))
  (let ((p (merge-pathnames "bar.lisp" "/tmp/foo/")))
    (check= (namestring p) "/tmp/foo/bar.lisp")
    (check= (pathname-name p) "bar")
    (check= (pathname-type p) "lisp"))
  (with-input-from-string (in (format nil "abc~%last"))
    (unread-char (read-char in) in)
    (check= (multiple-value-list (read-line in)) '("abc" nil))
    (check= (multiple-value-list (read-line in)) '("last" t))
    (check= (multiple-value-list (read-line in nil :eof)) '(:eof t))))

;;; ----------------------------------------------------------------------------
;;; 17. Runtime EVAL, COMPILE, MACROLET & SYMBOL-MACROLET
;;; ----------------------------------------------------------------------------
(defvar *test-eval-special* 0)

(deftest runtime-eval-compile-macros
  (check= (eval '(+ 10 (* 2 16))) 42)
  (let ((*test-eval-special* 1))
    (check= (multiple-value-list (eval '(progn (setq *test-eval-special* (+ *test-eval-special* 1))
                                              (values *test-eval-special* :ok))))
            '(2 :ok)))
  (check= *test-eval-special* 0)
  (check= (funcall (eval '(function 1+)) 41) 42)
  (check= (eval '(let ((x 7)) (flet ((f (y) (* x y))) (f 6)))) 42)
  (check= (eval '(progn (defmacro %test-eval-macro () ''ok) (%test-eval-macro))) 'ok)
  (check= (eval '(progn (define-symbol-macro %test-eval-symbol 40) (+ %test-eval-symbol 2))) 42)
  (let ((f (compile nil '(lambda (x y) (declare (type fixnum x y)) (+ (* x x) (* y y))))))
    (check= (funcall f 3 4) 25)
    (check= (funcall f 5 12) 169))
  (check= (macrolet ((dbl (x) `(+ ,x ,x)))
            (dbl 21))
          42)
  (check= (symbol-macrolet ((pi-approx 3))
            (+ pi-approx 4))
          7))

(deftest literal-compound-typep
  (check (typep (make-array 6 :fill-pointer 2) '(vector t 6)))
  (check= (multiple-value-list (subtypep '(integer 0 9) '(or string (integer -1 10)))) '(t t))
  (flet ((matches (object) (typep object '(or (integer (0) 10) (vector t) (member b c))))
         (custom (object) (typep object '(or %test-redefinable-type null))))
    (check (matches 10))
    (check (not (matches 0)))
    (check (not (matches "a")))
    (check (matches #(:a)))
    (check (matches 'c))
    (eval '(deftype %test-redefinable-type () 'integer))
    (check (custom 1))
    (eval '(deftype %test-redefinable-type () 'string))
    (check (not (custom 1)))
    (check (custom "a"))))

;;; ----------------------------------------------------------------------------
;;; 18. GC Stress Test (Heavy Allocation + Live Tree & Closure Integrity)
;;; ----------------------------------------------------------------------------
(defun %make-tree (depth)
  (declare (type fixnum depth))
  (if (= depth 0)
      (cons 1 2)
      (cons (%make-tree (- depth 1)) (%make-tree (- depth 1)))))

(defun %check-tree (node)
  (if (integerp (car node))
      (+ (car node) (cdr node))
      (+ (%check-tree (car node)) (%check-tree (cdr node)))))

(deftest gc-stress
  (let ((live-tree (%make-tree 12))
        (live-vec (make-array 100 :initial-element 0)))
    (dotimes (i 100) (setf (svref live-vec i) (format nil "item-~D" i)))
    ;; Allocate ~30 MB of temporary garbage across many GC cycles
    (dotimes (k 80)
      (let ((tmp (%make-tree 12)))
        (check= (%check-tree tmp) (* 3 (expt 2 12)))))
    ;; Verify surviving structures are 100% intact
    (check= (%check-tree live-tree) (* 3 (expt 2 12)))
    (dotimes (i 100)
      (check= (svref live-vec i) (format nil "item-~D" i)))))

(deftest checked-vector-store
  (let ((v (vector nil)))
    (multiple-value-bind (x extra) (setf (svref v 0) (values :stored :discard))
      (check (eq x :stored))
      (check (null extra)))
    (check (eq (svref v 0) :stored))
    (dolist (i '(-1 1 1/2 nil))
      (check (handler-case (progn (setf (svref v i) 1) nil) (type-error () t))))
    (check (handler-case (progn (setf (svref (make-string 1) 0) 1) nil) (type-error () t)))))

#+col
(deftest gc-remembered-stores
  (let ((v (make-array 65536)) (cell (list nil)) (sink (vector nil)))
    (labels ((collect-on-allocation ()
               (let ((epoch (%gc-count)))
                 (loop while (= epoch (%gc-count)) do
                   (setf (svref sink 0) (make-array 8192))))))
      (collect-on-allocation)
      (collect-on-allocation)
      (let ((worker (col::make-thread
                     (lambda ()
                       (dolist (i '(0 2048 32768 65535))
                         (setf (svref v i) (list i)))
                       (setf (car cell) (list :young))
                       (collect-on-allocation)
                       :done))))
        (collect-on-allocation)
        (check (eq (col::join-thread worker) :done)))
      (collect-on-allocation)
      (dolist (i '(0 2048 32768 65535)) (check= (svref v i) (list i)))
      (check= cell '((:young))))))

;;; ----------------------------------------------------------------------------
;;; Summary
;;; ----------------------------------------------------------------------------
(format t "~&------------------------------------------------------------~%")
(format t " Results: ~D passed, ~D failed~%" *test-pass* *test-fail*)
(format t "============================================================~%")
(finish-output)
(when (> *test-fail* 0)
  (error "~D test(s) failed!" *test-fail*))
