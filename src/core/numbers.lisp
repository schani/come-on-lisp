;;;; Come On Lisp — Complete ANSI Numeric Tower
;;;; Fixnum (63-bit) + Bignum + Ratio + Single-Float + Double-Float + Complex
;;;; Transcendentals, Bitwise/Byte Operations, Float Inspection & PRNG

(in-package #:cl-user)

;;; ============================================================================
;;; Numeric Constants
;;; ============================================================================

(defconstant most-positive-fixnum  4611686018427387903)
(defconstant most-negative-fixnum -4611686018427387904)
(defconstant pi 3.141592653589793d0)
(defconstant double-float-epsilon 1.1102230246251568d-16)
(defconstant double-float-negative-epsilon 5.551115123125784d-17)
(defconstant single-float-epsilon 5.960465e-8)
(defconstant single-float-negative-epsilon 2.9802326e-8)
(defconstant short-float-epsilon 5.960465e-8)
(defconstant short-float-negative-epsilon 2.9802326e-8)
(defconstant long-float-epsilon 1.1102230246251568d-16)
(defconstant long-float-negative-epsilon 5.551115123125784d-17)
(defconstant most-positive-double-float 1.7976931348623157d308)
(defconstant most-negative-double-float -1.7976931348623157d308)
(defconstant least-positive-double-float 5.0d-324)
(defconstant least-negative-double-float -5.0d-324)
(defconstant least-positive-normalized-double-float 2.2250738585072014d-308)
(defconstant least-negative-normalized-double-float -2.2250738585072014d-308)
(defconstant most-positive-single-float 3.4028235e38)
(defconstant most-negative-single-float -3.4028235e38)
(defconstant least-positive-single-float 1.4012985e-45)
(defconstant least-negative-single-float -1.4012985e-45)
(defconstant least-positive-normalized-single-float 1.1754944e-38)
(defconstant least-negative-normalized-single-float -1.1754944e-38)
(defconstant most-positive-short-float 3.4028235e38)
(defconstant most-negative-short-float -3.4028235e38)
(defconstant least-positive-short-float 1.4012985e-45)
(defconstant least-negative-short-float -1.4012985e-45)
(defconstant least-positive-normalized-short-float 1.1754944e-38)
(defconstant least-negative-normalized-short-float -1.1754944e-38)
(defconstant most-positive-long-float 1.7976931348623157d308)
(defconstant most-negative-long-float -1.7976931348623157d308)
(defconstant least-positive-long-float 5.0d-324)
(defconstant least-negative-long-float -5.0d-324)
(defconstant least-positive-normalized-long-float 2.2250738585072014d-308)
(defconstant least-negative-normalized-long-float -2.2250738585072014d-308)

(defconstant boole-clr   0)
(defconstant boole-set   1)
(defconstant boole-1     2)
(defconstant boole-2     3)
(defconstant boole-c1    4)
(defconstant boole-c2    5)
(defconstant boole-and   6)
(defconstant boole-ior   7)
(defconstant boole-xor   8)
(defconstant boole-eqv   9)
(defconstant boole-nand  10)
(defconstant boole-nor   11)
(defconstant boole-andc1 12)
(defconstant boole-andc2 13)
(defconstant boole-orc1  14)
(defconstant boole-orc2  15)

;;; ============================================================================
;;; Coercion & Construction Helpers
;;; ============================================================================

(defun %to-double (x)
  (cond
    ((double-float-p x) x)
    ((single-float-p x) (%sfloat-to-dfloat x))
    ((fixnump x) (%dfloat-from-fixnum x))
    ((bignump x) (%rt-call 12 x)) ; RT_BIGNUM_TO_DOUBLE
    ((ratiop x) (%dfloat-div (%to-double (%obj-ref x 0)) (%to-double (%obj-ref x 1))))
    (t (error "Cannot convert ~S to double-float" x))))

(defun %to-single (x)
  (if (single-float-p x)
      x
      (%dfloat-to-sfloat (%to-double x))))

(defun float (number &optional prototype)
  (cond
    ((null prototype)
     (if (floatp number) number (%to-single number)))
    ((double-float-p prototype) (%to-double number))
    ((single-float-p prototype) (%to-single number))
    (t (error "FLOAT: invalid prototype ~S" prototype))))

(defun numerator (r)
  (cond
    ((integerp r) r)
    ((ratiop r) (%obj-ref r 0))
    (t (error "NUMERATOR: ~S is not a rational" r))))

(defun denominator (r)
  (cond
    ((integerp r) 1)
    ((ratiop r) (%obj-ref r 1))
    (t (error "DENOMINATOR: ~S is not a rational" r))))

(defun realpart (z)
  (cond
    ((complexp z) (%obj-ref z 0))
    ((realp z) z)
    (t (%type-error z 'number))))

(defun imagpart (z)
  (cond
    ((complexp z) (%obj-ref z 1))
    ((realp z) (* 0 z))
    (t (%type-error z 'number))))

(defun complex (realpart &optional (imagpart 0))
  (cond
    ((or (double-float-p realpart) (double-float-p imagpart))
     (%alloc-complex (%to-double realpart) (%to-double imagpart)))
    ((or (single-float-p realpart) (single-float-p imagpart))
     (%alloc-complex (%to-single realpart) (%to-single imagpart)))
    ((and (rationalp realpart) (eql imagpart 0))
     realpart)
    ((and (rationalp realpart) (rationalp imagpart))
     (%alloc-complex realpart imagpart))
    (t (error "COMPLEX: invalid arguments ~S ~S" realpart imagpart))))

(defun %make-canonical-ratio (num den)
  ;; Ensure den > 0 and reduced by gcd; return integer if den == 1.
  (when (= den 0) (error "Division by zero"))
  (when (= num 0) (return-from %make-canonical-ratio 0))
  (when (< den 0)
    (setq num (- 0 num)
          den (- 0 den)))
  (let ((g (%int-gcd (if (< num 0) (- 0 num) num) den)))
    (when (> g 1)
      (setq num (%int-trunc-q num g)
            den (%int-trunc-q den g)))
    (if (= den 1)
        num
        (%alloc-ratio num den))))

;;; ============================================================================
;;; Integer Exact Arithmetic Helpers (Fixnum + Bignum via C Runtime)
;;; ============================================================================

(defun %int-add (a b) (%rt-call 2 a b))
(defun %int-sub (a b) (%rt-call 3 a b))
(defun %int-mul (a b) (%rt-call 4 a b))

(defun %int-trunc (a b)
  ;; Returns (values q r) where a = q*b + r, r has sign of a.
  (when (and (fixnump a) (fixnump b))
    (when (= b 0) (error "Division by zero"))
    (if (and (= a most-negative-fixnum) (= b -1))
        (return-from %int-trunc (values (%int-sub 0 a) 0))
        (return-from %int-trunc (values (%fixnum-div a b) (%fixnum-rem a b)))))
  (let ((pair (%rt-call 5 a b))) ; returns (q . r)
    (values (car pair) (cdr pair))))

(defun %int-trunc-q (a b)
  (when (and (fixnump a) (fixnump b))
    (when (= b 0) (error "Division by zero"))
    (if (and (= a most-negative-fixnum) (= b -1))
        (return-from %int-trunc-q (%int-sub 0 a))
        (return-from %int-trunc-q (%fixnum-div a b))))
  (%rt-call 66 a b))

(defun %truncate2-q (a b)
  (cond
    ((and (fixnump a) (fixnump b))
     (when (= b 0) (error "Division by zero"))
     (if (and (= a most-negative-fixnum) (= b -1))
         (%int-sub 0 a)
         (%fixnum-div a b)))
    ((and (integerp a) (integerp b))
     (%rt-call 66 a b))
    (t (truncate a b))))

(defun %int-cmp (a b)
  ;; Returns fixnum -1, 0, or 1
  (cond
    ((and (fixnump a) (fixnump b))
     (cond ((< a b) -1) ((> a b) 1) (t 0)))
    (t (%rt-call 6 a b))))

(defun %int-gcd (a b)
  (let ((x (if (< a 0) (- 0 a) a))
        (y (if (< b 0) (- 0 b) b)))
    (tagbody
     lp
       (when (= y 0) (return-from %int-gcd x))
       (multiple-value-bind (q r) (%int-trunc x y)
         (declare (ignore q))
         (setq x y y r))
       (go lp))))

;;; ============================================================================
;;; Binary Generic Arithmetic: +, -, *, /
;;; ============================================================================

(defun %add2 (a b)
  (cond
    ;; Fast double-float
    ((and (double-float-p a) (double-float-p b))
     (%dfloat-add a b))
    ;; Integer + Integer (fixnum overflow or bignum)
    ((and (integerp a) (integerp b))
     (%int-add a b))
    ;; Complex
    ((or (complexp a) (complexp b))
     (complex (%add2 (realpart a) (realpart b))
              (%add2 (imagpart a) (imagpart b))))
    ;; Double-float contagion
    ((or (double-float-p a) (double-float-p b))
     (%dfloat-add (%to-double a) (%to-double b)))
    ;; Single-float contagion
    ((or (single-float-p a) (single-float-p b))
     (%dfloat-to-sfloat (%dfloat-add (%to-double a) (%to-double b))))
    ;; Ratio + Rational
    ((or (ratiop a) (ratiop b))
     (let ((na (numerator a)) (da (denominator a))
           (nb (numerator b)) (db (denominator b)))
       (%make-canonical-ratio (%add2 (%mul2 na db) (%mul2 nb da))
                              (%mul2 da db))))
    (t (error "+: invalid numeric arguments ~S ~S" a b))))

(defun %sub2 (a b)
  (cond
    ((and (double-float-p a) (double-float-p b))
     (%dfloat-sub a b))
    ((and (integerp a) (integerp b))
     (%int-sub a b))
    ((or (complexp a) (complexp b))
     (complex (%sub2 (realpart a) (realpart b))
              (%sub2 (imagpart a) (imagpart b))))
    ((or (double-float-p a) (double-float-p b))
     (%dfloat-sub (%to-double a) (%to-double b)))
    ((or (single-float-p a) (single-float-p b))
     (%dfloat-to-sfloat (%dfloat-sub (%to-double a) (%to-double b))))
    ((or (ratiop a) (ratiop b))
     (let ((na (numerator a)) (da (denominator a))
           (nb (numerator b)) (db (denominator b)))
       (%make-canonical-ratio (%sub2 (%mul2 na db) (%mul2 nb da))
                              (%mul2 da db))))
    (t (error "-: invalid numeric arguments ~S ~S" a b))))

(defun %mul2 (a b)
  (cond
    ((and (double-float-p a) (double-float-p b))
     (%dfloat-mul a b))
    ((and (integerp a) (integerp b))
     (%int-mul a b))
    ((or (complexp a) (complexp b))
     (let ((ar (realpart a)) (ai (imagpart a))
           (br (realpart b)) (bi (imagpart b)))
       (complex (%sub2 (%mul2 ar br) (%mul2 ai bi))
                (%add2 (%mul2 ar bi) (%mul2 ai br)))))
    ((or (double-float-p a) (double-float-p b))
     (%dfloat-mul (%to-double a) (%to-double b)))
    ((or (single-float-p a) (single-float-p b))
     (%dfloat-to-sfloat (%dfloat-mul (%to-double a) (%to-double b))))
    ((or (ratiop a) (ratiop b))
     (%make-canonical-ratio (%mul2 (numerator a) (numerator b))
                            (%mul2 (denominator a) (denominator b))))
    (t (error "*: invalid numeric arguments ~S ~S" a b))))

(defun %div2 (a b)
  (cond
    ((and (double-float-p a) (double-float-p b))
     (%dfloat-div a b))
    ((or (complexp a) (complexp b))
     (let* ((ar (realpart a)) (ai (imagpart a))
            (br (realpart b)) (bi (imagpart b))
            (denom (%add2 (%mul2 br br) (%mul2 bi bi))))
       (complex (%div2 (%add2 (%mul2 ar br) (%mul2 ai bi)) denom)
                (%div2 (%sub2 (%mul2 ai br) (%mul2 ar bi)) denom))))
    ((or (double-float-p a) (double-float-p b))
     (%dfloat-div (%to-double a) (%to-double b)))
    ((or (single-float-p a) (single-float-p b))
     (%dfloat-to-sfloat (%dfloat-div (%to-double a) (%to-double b))))
    ((and (rationalp a) (rationalp b))
     (%make-canonical-ratio (%mul2 (numerator a) (denominator b))
                            (%mul2 (denominator a) (numerator b))))
    (t (error "/: invalid numeric arguments ~S ~S" a b))))

(defun + (&rest numbers)
  (let ((acc 0))
    (dolist (n numbers acc)
      (setq acc (%add2 acc n)))))

(defun - (number &rest more)
  (if (null more)
      (%sub2 0 number)
      (let ((acc number))
        (dolist (n more acc)
          (setq acc (%sub2 acc n))))))

(defun * (&rest numbers)
  (let ((acc 1))
    (dolist (n numbers acc)
      (setq acc (%mul2 acc n)))))

(defun / (number &rest more)
  (if (null more)
      (%div2 1 number)
      (let ((acc number))
        (dolist (n more acc)
          (setq acc (%div2 acc n))))))

(defun 1+ (n) (%add2 n 1))
(defun 1- (n) (%sub2 n 1))

;;; ============================================================================
;;; Numeric Comparisons: =, /=, <, <=, >, >=
;;; ============================================================================

(defun %real-cmp (a b)
  ;; Compare two real numbers; returns -1, 0, 1, or 2 (NaN)
  (cond
    ((and (integerp a) (integerp b)) (%int-cmp a b))
    ((or (double-float-p a) (double-float-p b)
         (single-float-p a) (single-float-p b))
     (%dfloat-cmp (%to-double a) (%to-double b)))
    ((or (ratiop a) (ratiop b))
     (%int-cmp (%int-mul (numerator a) (denominator b))
               (%int-mul (numerator b) (denominator a))))
    (t (error "Comparison of non-real numbers: ~S ~S" a b))))

(defun %num-eq2 (a b)
  (cond
    ((and (complexp a) (complexp b))
     (and (%num-eq2 (realpart a) (realpart b))
          (%num-eq2 (imagpart a) (imagpart b))))
    ((complexp a)
     (and (%num-eq2 (imagpart a) 0) (%num-eq2 (realpart a) b)))
    ((complexp b)
     (and (%num-eq2 (imagpart b) 0) (%num-eq2 a (realpart b))))
    (t (= (%real-cmp a b) 0))))

(defun = (n &rest more)
  (dolist (x more t)
    (unless (%num-eq2 n x) (return nil))))

(defun /= (n &rest more)
  (let ((all (cons n more)))
    (do ((p all (cdr p)))
        ((null p) t)
      (dolist (q (cdr p))
        (when (%num-eq2 (car p) q) (return-from /= nil))))))

(defun < (n &rest more)
  (let ((prev n))
    (dolist (x more t)
      (unless (= (%real-cmp prev x) -1) (return nil))
      (setq prev x))))

(defun <= (n &rest more)
  (let ((prev n))
    (dolist (x more t)
      (let ((c (%real-cmp prev x)))
        (unless (or (= c -1) (= c 0)) (return nil)))
      (setq prev x))))

(defun > (n &rest more)
  (let ((prev n))
    (dolist (x more t)
      (unless (= (%real-cmp prev x) 1) (return nil))
      (setq prev x))))

(defun >= (n &rest more)
  (let ((prev n))
    (dolist (x more t)
      (let ((c (%real-cmp prev x)))
        (unless (or (= c 1) (= c 0)) (return nil)))
      (setq prev x))))

(defun zerop (n) (= n 0))
(defun plusp (n) (> n 0))
(defun minusp (n) (< n 0))
(defun evenp (n) (= (logand n 1) 0))
(defun oddp (n) (= (logand n 1) 1))

(defun abs (n)
  (cond
    ((complexp n)
     (let ((r (%to-double (realpart n)))
           (i (%to-double (imagpart n))))
       (%dfloat-sqrt (%dfloat-add (%dfloat-mul r r) (%dfloat-mul i i)))))
    ((double-float-p n) (%dfloat-abs n))
    ((< n 0) (- n))
    (t n)))

(defun signum (n)
  (cond
    ((zerop n) n)
    ((complexp n) (/ n (abs n)))
    ((double-float-p n) (if (< n 0.0d0) -1.0d0 1.0d0))
    ((single-float-p n) (if (< n 0.0f0) -1.0f0 1.0f0))
    (t (if (< n 0) -1 1))))

(defun max (n &rest more)
  (let ((best n))
    (dolist (x more best)
      (when (> x best) (setq best x)))))

(defun min (n &rest more)
  (let ((best n))
    (dolist (x more best)
      (when (< x best) (setq best x)))))

(defun gcd (&rest integers)
  (let ((acc 0))
    (dolist (n integers acc)
      (setq acc (%int-gcd acc n)))))

(defun lcm (&rest integers)
  (cond
    ((null integers) 1)
    (t (let ((acc (abs (car integers))))
         (dolist (n (cdr integers) acc)
           (let ((an (abs n)))
             (if (or (= acc 0) (= an 0))
                 (setq acc 0)
                 (setq acc (* (%int-trunc-q acc (%int-gcd acc an)) an)))))))))

;;; ============================================================================
;;; Division & Rounding: TRUNCATE, FLOOR, CEILING, ROUND, MOD, REM
;;; ============================================================================

(defun %float-to-int (d)
  (if (and (>= d -4.611686018427387d18) (<= d 4.611686018427387d18))
      (%dfloat-trunc-fixnum d)
      (%rt-call 13 d))) ; RT_BIGNUM_FROM_DOUBLE

(defun truncate (number &optional (divisor 1))
  (cond
    ((and (integerp number) (integerp divisor))
     (%int-trunc number divisor))
    ((and (rationalp number) (rationalp divisor))
     (let* ((num (* (numerator number) (denominator divisor)))
            (den (* (denominator number) (numerator divisor))))
       (multiple-value-bind (q r) (%int-trunc num den)
         (declare (ignore r))
         (values q (- number (* q divisor))))))
    (t
     (let* ((dn (%to-double number))
            (dd (%to-double divisor))
            (dq (%rt-call-f64 35 (%dfloat-div dn dd))) ; RT_MATH_TRUNC
            (q (%float-to-int dq))
            (rem (- number (* q divisor))))
       (values q rem)))))

(defun floor (number &optional (divisor 1))
  (multiple-value-bind (q r) (truncate number divisor)
    (if (and (not (zerop r))
             (if (< divisor 0) (> r 0) (< r 0)))
        (values (- q 1) (+ r divisor))
        (values q r))))

(defun ceiling (number &optional (divisor 1))
  (multiple-value-bind (q r) (truncate number divisor)
    (if (and (not (zerop r))
             (if (< divisor 0) (< r 0) (> r 0)))
        (values (+ q 1) (- r divisor))
        (values q r))))

(defun round (number &optional (divisor 1))
  (multiple-value-bind (q r) (truncate number divisor)
    (let* ((half (/ (abs divisor) 2))
           (ar (abs r)))
      (cond
        ((> ar half)
         (if (if (< divisor 0) (< r 0) (> r 0))
             (values (+ q 1) (- r divisor))
             (values (- q 1) (+ r divisor))))
        ((and (= ar half) (oddp q))
         (if (if (< divisor 0) (< r 0) (> r 0))
             (values (+ q 1) (- r divisor))
             (values (- q 1) (+ r divisor))))
        (t (values q r))))))

(defun ftruncate (number &optional (divisor 1))
  (multiple-value-bind (q r) (truncate number divisor)
    (values (float q (if (floatp number) number 1.0f0)) r)))

(defun ffloor (number &optional (divisor 1))
  (multiple-value-bind (q r) (floor number divisor)
    (values (float q (if (floatp number) number 1.0f0)) r)))

(defun fceiling (number &optional (divisor 1))
  (multiple-value-bind (q r) (ceiling number divisor)
    (values (float q (if (floatp number) number 1.0f0)) r)))

(defun fround (number &optional (divisor 1))
  (multiple-value-bind (q r) (round number divisor)
    (values (float q (if (floatp number) number 1.0f0)) r)))

(defun rem (number divisor)
  (multiple-value-bind (q r) (truncate number divisor)
    (declare (ignore q))
    r))

(defun mod (number divisor)
  (multiple-value-bind (q r) (floor number divisor)
    (declare (ignore q))
    r))

;;; ============================================================================
;;; Rational & Float Inspection
;;; ============================================================================

(defun conjugate (z)
  (if (complexp z)
      (complex (realpart z) (- (imagpart z)))
      z))

(defun phase (z)
  (atan (imagpart z) (realpart z)))

(defun cis (radians)
  (complex (cos radians) (sin radians)))

(defun float-radix (f)
  (unless (floatp f) (%type-error f 'float))
  2)

(defun float-digits (f)
  (unless (floatp f) (%type-error f 'float))
  (if (double-float-p f) 53 24))

(defun float-precision (f)
  (unless (floatp f) (%type-error f 'float))
  (if (zerop f)
      0
      (if (double-float-p f)
          (let* ((hi (%raw-u32-ref f 1))
                 (raw-exp (logand (ash hi -20) #x7FF)))
            (if (= raw-exp 0)
                (let ((frac (logior (ash (logand hi #xFFFFF) 32) (%raw-u32-ref f 0))))
                  (integer-length frac))
                53))
          (let* ((d (%to-double f))
                 (hi (%raw-u32-ref d 1))
                 (raw-exp (logand (ash hi -20) #x7FF))
                 (exp (- raw-exp 1023)))
            (if (< exp -126)
                (max 1 (+ 24 (- exp -126)))
                24)))))

(defun %float-neg-bit-p (f)
  (let* ((d (%to-double f))
         (hi (%raw-u32-ref d 1)))
    (not (= (logand hi #x80000000) 0))))

(defun float-sign (f1 &optional (f2 (float 1 f1)))
  (unless (floatp f1) (%type-error f1 'float))
  (unless (floatp f2) (%type-error f2 'float))
  (let ((neg1 (%float-neg-bit-p f1))
        (neg2 (%float-neg-bit-p f2)))
    (if (eq neg1 neg2) f2 (- f2))))

(defun scale-float (f k)
  (unless (floatp f) (%type-error f 'float))
  (unless (integerp k) (%type-error k 'integer))
  (let ((d (%to-double f)))
    (cond
      ((= d 0.0d0) f)
      ((> k 2200) (error 'floating-point-overflow :operation 'scale-float :operands (list f k)))
      ((< k -2200) (if (%float-neg-bit-p f) (float -0.0d0 f) (float 0.0d0 f)))
      (t
       ;; Scale in steps of at most +/-512 so 2^step never overflows/underflows!
       (let ((rem k)
             (acc d))
         (tagbody
          lp
            (cond
              ((> rem 512)  (setq acc (* acc (expt 2.0d0 512))  rem (- rem 512)) (go lp))
              ((< rem -512) (setq acc (* acc (expt 2.0d0 -512)) rem (+ rem 512)) (go lp))
              ((/= rem 0)   (setq acc (* acc (expt 2.0d0 rem))))))
         (if (double-float-p f) acc (%dfloat-to-sfloat acc)))))))

(defun integer-decode-float (f)
  (unless (floatp f) (%type-error f 'float))
  (let* ((d (%to-double f))
         (lo (%raw-u32-ref d 0))
         (hi (%raw-u32-ref d 1))
         (sign (if (= (logand hi #x80000000) 0) 1 -1))
         (raw-exp (logand (ash hi -20) #x7FF))
         (frac (logior (ash (logand hi #xFFFFF) 32) lo)))
    (cond
      ((and (= raw-exp 0) (= frac 0))
       (values 0 0 sign))
      ((double-float-p f)
       (if (= raw-exp 0)
           (values frac -1074 sign)
           (values (logior #x10000000000000 frac) (- raw-exp 1075) sign)))
      (t
       ;; Single-float converted to double-float is always normal in double-float
       (let* ((sig53 (logior #x10000000000000 frac))
              (sig24 (ash sig53 -29))
              (exp (- raw-exp 1023 23)))
         (if (< exp -149)
             ;; Subnormal single-float: shift down so exponent is -149
             (values (ash sig24 (- exp -149)) -149 sign)
             (values sig24 exp sign)))))))

(defun decode-float (f)
  (unless (floatp f) (%type-error f 'float))
  (multiple-value-bind (sig exp sign) (integer-decode-float f)
    (if (= sig 0)
        (values (float 0 f) 0 (float sign f))
        (let ((d (integer-length sig)))
          (values (scale-float (float sig f) (- d))
                  (+ exp d)
                  (float sign f))))))

(defun rational (x)
  (cond
    ((rationalp x) x)
    ((floatp x)
     (multiple-value-bind (sig exp sign) (integer-decode-float x)
       (let ((s (* sign sig)))
         (if (>= exp 0)
             (ash s exp)
             (%make-canonical-ratio s (ash 1 (- exp)))))))
    (t (%type-error x 'real))))

(defun rationalize (x) (rational x))

;;; ============================================================================
;;; Transcendental & Power Functions (via C libm + complex extensions)
;;; ============================================================================

(defun %ret-float-like (d x)
  (if (double-float-p x) d (%dfloat-to-sfloat d)))

(defun isqrt (n)
  (when (or (not (integerp n)) (< n 0))
    (%type-error n '(integer 0 *)))
  (if (< n 2)
      n
      (let ((x (ash 1 (ash (+ (integer-length n) 1) -1))))
        (tagbody
         lp
           (let ((nx (ash (+ x (%int-trunc-q n x)) -1)))
             (when (>= nx x) (return-from isqrt x))
             (setq x nx)
             (go lp))))))

(defun sqrt (z)
  (unless (numberp z) (%type-error z 'number))
  (cond
    ((double-float-p z)
     (if (< z 0.0d0)
         (complex 0.0d0 (%dfloat-sqrt (- z)))
         (%dfloat-sqrt z)))
    ((complexp z)
     (let* ((xr (realpart z))
            (yi (imagpart z))
            (is-df (or (double-float-p xr) (double-float-p yi)))
            (r (abs z))
            (x (%to-double xr))
            (y (%to-double yi))
            (re (%dfloat-sqrt (%dfloat-mul 0.5d0 (%dfloat-add r x))))
            (im (%dfloat-sqrt (%dfloat-mul 0.5d0 (%dfloat-sub r x))))
            (im2 (if (< y 0.0d0) (- im) im)))
       (if is-df
           (complex re im2)
           (complex (%dfloat-to-sfloat re) (%dfloat-to-sfloat im2)))))
    ((< z 0)
     (complex 0.0f0 (%dfloat-to-sfloat (%dfloat-sqrt (- (%to-double z))))))
    (t (%ret-float-like (%dfloat-sqrt (%to-double z)) z))))

(defun exp (z)
  (unless (numberp z) (%type-error z 'number))
  (if (complexp z)
      (let ((er (%rt-call-f64 28 (%to-double (realpart z))))
            (y (%to-double (imagpart z))))
        (complex (* er (%rt-call-f64 16 y))
                 (* er (%rt-call-f64 15 y))))
      (let* ((dz (%to-double z))
             (is-df (double-float-p z)))
        (when (if is-df (> dz 709.782712893384d0) (> dz 88.72283905206835d0))
          (error 'floating-point-overflow :operation 'exp :operands (list z)))
        (when (if is-df (< dz -745.1332191019412d0) (< dz -103.27892990343185d0))
          (error 'floating-point-underflow :operation 'exp :operands (list z)))
        (let ((res (%ret-float-like (%rt-call-f64 28 dz) z)))
          (when (and (= res 0) (< dz 0.0d0))
            (error 'floating-point-underflow :operation 'exp :operands (list z)))
          res))))

(defun log (number &optional base)
  (if base
      (/ (log number) (log base))
      (cond
        ((complexp number)
         (complex (%rt-call-f64 29 (abs number)) (phase number)))
        ((< number 0)
         (complex (%ret-float-like (%rt-call-f64 29 (- (%to-double number))) number)
                  (if (double-float-p number) pi (%dfloat-to-sfloat pi))))
        (t (%ret-float-like (%rt-call-f64 29 (%to-double number)) number)))))

(defun expt (base power)
  (unless (numberp base) (%type-error base 'number))
  (unless (numberp power) (%type-error power 'number))
  (cond
    ;; Zero exponent: 1 in contagion type
    ((zerop power)
     (cond
       ((or (complexp base) (complexp power))
        (let ((z (+ 1 (* 0 base) (* 0 power))))
          (if (complexp z) z (complex z 0))))
       ((or (double-float-p base) (double-float-p power)) 1.0d0)
       ((or (single-float-p base) (single-float-p power)) 1.0f0)
       (t 1)))
    ;; Zero base
    ((zerop base)
     (let ((rp (realpart power)))
       (when (<= rp 0)
         (error 'division-by-zero :operation 'expt :operands (list base power)))
       (cond
         ((or (complexp base) (complexp power))
          (let ((z (+ (* 0 base) (* 0 power))))
            (if (complexp z) z (complex z 0))))
         ((or (double-float-p base) (double-float-p power)) 0.0d0)
         ((or (single-float-p base) (single-float-p power)) 0.0f0)
         (t 0))))
    ;; Positive integer power with exact base
    ((and (integerp power) (> power 0) (or (rationalp base) (complexp base)))
     (let ((res 1)
           (b base)
           (p power))
       (tagbody
        lp
          (when (= p 0) (return-from expt res))
          (when (oddp p) (setq res (* res b)))
          (setq p (ash p -1))
          (when (> p 0) (setq b (* b b)))
          (go lp))))
    ;; Negative integer power with exact or complex base
    ((and (integerp power) (< power 0) (or (rationalp base) (complexp base)))
     (/ 1 (expt base (- power))))
    ((or (complexp base) (complexp power) (and (< base 0) (not (integerp power))))
     (exp (* power (log base))))
    (t
     (let* ((db (%to-double base))
            (dp (%to-double power))
            (is-df (or (double-float-p base) (double-float-p power)))
            (r (%rt-call-f64 30 db dp)))
       (when (or (not (= r r)) (> (abs r) (if is-df 1.7976931348623157d308 3.4028234663852886d38)))
         (error 'floating-point-overflow :operation 'expt :operands (list base power)))
       (let ((res (if is-df r (%dfloat-to-sfloat r))))
         (when (and (= res 0) (/= db 0.0d0))
           (error 'floating-point-underflow :operation 'expt :operands (list base power)))
         res)))))

(defun sin (z)
  (unless (numberp z) (%type-error z 'number))
  (if (complexp z)
      (let ((x (%to-double (realpart z))) (y (%to-double (imagpart z))))
        (complex (* (%rt-call-f64 15 x) (%rt-call-f64 23 y))
                 (* (%rt-call-f64 16 x) (%rt-call-f64 22 y))))
      (%ret-float-like (%rt-call-f64 15 (%to-double z)) z)))

(defun cos (z)
  (unless (numberp z) (%type-error z 'number))
  (if (complexp z)
      (let ((x (%to-double (realpart z))) (y (%to-double (imagpart z))))
        (complex (* (%rt-call-f64 16 x) (%rt-call-f64 23 y))
                 (- (* (%rt-call-f64 15 x) (%rt-call-f64 22 y)))))
      (%ret-float-like (%rt-call-f64 16 (%to-double z)) z)))

(defun tan (z)
  (unless (numberp z) (%type-error z 'number))
  (if (complexp z)
      (/ (sin z) (cos z))
      (%ret-float-like (%rt-call-f64 17 (%to-double z)) z)))

(defun asin (z)
  (unless (numberp z) (%type-error z 'number))
  (%ret-float-like (%rt-call-f64 18 (%to-double z)) z))
(defun acos (z)
  (unless (numberp z) (%type-error z 'number))
  (%ret-float-like (%rt-call-f64 19 (%to-double z)) z))
(defun atan (y &optional (x nil x-p))
  (if x-p
      (progn
        (unless (realp y) (%type-error y 'real))
        (unless (realp x) (%type-error x 'real))
        (let ((r (%rt-call-f64 21 (%to-double y) (%to-double x))))
          (if (or (double-float-p y) (double-float-p x)) r (%dfloat-to-sfloat r))))
      (progn
        (unless (numberp y) (%type-error y 'number))
        (%ret-float-like (%rt-call-f64 20 (%to-double y)) y))))

(defun sinh (z)
  (unless (numberp z) (%type-error z 'number))
  (%ret-float-like (%rt-call-f64 22 (%to-double z)) z))
(defun cosh (z)
  (unless (numberp z) (%type-error z 'number))
  (%ret-float-like (%rt-call-f64 23 (%to-double z)) z))
(defun tanh (z)
  (unless (numberp z) (%type-error z 'number))
  (%ret-float-like (%rt-call-f64 24 (%to-double z)) z))
(defun asinh (z)
  (unless (numberp z) (%type-error z 'number))
  (%ret-float-like (%rt-call-f64 25 (%to-double z)) z))
(defun acosh (z)
  (unless (numberp z) (%type-error z 'number))
  (%ret-float-like (%rt-call-f64 26 (%to-double z)) z))
(defun atanh (z)
  (unless (numberp z) (%type-error z 'number))
  (%ret-float-like (%rt-call-f64 27 (%to-double z)) z))

;;; ============================================================================
;;; Bitwise & Byte Operations (Fixnum + Bignum!)
;;; ============================================================================

(defun ash (integer count)
  (unless (integerp integer) (%type-error integer 'integer))
  (unless (integerp count) (%type-error count 'integer))
  (cond
    ((= integer 0) 0)
    ((and (< count 0) (not (fixnump count)))
     (if (< integer 0) -1 0))
    ((and (fixnump integer) (fixnump count) (<= count 0))
     (if (<= count -63)
         (if (< integer 0) -1 0)
         (%fixnum-ash integer count)))
    (t (%rt-call 7 integer count)))) ; RT_BIGNUM_ASH

(defun %logand2 (a b)
  (unless (integerp a) (%type-error a 'integer))
  (unless (integerp b) (%type-error b 'integer))
  (if (and (fixnump a) (fixnump b)) (%fixnum-logand a b) (%rt-call 8 a b)))
(defun %logior2 (a b)
  (unless (integerp a) (%type-error a 'integer))
  (unless (integerp b) (%type-error b 'integer))
  (if (and (fixnump a) (fixnump b)) (%fixnum-logior a b) (%rt-call 9 a b)))
(defun %logxor2 (a b)
  (unless (integerp a) (%type-error a 'integer))
  (unless (integerp b) (%type-error b 'integer))
  (if (and (fixnump a) (fixnump b)) (%fixnum-logxor a b) (%rt-call 10 a b)))

(defun lognot (a)
  (unless (integerp a) (%type-error a 'integer))
  (if (fixnump a) (%fixnum-lognot a) (%rt-call 11 a)))

(defun logand (&rest integers)
  (let ((acc -1))
    (dolist (n integers acc) (setq acc (%logand2 acc n)))))

(defun logior (&rest integers)
  (let ((acc 0))
    (dolist (n integers acc) (setq acc (%logior2 acc n)))))

(defun logxor (&rest integers)
  (let ((acc 0))
    (dolist (n integers acc) (setq acc (%logxor2 acc n)))))

(defun logeqv (&rest integers)
  (let ((acc -1))
    (dolist (n integers acc) (setq acc (lognot (%logxor2 acc n))))))

(defun lognand (a b) (lognot (%logand2 a b)))
(defun lognor (a b) (lognot (%logior2 a b)))
(defun logandc1 (a b) (%logand2 (lognot a) b))
(defun logandc2 (a b) (%logand2 a (lognot b)))
(defun logorc1 (a b) (%logior2 (lognot a) b))
(defun logorc2 (a b) (%logior2 a (lognot b)))

(defun logtest (a b) (not (= (%logand2 a b) 0)))
(defun logbitp (index integer)
  (unless (and (integerp index) (>= index 0)) (%type-error index '(integer 0)))
  (unless (integerp integer) (%type-error integer 'integer))
  (not (= (%logand2 (ash integer (- index)) 1) 0)))

(defun integer-length (integer)
  (unless (integerp integer) (%type-error integer 'integer))
  (locally
      (declare (optimize (speed 3) (safety 0)))
    (if (fixnump integer)
        (let ((v (if (< integer 0) (lognot integer) integer))
              (n 0))
          (declare (type fixnum v n))
          (when (>= v 4294967296) (setq v (ash v -32) n (+ n 32)))
          (when (>= v 65536)      (setq v (ash v -16) n (+ n 16)))
          (when (>= v 256)        (setq v (ash v -8)  n (+ n 8)))
          (when (>= v 16)         (setq v (ash v -4)  n (+ n 4)))
          (when (>= v 4)          (setq v (ash v -2)  n (+ n 2)))
          (when (>= v 2)          (setq v (ash v -1)  n (+ n 1)))
          (if (/= v 0) (+ n 1) n))
        (let ((v (if (< integer 0) (lognot integer) integer))
              (len 0))
          (tagbody
           lp
             (when (= v 0) (return-from integer-length len))
             (setq v (ash v -1))
             (setq len (+ len 1))
             (go lp))))))

(defun logcount (integer)
  (unless (integerp integer) (%type-error integer 'integer))
  (locally
      (declare (optimize (speed 3) (safety 0)))
    (if (fixnump integer)
        (let ((v (if (< integer 0) (lognot integer) integer))
              (cnt 0))
          (declare (type fixnum v cnt))
          (tagbody
           lp
             (when (= v 0) (return-from logcount cnt))
             (setq v (logand v (- v 1)))
             (setq cnt (+ cnt 1))
             (go lp)))
        (let ((v (if (< integer 0) (lognot integer) integer))
              (cnt 0))
          (tagbody
           lp
             (when (= v 0) (return-from logcount cnt))
             (setq v (logand v (- v 1)))
             (setq cnt (+ cnt 1))
             (go lp))))))

(defun boole (op a b)
  (unless (and (integerp op) (<= 0 op 15)) (%type-error op '(integer 0 15)))
  (unless (integerp a) (%type-error a 'integer))
  (unless (integerp b) (%type-error b 'integer))
  (case op
    (0  0)
    (1  -1)
    (2  a)
    (3  b)
    (4  (lognot a))
    (5  (lognot b))
    (6  (%logand2 a b))
    (7  (%logior2 a b))
    (8  (%logxor2 a b))
    (9  (lognot (%logxor2 a b)))
    (10 (lognot (%logand2 a b)))
    (11 (lognot (%logior2 a b)))
    (12 (%logand2 (lognot a) b))
    (13 (%logand2 a (lognot b)))
    (14 (%logior2 (lognot a) b))
    (15 (%logior2 a (lognot b)))))

(defun byte (size position) (cons size position))
(defun byte-size (bytespec) (car bytespec))
(defun byte-position (bytespec) (cdr bytespec))

(defun ldb (bytespec integer)
  (let ((sz (car bytespec))
        (pos (cdr bytespec)))
    (logand (ash integer (- pos)) (- (ash 1 sz) 1))))

(defun ldb-test (bytespec integer)
  (not (= (ldb bytespec integer) 0)))

(defun mask-field (bytespec integer)
  (let* ((sz (car bytespec))
         (pos (cdr bytespec))
         (mask (ash (- (ash 1 sz) 1) pos)))
    (logand integer mask)))

(defun dpb (newbyte bytespec integer)
  (let* ((sz (car bytespec))
         (pos (cdr bytespec))
         (mask (- (ash 1 sz) 1))
         (shifted-mask (ash mask pos)))
    (logior (logand integer (lognot shifted-mask))
            (ash (logand newbyte mask) pos))))

(defun deposit-field (newbyte bytespec integer)
  (let* ((sz (car bytespec))
         (pos (cdr bytespec))
         (shifted-mask (ash (- (ash 1 sz) 1) pos)))
    (logior (logand integer (lognot shifted-mask))
            (logand newbyte shifted-mask))))

(define-setf-expander ldb (bytespec place &environment env)
  (multiple-value-bind (vars vals store-vars writer reader)
      (%col-get-setf-expansion place env)
    (let ((bg (gensym "BS-"))
          (nv (gensym "VAL-")))
      (values (cons bg vars)
              (cons bytespec vals)
              (list nv)
              `(let ((,(car store-vars) (dpb ,nv ,bg ,reader)))
                 ,writer
                 ,nv)
              `(ldb ,bg ,reader)))))

;;; ============================================================================
;;; Random Numbers (xorshift64* PRNG)
;;; ============================================================================

(defvar *random-state* nil)

(defun make-random-state (&optional state)
  (let ((rs (%alloc-vec 26 2 8))) ; WT_RANDOM_STATE = 26, 2 slots
    (cond
      ((null state)
       (if *random-state*
           (progn (%obj-set rs 0 (%obj-ref *random-state* 0))
                  (%obj-set rs 1 (%obj-ref *random-state* 1)))
           (progn (%obj-set rs 0 88172645463325252)
                  (%obj-set rs 1 123456789))))
      ((eq state t)
       (let ((ns (%rt-call 53)))
         (%obj-set rs 0 (logior (logand ns #x3FFFFFFFFFFFFFFF) 1))
         (%obj-set rs 1 987654321)))
      ((random-state-p state)
       (%obj-set rs 0 (%obj-ref state 0))
       (%obj-set rs 1 (%obj-ref state 1)))
      (t (%type-error state '(or (member nil t) random-state))))
    rs))

(setq *random-state* (make-random-state nil))

(defun %random-next-u60 (rs)
  (let ((x (%obj-ref rs 0)))
    (setq x (logxor x (ash x -12)))
    (setq x (logand (logxor x (ash x 25)) #xFFFFFFFFFFFFFFF))
    (setq x (logxor x (ash x -27)))
    (when (= x 0) (setq x 88172645463325252))
    (%obj-set rs 0 x)
    x))

(defun random (limit &optional (state *random-state*))
  (unless (random-state-p state)
    (%type-error state 'random-state))
  (unless (and (or (integerp limit) (floatp limit)) (> limit 0))
    (%type-error limit '(or (integer 1 *) (float (0.0) *))))
  (let ((r (%random-next-u60 state)))
    (cond
      ((integerp limit)
       (rem r limit))
      ((double-float-p limit)
       (* limit (/ (%dfloat-from-fixnum (logand r #x1FFFFFFFFFFFFF))
                   9007199254740992.0d0)))
      ((single-float-p limit)
       (%dfloat-to-sfloat
        (* (%to-double limit)
           (/ (%dfloat-from-fixnum (logand r #xFFFFFF)) 16777216.0d0))))
      (t (%type-error limit '(or (integer 1 *) (float (0.0) *)))))))
