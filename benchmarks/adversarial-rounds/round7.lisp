;;;; Adversarial micro-benchmarks, round 7: COL, SBCL and compiled CLISP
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

(defun adv7-tmp (file)
  (let ((impl (string-upcase (lisp-implementation-type))))
    (format nil "/tmp/adv7-~A-~A"
            (cond ((search "SBCL" impl) "sbcl") ((search "CLISP" impl) "clisp") (t "col"))
            file)))
(defmacro repeat (n form) (let ((r (gensym))) `(let ((,r nil)) (dotimes (k ,n ,r) (setq ,r ,form)))))


;;; Each operation sees a varying seed; every repetition contributes to the digest.
(defmacro row7 (name repetitions &body body)
  `(defbench ,name
     (let ((digest 0))
       (repeat ,repetitions
         (let ((s (logand k 63)))
           (setf digest (logand #xffffff (+ (* 33 digest) (progn ,@body))))))
       digest)))

(defun lcg7 (x) (logand #xffff (+ (* 25173 x) 13849)))
(defun dense7 (bits seed)
  (loop with x = seed with n = 1 repeat (floor bits 16)
        do (setf x (lcg7 x) n (logior (ash n 16) x)) finally (return n)))
(defun pool7 (fn) (coerce (loop for s below 64 collect (funcall fn s)) 'vector))
(defun fold7 (n) (+ (ldb (byte 20 0) n) (* 33 (ldb (byte 20 (max 0 (- (integer-length n) 20))) n))))
(defun sample7 (v s)
  (let ((n (length v)))
    (+ n (aref v (mod (+ s (floor n 2)) n)) (aref v (1- n)))))
(defun text7 (v s)
  (let ((n (length v)))
    (+ n (char-code (char v (mod (+ s (floor n 2)) n))) (char-code (char v (1- n))))))
(defparameter *wide7* (pool7 (lambda (i) (dense7 12288 (+ 11 i)))))
(defparameter *mid7* (pool7 (lambda (i) (dense7 4096 (+ 567 i)))))
(defparameter *small7* (pool7 (lambda (i) (dense7 384 (+ 319 i)))))
(defparameter *rat7* (pool7 (lambda (i) (/ (aref *mid7* i) (1+ (aref *mid7* (logxor i 7)))))))
(defun bytes7 (n)
  (let ((a (make-array n :element-type '(unsigned-byte 8))) (x 997))
    (dotimes (i n a) (setf x (lcg7 x) (aref a i) (ash x -8)))))
(defparameter *bytes7* (bytes7 16384))
(defparameter *chars7* (map 'simple-string (lambda (x) (code-char (+ 32 (mod x 95)))) *bytes7*))
(defparameter *base7* (coerce *chars7* 'simple-base-string))
(defparameter *words7* (coerce (loop for i below 1024 collect (subseq *chars7* i (+ i 17))) 'vector))
(defparameter *pairs7* (loop for i below 2048 collect (cons (aref *bytes7* i) i)))
(defparameter *bits7* (map 'simple-bit-vector (lambda (x) (logand x 1)) *bytes7*))
(defparameter *bits-b7* (reverse *bits7*))
(declaim (notinline interval-witness7))
(defun interval-witness7 (r x)
  (let ((f (float (/ (numerator r) (denominator r)) 1d0)))
    (+ (if (= f x) 13 0)
       (multiple-value-bind (m e sign) (integer-decode-float f) (+ (fold7 m) e sign)))))
(defun last-word7 (str s)
  (text7 (subseq str (1+ (or (position-if-not #'alpha-char-p str :from-end t) -1))) s))

(row7 "limb7/product-balanced" 525
  (let* ((a (aref *wide7* s)) (b (aref *wide7* (logxor s 33))))
    (declare (ignorable a b))
    (fold7 (* a b))))

(row7 "limb7/negative-remainder-balanced" 7670
  (let* ((a (aref *wide7* s)) (b (aref *wide7* (logxor s 33))))
    (declare (ignorable a b))
    (fold7 (mod (- a) b))))

(row7 "limb7/negative-quotient-balanced" 2451
  (let* ((a (aref *wide7* s)) (b (aref *wide7* (logxor s 33))))
    (declare (ignorable a b))
    (fold7 (floor (- (ash a 1024)) b))))

(row7 "limb7/coprime-reduction-balanced" 29
  (let* ((a (aref *wide7* s)) (b (aref *wide7* (logxor s 33))))
    (declare (ignorable a b))
    (gcd (logior 1 a) (logior 1 b))))

(row7 "limb7/product-third-width" 1566
  (let* ((a (aref *wide7* s)) (b (aref *mid7* (logxor s 33))))
    (declare (ignorable a b))
    (fold7 (* a b))))

(row7 "limb7/negative-remainder-third-width" 981
  (let* ((a (aref *wide7* s)) (b (aref *mid7* (logxor s 33))))
    (declare (ignorable a b))
    (fold7 (mod (- a) b))))

(row7 "limb7/negative-quotient-third-width" 986
  (let* ((a (aref *wide7* s)) (b (aref *mid7* (logxor s 33))))
    (declare (ignorable a b))
    (fold7 (floor (- a) b))))

(row7 "limb7/coprime-reduction-third-width" 113
  (let* ((a (aref *wide7* s)) (b (aref *mid7* (logxor s 33))))
    (declare (ignorable a b))
    (gcd (logior 1 a) (logior 1 b))))

(row7 "limb7/product-short-divisor" 15093
  (let* ((a (aref *wide7* s)) (b (aref *small7* (logxor s 33))))
    (declare (ignorable a b))
    (fold7 (* a b))))

(row7 "limb7/negative-remainder-short-divisor" 2130
  (let* ((a (aref *wide7* s)) (b (aref *small7* (logxor s 33))))
    (declare (ignorable a b))
    (fold7 (mod (- a) b))))

(row7 "limb7/negative-quotient-short-divisor" 2159
  (let* ((a (aref *wide7* s)) (b (aref *small7* (logxor s 33))))
    (declare (ignorable a b))
    (fold7 (floor (- a) b))))

(row7 "limb7/coprime-reduction-short-divisor" 1063
  (let* ((a (aref *wide7* s)) (b (aref *small7* (logxor s 33))))
    (declare (ignorable a b))
    (gcd (logior 1 a) (logior 1 b))))

(row7 "limb7/cube-plus-limb" 1716
  (let* ((a (aref *mid7* s)) (b (aref *small7* s)))
    (declare (ignorable a b))
    (fold7 (+ (expt a 3) b))))

(row7 "limb7/square-root-below-square" 1098
  (let* ((a (aref *mid7* s)) (b (aref *small7* s)))
    (declare (ignorable a b))
    (fold7 (isqrt (1- (* a a))))))

(row7 "limb7/square-root-perturbed" 3731
  (let* ((a (aref *mid7* s)) (b (aref *small7* s)))
    (declare (ignorable a b))
    (fold7 (isqrt (+ (ash a 17) b)))))

(row7 "limb7/shared-factor-lcm" 558
  (let* ((a (aref *mid7* s)) (b (aref *small7* s)))
    (declare (ignorable a b))
    (fold7 (lcm (* a b) (* b (1+ a))))))

(row7 "limb7/rounded-division-ties" 5764
  (let* ((a (aref *mid7* s)) (b (aref *small7* s)))
    (declare (ignorable a b))
    (multiple-value-bind (q r) (round (+ (* 2 a b) b) (* 2 b)) (logxor (fold7 q) (fold7 r)))))

(row7 "bits7/negative-complement-popcount" 30617
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (logcount (logandc1 b (- a)))))

(row7 "bits7/equivalence-popcount" 31793
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (logcount (logeqv (- a) b))))

(row7 "bits7/shift-xor-window" 55403
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (fold7 (logxor (ash a (- (+ 4011 s))) b))))

(row7 "bits7/negative-byte-extract" 29351
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (fold7 (ldb (byte 4111 (+ 311 s)) (- a)))))

(row7 "bits7/deposit-across-limbs" 12817
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (fold7 (logxor a (ash (dpb b (byte 4067 (+ 123 s)) a) -197)))))

(row7 "bits7/mask-field-high" 34119
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (logcount (mask-field (byte 6123 (+ 992 s)) a))))

(row7 "bits7/negative-shift-count" 34913
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (logcount (ash (- a) (- (+ 1997 s))))))

(row7 "bits7/nand-shifted" 35033
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (logcount (lognand (ash b 6123) a))))

(row7 "bits7/three-way-intersection" 14775
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (logcount (logand a (ash a -33) (ash a -67)))))

(row7 "bits7/count-low-runs" 30614
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (integer-length (logand a (- a)))))

(row7 "bits7/andc2-overlap" 28015
  (let* ((a (aref *wide7* s)) (b (aref *mid7* s)))
    (declare (ignorable a b))
    (logcount (logandc2 a (ash b 3297)))))

(row7 "fraction7/add-unrelated-denominators" 112
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (fold7 (numerator (+ a b)))))

(row7 "fraction7/subtract-near-one" 128322
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (fold7 (denominator (- 1 a)))))

(row7 "fraction7/cross-product-order" 2694
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (if (< a b) (+ s 1) s)))

(row7 "fraction7/divide-unrelated" 64
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (fold7 (denominator (/ a b)))))

(row7 "fraction7/reciprocal-sum" 127
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (fold7 (numerator (/ (+ (/ a) (/ b)))))))

(row7 "fraction7/multiply-by-denominator" 7772
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (fold7 (* a (denominator a)))))

(row7 "fraction7/negative-truncate-residue" 57
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (fold7 (numerator (nth-value 1 (truncate (- a) b))))))

(row7 "fraction7/nearest-integer-residue" 55
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (fold7 (denominator (nth-value 1 (round a b))))))

(row7 "fraction7/cube-reduced" 835
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (fold7 (numerator (expt a 3)))))

(row7 "fraction7/double-of-wide-ratio" 24402
  (let* ((a (aref *rat7* s)) (b (aref *rat7* (logxor s 31))))
    (declare (ignorable a b))
    (round (* 1000000 (float a 1d0)))))

(defparameter *digits27* (pool7 (lambda (s) (write-to-string (aref *mid7* s) :base 2 :radix nil))))

(row7 "radix7/parse-base-2" 97
  (let* ((a (aref *mid7* s)) (str (aref *digits27* s)))
    (declare (ignorable a str))
    (fold7 (parse-integer str :radix 2 :start 1 :end (- (length str) 2)))))

(row7 "radix7/write-base-2" 151
  (let* ((a (aref *mid7* s)) (str (aref *digits27* s)))
    (declare (ignorable a str))
    (text7 (write-to-string (- a) :base 2 :radix nil) s)))

(row7 "radix7/grouped-2" 81
  (let* ((a (aref *mid7* s)) (str (aref *digits27* s)))
    (declare (ignorable a str))
    (text7 (format nil "~:B" a) s)))

(defparameter *digits87* (pool7 (lambda (s) (write-to-string (aref *mid7* s) :base 8 :radix nil))))

(row7 "radix7/parse-base-8" 253
  (let* ((a (aref *mid7* s)) (str (aref *digits87* s)))
    (declare (ignorable a str))
    (fold7 (parse-integer str :radix 8 :start 1 :end (- (length str) 2)))))

(row7 "radix7/write-base-8" 440
  (let* ((a (aref *mid7* s)) (str (aref *digits87* s)))
    (declare (ignorable a str))
    (text7 (write-to-string (- a) :base 8 :radix nil) s)))

(row7 "radix7/grouped-8" 259
  (let* ((a (aref *mid7* s)) (str (aref *digits87* s)))
    (declare (ignorable a str))
    (text7 (format nil "~:O" a) s)))

(defparameter *digits107* (pool7 (lambda (s) (write-to-string (aref *mid7* s) :base 10 :radix nil))))

(row7 "radix7/parse-base-10" 293
  (let* ((a (aref *mid7* s)) (str (aref *digits107* s)))
    (declare (ignorable a str))
    (fold7 (parse-integer str :radix 10 :start 1 :end (- (length str) 2)))))

(row7 "radix7/write-base-10" 445
  (let* ((a (aref *mid7* s)) (str (aref *digits107* s)))
    (declare (ignorable a str))
    (text7 (write-to-string (- a) :base 10 :radix nil) s)))

(row7 "radix7/grouped-10" 273
  (let* ((a (aref *mid7* s)) (str (aref *digits107* s)))
    (declare (ignorable a str))
    (text7 (format nil "~:D" a) s)))

(defparameter *digits167* (pool7 (lambda (s) (write-to-string (aref *mid7* s) :base 16 :radix nil))))

(row7 "radix7/parse-base-16" 278
  (let* ((a (aref *mid7* s)) (str (aref *digits167* s)))
    (declare (ignorable a str))
    (fold7 (parse-integer str :radix 16 :start 1 :end (- (length str) 2)))))

(row7 "radix7/write-base-16" 2491
  (let* ((a (aref *mid7* s)) (str (aref *digits167* s)))
    (declare (ignorable a str))
    (text7 (write-to-string (- a) :base 16 :radix nil) s)))

(row7 "radix7/grouped-16" 654
  (let* ((a (aref *mid7* s)) (str (aref *digits167* s)))
    (declare (ignorable a str))
    (text7 (format nil "~:X" a) s)))

(defparameter *digits367* (pool7 (lambda (s) (write-to-string (aref *mid7* s) :base 36 :radix nil))))

(row7 "radix7/parse-base-36" 386
  (let* ((a (aref *mid7* s)) (str (aref *digits367* s)))
    (declare (ignorable a str))
    (fold7 (parse-integer str :radix 36 :start 1 :end (- (length str) 2)))))

(row7 "radix7/write-base-36" 618
  (let* ((a (aref *mid7* s)) (str (aref *digits367* s)))
    (declare (ignorable a str))
    (text7 (write-to-string (- a) :base 36 :radix nil) s)))

(row7 "doublemath7/log1p-shaped" 1818286
  (let ((x (* 1d0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (log (+ 1 x)))))))

(row7 "doublemath7/phase-angle" 1823711
  (let ((x (* 1d0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (atan x))))))

(row7 "doublemath7/damped-sine" 1145212
  (let ((x (* 1d0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (* (exp (- x)) (sin x)))))))

(row7 "doublemath7/fractional-power" 799715
  (let ((x (* 1d0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (expt x 0.375d0))))))

(row7 "doublemath7/inverse-sinh" 800376
  (let ((x (* 1d0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (asinh x))))))

(row7 "doublemath7/square-root" 4803883
  (let ((x (* 1d0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (sqrt x))))))

(row7 "singlemath7/log1p-shaped" 418041
  (let ((x (* 1f0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (log (+ 1 x)))))))

(row7 "singlemath7/phase-angle" 450297
  (let ((x (* 1f0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (atan x))))))

(row7 "singlemath7/damped-sine" 431163
  (let ((x (* 1f0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (* (exp (- x)) (sin x)))))))

(row7 "singlemath7/fractional-power" 270191
  (let ((x (* 1f0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (expt x 0.375d0))))))

(row7 "singlemath7/inverse-sinh" 523126
  (let ((x (* 1f0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (asinh x))))))

(row7 "singlemath7/square-root" 1269899
  (let ((x (* 1f0 (/ (+ s 11) 128))))
    (round (* 8192 (realpart (sqrt x))))))

(row7 "complexmath7/log1p-shaped" 105408
  (let ((x (* #C(1d0 0.375d0) (/ (+ s 11) 128))))
    (round (* 8192 (realpart (log (+ 1 x)))))))

(row7 "complexmath7/phase-angle" 86896
  (let ((x (* #C(1d0 0.375d0) (/ (+ s 11) 128))))
    (round (* 8192 (realpart (atan x))))))

(row7 "complexmath7/damped-sine" 185640
  (let ((x (* #C(1d0 0.375d0) (/ (+ s 11) 128))))
    (round (* 8192 (realpart (* (exp (- x)) (sin x)))))))

(row7 "complexmath7/fractional-power" 50050
  (let ((x (* #C(1d0 0.375d0) (/ (+ s 11) 128))))
    (round (* 8192 (realpart (expt x 0.375d0))))))

(row7 "complexmath7/inverse-sinh" 24970
  (let ((x (* #C(1d0 0.375d0) (/ (+ s 11) 128))))
    (round (* 8192 (realpart (asinh x))))))

(row7 "complexmath7/square-root" 109459
  (let ((x (* #C(1d0 0.375d0) (/ (+ s 11) 128))))
    (round (* 8192 (realpart (sqrt x))))))

(row7 "floatparts7/decode-significand-bits" 605114
  (let* ((x (scale-float (+ 1.375d0 (/ s 128d0)) (- (* 17 s) 510))))
    (declare (ignorable x))
    (multiple-value-bind (m e sign) (integer-decode-float x) (+ (fold7 m) e sign))))

(row7 "floatparts7/scale-across-exponents" 1426495
  (let* ((x (scale-float (+ 1.375d0 (/ s 128d0)) (- (* 17 s) 510))))
    (declare (ignorable x))
    (round (scale-float x (- 515 (* 17 s))))))

(row7 "floatparts7/rational-exponent-range" 350159
  (let* ((x (scale-float (+ 1.375d0 (/ s 128d0)) (- (* 17 s) 510))))
    (declare (ignorable x))
    (let ((r (rational x))) (+ (fold7 (numerator r)) (fold7 (denominator r))))))

(row7 "floatparts7/shortest-rational-interval" 166728
  (let* ((x (scale-float (+ 1.375d0 (/ s 128d0)) (- (* 17 s) 510))))
    (declare (ignorable x))
    (let ((y (scale-float (+ 1.23456789012345d0 (/ s 128d0)) (- (* 17 s) 510)))) (interval-witness7 (rationalize y) y))))

(row7 "floatparts7/sign-transfer" 588710
  (let* ((x (scale-float (+ 1.375d0 (/ s 128d0)) (- (* 17 s) 510))))
    (declare (ignorable x))
    (round (* 2048 (float-sign (- x) (decode-float x))))))

(row7 "seqbulk7/stable-keyed-pair-vector" 31
  (let ((v (stable-sort (coerce *pairs7* 'vector) #'< :key #'car))) (cdr (aref v (+ 991 s)))))

(row7 "seqbulk7/stable-keyed-word-vector" 117
  (text7 (aref (stable-sort (copy-seq *words7*) #'char< :key (lambda (w) (char w (mod s 17)))) 513) s))

(row7 "seqbulk7/merge-strided-sublists" 671
  (let* ((l (loop for i from s below 4000 by 5 collect (cons i s))) (r (loop for i from 0 below 4000 by 7 collect (cons i s)))) (car (aref (merge 'vector l r #'< :key #'car) 871))))

(row7 "seqbulk7/last-key-occurrences" 197
  (let ((r (remove-duplicates *pairs7* :key #'car :start s))) (+ (length r) (cdar (last r)))))

(row7 "seqbulk7/mismatch-unaligned-copy" 206
  (let ((v (subseq *bytes7* s (+ s 8000)))) (incf (aref v (+ 7143 s)) (if (= (aref v (+ 7143 s)) 255) -1 1)) (mismatch v *bytes7* :start2 s)))

(row7 "seqbulk7/suffix-byte-search" 140
  (or (search (subseq *bytes7* (+ 14000 s) (+ 14024 s)) *bytes7* :start2 s) 0))

(row7 "seqbulk7/reverse-search-case-fold" 102
  (or (search (subseq *chars7* (+ 30 s) (+ 39 s)) *base7* :from-end t :test #'char-equal) 0))

(row7 "seqbulk7/count-masked-range" 151
  (count (mod s 16) *bytes7* :key (lambda (b) (logand b 15)) :start s))

(row7 "seqbulk7/delete-byte-range" 92
  (sample7 (delete-if #'oddp (copy-seq *bytes7*) :start s :count 3911 :from-end t) s))

(row7 "seqbulk7/substitute-last-matches" 145
  (sample7 (substitute-if s #'oddp *bytes7* :count 4001 :from-end t) s))

(row7 "seqbulk7/map-into-shifted-octets" 38
  (let ((v (copy-seq *bytes7*))) (sample7 (map-into v (lambda (a b) (logand 255 (+ a b s))) v *bytes7*) s)))

(row7 "seqbulk7/partition-by-key-reduce" 858
  (reduce #'logxor *pairs7* :key #'cdr :end (+ 1900 s) :initial-value s))

(row7 "seqbulk7/reverse-slice-to-list" 654
  (let ((l (coerce (reverse (subseq *bytes7* s (+ 5000 s))) 'list))) (+ (car l) (nth 3777 l))))

(row7 "strings7/stream-write-slices" 1434
  (text7 (with-output-to-string (o) (dotimes (i 37) (write-string *base7* o :start (+ s i) :end (+ s i 299)))) s))

(row7 "strings7/interleave-princ-lines" 4287
  (text7 (with-output-to-string (o) (dotimes (i 79) (princ (aref *words7* (+ i s)) o) (terpri o))) s))

(row7 "strings7/concatenate-mixed-widths" 507
  (text7 (concatenate 'string (subseq *base7* s 9000) *chars7* *base7*) s))

(row7 "strings7/capitalise-word-region" 232
  (text7 (string-capitalize *base7* :start s :end (+ s 13000)) s))

(row7 "strings7/nstring-downcase-range" 382
  (text7 (nstring-downcase (copy-seq *chars7*) :start s :end (- 16000 s)) s))

(row7 "strings7/last-unequal-folded-char" 517
  (let ((v (string-upcase *base7*))) (setf (char v (+ 11000 s)) #\Newline) (string-not-equal v *chars7*)))

(row7 "strings7/format-chunked-table" 605
  (text7 (format nil "~{~12,'0D~^/~}" (loop for i from s below (+ s 100) collect (* i i))) s))

(row7 "strings7/padded-fixed-decimal" 15186
  (text7 (format nil "~18,5,2F" (+ 0.3125d0 (/ s 8d0))) s))

(row7 "strings7/binding-print-base" 19064
  (let ((*print-base* (+ 2 (mod s 35))) (*print-radix* t)) (text7 (prin1-to-string (aref *small7* s)) s)))

(row7 "strings7/read-vector-of-ratios" 20364
  (let ((v (read-from-string (format nil "#(~D/19 ~D/31 ~D/47)" (+ 1 s) (+ 2 s) (+ 3 s))))) (numerator (reduce #'+ v))))

(row7 "strings7/uppercase-slice-write" 848
  (text7 (with-output-to-string (o) (write-string (string-upcase *base7* :start s :end 5000) o :start s :end 6000)) s))

(defparameter *lane-u87* (map '(simple-array (unsigned-byte 8) (*)) (lambda (b) b) *bytes7*))

(row7 "lane7/u8-lagged-difference" 1152
  (let ((v *lane-u87*))
    (declare (type (simple-array (unsigned-byte 8) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 13 s) below (+ 4000 s) sum (- (aref v i) (aref v (- i 13)))))))

(row7 "lane7/u8-indirect-gather" 2098
  (let ((v *lane-u87*))
    (declare (type (simple-array (unsigned-byte 8) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop with j = s for i below 2048 do (setf j (logand 8191 (+ (* j 13) 17))) sum (aref v j)))))

(row7 "lane7/u8-threshold-crossings" 3896
  (let ((v *lane-u87*))
    (declare (type (simple-array (unsigned-byte 8) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 1 s) below (+ 4000 s) count (and (< (aref v (1- i)) s) (>= (aref v i) s))))))

(row7 "lane7/u8-window-maximum" 1597
  (let ((v *lane-u87*))
    (declare (type (simple-array (unsigned-byte 8) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from s below (+ s 4000) by 4 sum (max (aref v i) (aref v (+ i 1)) (aref v (+ i 2)) (aref v (+ i 3)))))))

(defparameter *lane-s167* (map '(simple-array (signed-byte 16) (*)) (lambda (b) (- b 128)) *bytes7*))

(row7 "lane7/s16-lagged-difference" 1150
  (let ((v *lane-s167*))
    (declare (type (simple-array (signed-byte 16) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 13 s) below (+ 4000 s) sum (- (aref v i) (aref v (- i 13)))))))

(row7 "lane7/s16-indirect-gather" 2046
  (let ((v *lane-s167*))
    (declare (type (simple-array (signed-byte 16) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop with j = s for i below 2048 do (setf j (logand 8191 (+ (* j 13) 17))) sum (aref v j)))))

(row7 "lane7/s16-threshold-crossings" 2212
  (let ((v *lane-s167*))
    (declare (type (simple-array (signed-byte 16) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 1 s) below (+ 4000 s) count (and (< (aref v (1- i)) s) (>= (aref v i) s))))))

(row7 "lane7/s16-window-maximum" 2590
  (let ((v *lane-s167*))
    (declare (type (simple-array (signed-byte 16) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from s below (+ s 4000) by 4 sum (max (aref v i) (aref v (+ i 1)) (aref v (+ i 2)) (aref v (+ i 3)))))))

(defparameter *lane-u327* (map '(simple-array (unsigned-byte 32) (*)) (lambda (b) (* b 258)) *bytes7*))

(row7 "lane7/u32-lagged-difference" 1174
  (let ((v *lane-u327*))
    (declare (type (simple-array (unsigned-byte 32) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 13 s) below (+ 4000 s) sum (- (aref v i) (aref v (- i 13)))))))

(row7 "lane7/u32-indirect-gather" 1447
  (let ((v *lane-u327*))
    (declare (type (simple-array (unsigned-byte 32) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop with j = s for i below 2048 do (setf j (logand 8191 (+ (* j 13) 17))) sum (aref v j)))))

(row7 "lane7/u32-threshold-crossings" 3718
  (let ((v *lane-u327*))
    (declare (type (simple-array (unsigned-byte 32) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 1 s) below (+ 4000 s) count (and (< (aref v (1- i)) (* 256 s)) (>= (aref v i) (* 256 s)))))))

(row7 "lane7/u32-window-maximum" 1684
  (let ((v *lane-u327*))
    (declare (type (simple-array (unsigned-byte 32) (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from s below (+ s 4000) by 4 sum (max (aref v i) (aref v (+ i 1)) (aref v (+ i 2)) (aref v (+ i 3)))))))

(defparameter *lane-fix7* (map '(simple-array fixnum (*)) (lambda (b) (- b 192)) *bytes7*))

(row7 "lane7/fix-lagged-difference" 1146
  (let ((v *lane-fix7*))
    (declare (type (simple-array fixnum (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 13 s) below (+ 4000 s) sum (- (aref v i) (aref v (- i 13)))))))

(row7 "lane7/fix-indirect-gather" 1362
  (let ((v *lane-fix7*))
    (declare (type (simple-array fixnum (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop with j = s for i below 2048 do (setf j (logand 8191 (+ (* j 13) 17))) sum (aref v j)))))

(row7 "lane7/fix-threshold-crossings" 2159
  (let ((v *lane-fix7*))
    (declare (type (simple-array fixnum (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 1 s) below (+ 4000 s) count (and (< (aref v (1- i)) s) (>= (aref v i) s))))))

(row7 "lane7/fix-window-maximum" 3862
  (let ((v *lane-fix7*))
    (declare (type (simple-array fixnum (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from s below (+ s 4000) by 4 sum (max (aref v i) (aref v (+ i 1)) (aref v (+ i 2)) (aref v (+ i 3)))))))

(defparameter *lane-f327* (map '(simple-array single-float (*)) (lambda (b) (float (- b 100) 1f0)) *bytes7*))

(row7 "lane7/f32-lagged-difference" 387
  (let ((v *lane-f327*))
    (declare (type (simple-array single-float (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 13 s) below (+ 4000 s) sum (- (aref v i) (aref v (- i 13)))))))

(row7 "lane7/f32-indirect-gather" 1457
  (let ((v *lane-f327*))
    (declare (type (simple-array single-float (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop with j = s for i below 2048 do (setf j (logand 8191 (+ (* j 13) 17))) sum (aref v j)))))

(row7 "lane7/f32-threshold-crossings" 1156
  (let ((v *lane-f327*))
    (declare (type (simple-array single-float (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 1 s) below (+ 4000 s) count (and (< (aref v (1- i)) s) (>= (aref v i) s))))))

(row7 "lane7/f32-window-maximum" 2863
  (let ((v *lane-f327*))
    (declare (type (simple-array single-float (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from s below (+ s 4000) by 4 sum (max (aref v i) (aref v (+ i 1)) (aref v (+ i 2)) (aref v (+ i 3)))))))

(defparameter *lane-f647* (map '(simple-array double-float (*)) (lambda (b) (float (- b 100) 1d0)) *bytes7*))

(row7 "lane7/f64-lagged-difference" 518
  (let ((v *lane-f647*))
    (declare (type (simple-array double-float (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 13 s) below (+ 4000 s) sum (- (aref v i) (aref v (- i 13)))))))

(row7 "lane7/f64-indirect-gather" 1840
  (let ((v *lane-f647*))
    (declare (type (simple-array double-float (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop with j = s for i below 2048 do (setf j (logand 8191 (+ (* j 13) 17))) sum (aref v j)))))

(row7 "lane7/f64-threshold-crossings" 875
  (let ((v *lane-f647*))
    (declare (type (simple-array double-float (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from (+ 1 s) below (+ 4000 s) count (and (< (aref v (1- i)) s) (>= (aref v i) s))))))

(row7 "lane7/f64-window-maximum" 3598
  (let ((v *lane-f647*))
    (declare (type (simple-array double-float (*)) v) (optimize (speed 3) (safety 1)))
    (round (loop for i from s below (+ s 4000) by 4 sum (max (aref v i) (aref v (+ i 1)) (aref v (+ i 2)) (aref v (+ i 3)))))))

(defparameter *plane-octet7*
  (let ((v (make-array '(37 89) :element-type '(unsigned-byte 8))))
    (dotimes (i (array-total-size v) v) (setf (row-major-aref v i) (logand i 255)))))

(row7 "layout7/octet-strided-columns" 5497
  (let ((a *plane-octet7*)) (declare (type (simple-array (unsigned-byte 8) (37 89)) a))
    (round (loop for j from s below (+ s 23) sum (loop for i below 37 sum (aref a i j))))))

(row7 "layout7/octet-flattened-diagonal" 1506
  (let ((a *plane-octet7*)) (declare (type (simple-array (unsigned-byte 8) (* *)) a))
    (round (loop for i from s below (+ s 1499) sum (row-major-aref a (mod (* 91 i) 3293))))))

(row7 "layout7/octet-displaced-over-plane" 5973
  (let ((v (make-array 2048 :element-type '(unsigned-byte 8) :displaced-to *plane-octet7* :displaced-index-offset s)))
    (round (loop for i below 2048 by 3 sum (aref v i)))))

(row7 "layout7/octet-fill-pointer-recycle" 4054
  (let ((v (make-array 256 :element-type '(unsigned-byte 8) :fill-pointer 0)))
    (round (loop for i from s below (+ s 1700) do (vector-push (logand i 255) v) when (= (length v) 255) sum (prog1 (* (+ 1 (mod i 13)) (aref v 234)) (setf (fill-pointer v) 0))))))

(defparameter *plane-bit7*
  (let ((v (make-array '(37 89) :element-type 'bit)))
    (dotimes (i (array-total-size v) v) (setf (row-major-aref v i) (logand i 1)))))

(row7 "layout7/bit-strided-columns" 5818
  (let ((a *plane-bit7*)) (declare (type (simple-array bit (37 89)) a))
    (round (loop for j from s below (+ s 23) sum (loop for i below 37 sum (aref a i j))))))

(row7 "layout7/bit-flattened-diagonal" 2997
  (let ((a *plane-bit7*)) (declare (type (simple-array bit (* *)) a))
    (round (loop for i from s below (+ s 1499) sum (row-major-aref a (mod (* 91 i) 3293))))))

(row7 "layout7/bit-displaced-over-plane" 6179
  (let ((v (make-array 2048 :element-type 'bit :displaced-to *plane-bit7* :displaced-index-offset s)))
    (round (loop for i below 2048 by 3 sum (aref v i)))))

(row7 "layout7/bit-fill-pointer-recycle" 3749
  (let ((v (make-array 256 :element-type 'bit :fill-pointer 0)))
    (round (loop for i from s below (+ s 1700) do (vector-push (logand i 1) v) when (= (length v) 255) sum (prog1 (* (+ 1 (mod i 13)) (aref v 234)) (setf (fill-pointer v) 0))))))

(defparameter *plane-double7*
  (let ((v (make-array '(37 89) :element-type 'double-float)))
    (dotimes (i (array-total-size v) v) (setf (row-major-aref v i) (float (logand i 255) 1d0)))))

(row7 "layout7/double-strided-columns" 2994
  (let ((a *plane-double7*)) (declare (type (simple-array double-float (37 89)) a))
    (round (loop for j from s below (+ s 23) sum (loop for i below 37 sum (aref a i j))))))

(row7 "layout7/double-flattened-diagonal" 2402
  (let ((a *plane-double7*)) (declare (type (simple-array double-float (* *)) a))
    (round (loop for i from s below (+ s 1499) sum (row-major-aref a (mod (* 91 i) 3293))))))

(row7 "layout7/double-displaced-over-plane" 5302
  (let ((v (make-array 2048 :element-type 'double-float :displaced-to *plane-double7* :displaced-index-offset s)))
    (round (loop for i below 2048 by 3 sum (aref v i)))))

(row7 "layout7/double-fill-pointer-recycle" 3982
  (let ((v (make-array 256 :element-type 'double-float :fill-pointer 0)))
    (round (loop for i from s below (+ s 1700) do (vector-push (float (logand i 255) 1d0) v) when (= (length v) 255) sum (prog1 (* (+ 1 (mod i 13)) (aref v 234)) (setf (fill-pointer v) 0))))))

(row7 "textchar7/base-ascii-hex-fold" 4436
  (let ((v *base7*)) (declare (type simple-base-string v))
    (loop for i from s below (+ s 2000) for x = (digit-char-p (schar v i) 16) when x sum x)))

(row7 "textchar7/base-ci-range-test" 556
  (let ((v *base7*)) (declare (type simple-base-string v))
    (loop for i from s below (+ s 2000) count (char-not-greaterp #\a (schar v i) #\m))))

(row7 "textchar7/base-compare-shifted" 696
  (let ((v *base7*)) (declare (type simple-base-string v))
    (loop for i from s below (+ s 2000) count (and (alpha-char-p (schar v i)) (alpha-char-p (schar v (+ i 19))) (char-lessp (schar v i) (schar v (+ i 19)))))))

(row7 "textchar7/base-map-swapcase" 81
  (let ((v *base7*)) (declare (type simple-base-string v))
    (text7 (map 'string (lambda (c) (if (upper-case-p c) (char-downcase c) (char-upcase c))) v) s)))

(row7 "textchar7/base-bounded-find-last" 46013
  (let ((v *base7*)) (declare (type simple-base-string v))
    (or (position (schar v (+ 19 s)) v :from-end t :end (+ s 2001) :test #'char-equal) 0)))

(defparameter *widechars7* (map '(simple-array character (*)) #'identity *chars7*))

(row7 "textchar7/wide-ascii-hex-fold" 1466
  (let ((v *widechars7*)) (declare (type (simple-array character (*)) v))
    (loop for i from s below (+ s 2000) for x = (digit-char-p (schar v i) 16) when x sum x)))

(row7 "textchar7/wide-ci-range-test" 553
  (let ((v *widechars7*)) (declare (type (simple-array character (*)) v))
    (loop for i from s below (+ s 2000) count (char-not-greaterp #\a (schar v i) #\m))))

(row7 "textchar7/wide-compare-shifted" 795
  (let ((v *widechars7*)) (declare (type (simple-array character (*)) v))
    (loop for i from s below (+ s 2000) count (and (alpha-char-p (schar v i)) (alpha-char-p (schar v (+ i 19))) (char-lessp (schar v i) (schar v (+ i 19)))))))

(row7 "textchar7/wide-map-swapcase" 51
  (let ((v *widechars7*)) (declare (type (simple-array character (*)) v))
    (text7 (map 'string (lambda (c) (if (upper-case-p c) (char-downcase c) (char-upcase c))) v) s)))

(row7 "textchar7/wide-bounded-find-last" 45976
  (let ((v *widechars7*)) (declare (type (simple-array character (*)) v))
    (or (position (schar v (+ 19 s)) v :from-end t :end (+ s 2001) :test #'char-equal) 0)))

(row7 "packedbit7/shifted-xor-distance" 18963
  (let* ((a *bits7*) (b *bits-b7*))
    (declare (ignorable a b))
    (count 1 (bit-xor (subseq a s (+ s 8000)) (subseq b (+ s 1) (+ s 8001))))))

(row7 "packedbit7/inplace-ternary" 15515
  (let* ((a *bits7*) (b *bits-b7*))
    (declare (ignorable a b))
    (let ((x (subseq a s (+ s 8000))) (y (subseq b s (+ s 8000)))) (bit-nand x y t) (count 1 (bit-andc1 y x t)))))

(row7 "packedbit7/reverse-run-transitions" 304
  (let* ((a *bits7*) (b *bits-b7*))
    (declare (ignorable a b))
    (let ((x (subseq a s 8051))) (count 1 (bit-xor x (reverse x))))))

(row7 "packedbit7/sbit-strided-word" 32526
  (let* ((a *bits7*) (b *bits-b7*))
    (declare (ignorable a b))
    (loop with w = 0 for i from s below (+ s 2048) by 5 do (setf w (logior (logand 65535 (ash w 1)) (sbit a i))) finally (return w))))

(row7 "packedbit7/rank-window" 315
  (let* ((a *bits7*) (b *bits-b7*))
    (declare (ignorable a b))
    (loop for i from s below (+ s 1900) by 31 sum (count 1 a :start i :end (+ i 123)))))

(row7 "packedbit7/fill-unaligned-replace" 166
  (let* ((a *bits7*) (b *bits-b7*))
    (declare (ignorable a b))
    (let ((v (copy-seq a))) (fill v 1 :start (+ s 9) :end (+ s 8257)) (replace v b :start1 (+ s 237) :end1 (+ s 1333) :start2 19) (count 1 v))))

(defstruct knot7 (tag 0 :type fixnum) (next 0 :type fixnum) (weight 0d0 :type double-float))
(defparameter *knots7*
  (map 'simple-vector (lambda (i) (make-knot7 :tag i :next (mod (+ 97 (* 7 i)) 509)
                                             :weight (float (mod (* 19 i) 63) 1d0)))
       (loop for i below 509 collect i)))
(defun hop7 (v j)
  (let ((k (svref v j))) (values (knot7-next k) (knot7-tag k) (knot7-weight k))))
(declaim (notinline boxed7))
(defun boxed7 (x bias) (declare (double-float x bias)) (+ bias (* 0.5d0 x)))
(defun tail7 (n a b)
  (declare (fixnum n a b))
  (if (zerop n) (logxor a b)
      (tail7 (1- n) b (logand 65535 (+ a (* 3 b))))))
(defun choose7 (k) (etypecase k (knot7 (knot7-tag k)) (integer (logand k 255))
                      (character (char-code k)) (cons (cdr k)) (double-float (round k))))
(defparameter *mixed7* (map 'simple-vector (lambda (i)
  (case (mod i 5) (0 (svref *knots7* i)) (1 i) (2 (code-char (+ 35 (mod i 80))))
                  (3 (cons i (1+ i))) (4 (float i 1d0)))) (loop for i below 509 collect i)))
(defun dot-stack7 (a b c)
  (let ((v (vector a b c))) (declare (dynamic-extent v))
    (loop for x across v for w from 1 sum (* w x))))
(defun sum-rest7 (&rest xs) (declare (dynamic-extent xs)) (reduce #'+ xs))
(defun digit-step7 (x y) (values (logand 65535 (+ x y)) (logand 65535 (- x y)) (logxor x y)))


(row7 "calling7/struct-linked-triples" 2757
  (loop with j = s repeat 503 sum (multiple-value-bind (next tag weight) (hop7 *knots7* j) (setf j next) (+ tag (round weight)))))

(row7 "calling7/struct-indirect-slot-dot" 6737
  (loop for i from s below (+ s 256) for k = (svref *knots7* i) sum (round (* (knot7-weight k) (knot7-weight (svref *knots7* (knot7-next k)))))))

(row7 "calling7/float-call-chain" 3718
  (loop with x = 0d0 for i from s below (+ s 512) do (setf x (boxed7 x (float (logand i 15) 1d0))) finally (return (round (* 2048 x)))))

(row7 "calling7/float-local-inline" 1690
  (flet ((step7 (x y) (+ (* x 0.5d0) y))) (declare (inline step7)) (loop with x = 0d0 for i from s below (+ s 512) do (setf x (step7 x (float (logand i 15) 1d0))) finally (return (round (* 2048 x))))))

(row7 "calling7/typed-tail-permutation" 6637
  (tail7 1024 s 3))

(row7 "calling7/mixed-etypecase-scan" 5491
  (loop for i from s below (+ s 400) sum (choose7 (svref *mixed7* i))))

(row7 "calling7/stack-vector-three" 883
  (loop for i from s below (+ s 512) sum (dot-stack7 i (+ 13 i) (- i 17))))

(row7 "calling7/dynamic-rest-six" 787
  (loop for i from s below (+ s 400) sum (sum-rest7 i s (- i) 31 (logxor i s) 19)))

(row7 "calling7/multiple-values-feedback" 2229
  (loop with a = s with b = 19 with c = 11 repeat 400 do (multiple-value-setq (c a b) (digit-step7 (logxor a c) b)) finally (return (+ a b c))))

(row7 "calling7/mv-call-all-three" 523
  (loop for i from s below (+ s 400) sum (multiple-value-call #'sum-rest7 (digit-step7 i s) (digit-step7 s (+ 9 i)))))

(row7 "calling7/apply-spread-48" 29867
  (apply #'sum-rest7 s (loop for i from s below (+ s 48) collect (logxor i 77))))

(defun key7 (kind i)
  (let ((w (aref *words7* (mod i 1024))))
    (ecase kind
      (:tree (list (list (subseq w 0 9) (list i)) (list (cdr (assoc (logand i 255) *pairs7*)))))
      (:vector (vector (copy-seq w) (vector i (+ i 7))))
      (:bits (subseq *bits7* i (+ i 121)))
      (:ratio (/ (aref *mid7* (logand i 63)) (+ 1 (* 2 i)))))))


(defparameter *keys-tree7* (coerce (loop for i below 512 collect (key7 :tree i)) 'vector))
(defparameter *copy-tree7* (coerce (loop for i below 512 collect (key7 :tree i)) 'vector))
(defparameter *table-tree7* (let ((h (make-hash-table :test #'equal)))
  (dotimes (i 512 h) (setf (gethash (aref *keys-tree7* i) h) i))))

(row7 "keytable7/tree-equal-copy-probes" 449
  (loop for i from s below (+ s 400) sum (gethash (aref *copy-tree7* i) *table-tree7* 0)))

(row7 "keytable7/tree-reinsert-copy" 167
  (let ((h (make-hash-table :test #'equal))) (loop for i from s below (+ s 400) do (setf (gethash (aref *keys-tree7* i) h) i)) (loop for i from s below (+ s 400) sum (incf (gethash (aref *copy-tree7* i) h 0)))))

(defparameter *keys-vector7* (coerce (loop for i below 512 collect (key7 :vector i)) 'vector))
(defparameter *copy-vector7* (coerce (loop for i below 512 collect (key7 :vector i)) 'vector))
(defparameter *table-vector7* (let ((h (make-hash-table :test #'equalp)))
  (dotimes (i 512 h) (setf (gethash (aref *keys-vector7* i) h) i))))

(row7 "keytable7/vector-equal-copy-probes" 222
  (loop for i from s below (+ s 400) sum (gethash (aref *copy-vector7* i) *table-vector7* 0)))

(row7 "keytable7/vector-reinsert-copy" 46
  (let ((h (make-hash-table :test #'equalp))) (loop for i from s below (+ s 400) do (setf (gethash (aref *keys-vector7* i) h) i)) (loop for i from s below (+ s 400) sum (incf (gethash (aref *copy-vector7* i) h 0)))))

(defparameter *keys-bits7* (coerce (loop for i below 512 collect (key7 :bits i)) 'vector))
(defparameter *copy-bits7* (coerce (loop for i below 512 collect (key7 :bits i)) 'vector))
(defparameter *table-bits7* (let ((h (make-hash-table :test #'equal)))
  (dotimes (i 512 h) (setf (gethash (aref *keys-bits7* i) h) i))))

(row7 "keytable7/bits-equal-copy-probes" 1229
  (loop for i from s below (+ s 400) sum (gethash (aref *copy-bits7* i) *table-bits7* 0)))

(row7 "keytable7/bits-reinsert-copy" 376
  (let ((h (make-hash-table :test #'equal))) (loop for i from s below (+ s 400) do (setf (gethash (aref *keys-bits7* i) h) i)) (loop for i from s below (+ s 400) sum (incf (gethash (aref *copy-bits7* i) h 0)))))

(defparameter *keys-ratio7* (coerce (loop for i below 512 collect (key7 :ratio i)) 'vector))
(defparameter *copy-ratio7* (coerce (loop for i below 512 collect (key7 :ratio i)) 'vector))
(defparameter *table-ratio7* (let ((h (make-hash-table :test #'eql)))
  (dotimes (i 512 h) (setf (gethash (aref *keys-ratio7* i) h) i))))

(row7 "keytable7/ratio-equal-copy-probes" 226
  (loop for i from s below (+ s 400) sum (gethash (aref *copy-ratio7* i) *table-ratio7* 0)))

(row7 "keytable7/ratio-reinsert-copy" 60
  (let ((h (make-hash-table :test #'eql))) (loop for i from s below (+ s 400) do (setf (gethash (aref *keys-ratio7* i) h) i)) (loop for i from s below (+ s 400) sum (incf (gethash (aref *copy-ratio7* i) h 0)))))

(defun compact7 (n x)
  (declare (type (unsigned-byte 16) n x))
  (values (logand 65535 (+ x (ash n 1))) (logand 65535 (logxor x (ash n -1)))))

(row7 "word7/packed-add-carry" 10419
  (locally (declare (optimize (speed 3) (safety 1)))
    (loop with x of-type (unsigned-byte 16) = s for i of-type fixnum below 768
          do (setf x (logand 65535 (logand 65535 (+ (logand 255 x) (ash (logand 255 (+ x i)) 8) s)))) finally (return x))))

(row7 "word7/swizzle-nibbles" 11378
  (locally (declare (optimize (speed 3) (safety 1)))
    (loop with x of-type (unsigned-byte 16) = s for i of-type fixnum below 768
          do (setf x (logand 65535 (logxor i (dpb (ldb (byte 4 3) x) (byte 4 11) x)))) finally (return x))))

(row7 "word7/signed-saturate" 6310
  (locally (declare (optimize (speed 3) (safety 1)))
    (loop with x of-type (unsigned-byte 16) = s for i of-type fixnum below 768
          do (setf x (logand 65535 (logand 65535 (+ (max -511 (min 511 (- (logand x 1023) i))) (* 7 x))))) finally (return x))))

(row7 "word7/gray-inverse-stage" 11636
  (locally (declare (optimize (speed 3) (safety 1)))
    (loop with x of-type (unsigned-byte 16) = s for i of-type fixnum below 768
          do (setf x (logand 65535 (logxor i x (ash x -1) (ash x -2) (ash x -4)))) finally (return x))))

(row7 "word7/rotate-word" 12444
  (locally (declare (optimize (speed 3) (safety 1)))
    (loop with x of-type (unsigned-byte 16) = s for i of-type fixnum below 768
          do (setf x (logand 65535 (logxor i (logand 65535 (logior (ash x 5) (ash x -11)))))) finally (return x))))

(row7 "word7/quotient-residue-mix" 5671
  (locally (declare (optimize (speed 3) (safety 1)))
    (loop with x of-type (unsigned-byte 16) = s for i of-type fixnum below 768
          do (setf x (logand 65535 (multiple-value-bind (q r) (floor x 251) (logxor i (+ q (ash r 8)))))) finally (return x))))

(row7 "word7/absdiff-predictor" 6310
  (locally (declare (optimize (speed 3) (safety 1)))
    (loop with x of-type (unsigned-byte 16) = s for i of-type fixnum below 768
          do (setf x (logand 65535 (logand 65535 (+ (* 3 (abs (- x (ash i 5)))) s)))) finally (return x))))

(row7 "word7/two-value-scramble" 4766
  (locally (declare (optimize (speed 3) (safety 1)))
    (loop with x of-type (unsigned-byte 16) = s for i of-type fixnum below 768
          do (setf x (logand 65535 (multiple-value-bind (a b) (compact7 i x) (logxor a b (* 3 s))))) finally (return x))))

(row7 "word7/four-way-selector" 6737
  (locally (declare (optimize (speed 3) (safety 1)))
    (loop with x of-type (unsigned-byte 16) = s for i of-type fixnum below 768
          do (setf x (logand 65535 (case (logand x 3) (0 (+ i (ash x -1))) (1 (logxor i x)) (2 (logand 65535 (+ i (* 7 x)))) (3 (- x (ash x -3)))))) finally (return x))))

(defparameter *spectrum7* (map '(simple-array (complex double-float) (*))
  (lambda (b) (complex (/ (- b 111) 256d0) (/ (- 77 b) 512d0))) *bytes7*))
(defun rotate-phase7 (z) (declare (type (complex double-float) z)) (* z #C(0d0 1d0)))
(declaim (notinline spill-z7))
(defun spill-z7 (z) (values (realpart z) (imagpart z)))


(row7 "spectral7/conjugate-correlation" 17655
  (let ((v *spectrum7*)) (declare (type (simple-array (complex double-float) (*)) v))
    (round (* 128 (loop for i from s below (+ s 512) for z = (aref v i) for w = (aref v (+ i 13)) sum (realpart (* (conjugate z) w)) of-type double-float)))))

(row7 "spectral7/imaginary-cross" 17655
  (let ((v *spectrum7*)) (declare (type (simple-array (complex double-float) (*)) v))
    (round (* 128 (loop for i from s below (+ s 512) for z = (aref v i) for w = (aref v (+ i 13)) sum (imagpart (* z (conjugate w))) of-type double-float)))))

(row7 "spectral7/inverse-energy" 10240
  (let ((v *spectrum7*)) (declare (type (simple-array (complex double-float) (*)) v))
    (round (* 128 (loop for i from s below (+ s 512) for z = (aref v i) for w = (aref v (+ i 13)) sum (realpart (/ z (+ #C(1.25d0 0.5d0) w))) of-type double-float)))))

(row7 "spectral7/phasor-call" 1234
  (let ((v *spectrum7*)) (declare (type (simple-array (complex double-float) (*)) v))
    (round (* 128 (loop for i from s below (+ s 512) for z = (aref v i) for w = (aref v (+ i 13)) sum (imagpart (rotate-phase7 (+ z w))) of-type double-float)))))

(row7 "spectral7/boxed-components" 1158
  (let ((v *spectrum7*)) (declare (type (simple-array (complex double-float) (*)) v))
    (round (* 128 (loop for i from s below (+ s 512) for z = (aref v i) for w = (aref v (+ i 13)) sum (multiple-value-bind (a b) (spill-z7 z) (- (* a (imagpart w)) (* b (realpart w)))) of-type double-float)))))

(row7 "spectral7/radius-weight" 4414
  (let ((v *spectrum7*)) (declare (type (simple-array (complex double-float) (*)) v))
    (round (* 128 (loop for i from s below (+ s 512) for z = (aref v i) for w = (aref v (+ i 13)) sum (* (abs z) (realpart w)) of-type double-float)))))

(row7 "spectral7/complex-projection" 230
  (let ((v *spectrum7*)) (declare (type (simple-array (complex double-float) (*)) v))
    (round (* 128 (loop for i from s below (+ s 512) for z = (aref v i) for w = (aref v (+ i 13)) sum (realpart (sqrt (+ #C(1.5d0 0.25d0) (* z w)))) of-type double-float)))))

(defclass node7 () ((cost :initarg :cost :accessor cost7)))
(defclass branch7 (node7) ()) (defclass leaf7 (node7) ())
(defgeneric price7 (left right salt))
(defmethod price7 ((a node7) (b node7) s) (+ (cost7 a) (cost7 b) s))
(defmethod price7 ((a branch7) (b leaf7) s) (logxor (cost7 a) (cost7 b) s))
(defmethod price7 ((a leaf7) (b branch7) s) (- (cost7 b) (cost7 a) s))
(defmethod price7 :around ((a leaf7) (b leaf7) s) (declare (ignorable s)) (+ 3 (call-next-method)))
(defparameter *nodes7* (map 'vector (lambda (x) (make-instance
   (if (oddp x) 'branch7 'leaf7) :cost x)) (subseq *bytes7* 0 1024)))
(defun invoke7 (fn a b s) (funcall fn a b s))


(row7 "objects7/two-axis-mixed-cache" 486
  (let* ((v *nodes7*))
    (declare (ignorable v))
    (loop for i from s below (+ s 800) sum (price7 (aref v i) (aref v (+ i 29)) s))))

(row7 "objects7/fixed-left-changing-right" 605
  (let* ((v *nodes7*))
    (declare (ignorable v))
    (let ((a (aref v s))) (loop for i below 800 sum (price7 a (aref v i) i)))))

(row7 "objects7/around-method-diagonal" 660
  (let* ((v *nodes7*))
    (declare (ignorable v))
    (loop for i from s below (+ s 800) for a = (aref v i) sum (price7 a a s))))

(row7 "objects7/funcall-generic-argument" 499
  (let* ((v *nodes7*))
    (declare (ignorable v))
    (loop for i from s below (+ s 800) sum (invoke7 #'price7 (aref v i) (aref v (+ i 7)) s))))

(row7 "objects7/slot-vs-inherited-accessor" 917
  (let* ((v *nodes7*))
    (declare (ignorable v))
    (loop for i from s below (+ s 800) sum (- (slot-value (aref v i) 'cost) (cost7 (aref v (+ i 5)))))))

(row7 "objects7/fresh-class-cluster" 2809
  (let* ((v *nodes7*))
    (declare (ignorable v))
    (let ((l (loop for i from s below (+ s 128) collect (make-instance (if (logbitp 1 i) 'branch7 'leaf7) :cost i)))) (loop for (a b) on l while b sum (price7 a b s)))))

(row7 "packing7/u8-vector-to-string-map" 58
  (text7 (map 'simple-base-string (lambda (b) (code-char (+ 32 (mod (+ s b) 90)))) *bytes7*) s))

(row7 "packing7/list-to-packed-bits" 419
  (let ((v (coerce (loop for i from s below (+ s 4096) collect (logand i 1)) 'simple-bit-vector))) (+ (count 1 v) (sbit v 711))))

(row7 "packing7/widen-octets-to-words" 368
  (sample7 (coerce (subseq *bytes7* s 8000) '(simple-array (unsigned-byte 16) (*))) s))

(row7 "packing7/split-then-join-octets" 190
  (sample7 (concatenate '(vector (unsigned-byte 8)) (subseq *bytes7* 5000) (subseq *bytes7* s 5000)) s))

(row7 "packing7/overlapping-copy-backward" 8127
  (let ((v (copy-seq *bytes7*))) (replace v v :start1 (+ s 7) :end1 14800 :start2 s) (+ (aref v 13007) (sample7 v s))))

(row7 "packing7/overlapping-copy-forward" 9660
  (let ((v (copy-seq *bytes7*))) (replace v v :start2 (+ s 7) :end2 14800 :start1 s) (+ (aref v 13007) (sample7 v s))))

(row7 "packing7/double-block-initialize" 2352
  (let ((v (make-array 8192 :element-type 'double-float :initial-element (float s 1d0)))) (replace v *lane-f647* :start1 s :end1 (+ s 4000) :start2 (+ 17 s)) (round (+ (aref v 512) (aref v 7000)))))

(row7 "packing7/resize-with-fill-pointer" 2212
  (let ((v (make-array 64 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 63 :initial-element s))) (dotimes (i 1000) (vector-push-extend (logand 255 (+ i s)) v 71)) (sample7 v s)))

(row7 "packing7/long-vector-apply-min" 34462
  (apply #'min s (loop for i from s below (+ s 40) collect (- (aref *bytes7* i) 100))))

(row7 "packing7/stream-copy-partial-reads" 345
  (let ((buf (make-string 137))) (with-input-from-string (in *chars7* :start s) (loop for n = (read-sequence buf in) while (plusp n) sum (+ n (char-code (char buf (1- n))))))))

(defparameter *patterns7* (pool7 (lambda (s)
  (let ((k (+ 7 (mod s 19)))) (cons (make-array 128 :element-type 'bit :initial-element 1)
                                       (make-string k :initial-element #\a))))))


(row7 "scan7/list-search-key-window" 1176
  (or (search (subseq *pairs7* (+ 1200 s) (+ 1207 s)) *pairs7* :key #'car :test #'=) 0))

(row7 "scan7/bit-search-failed-prefix" 4
  (let ((p (copy-seq (car (aref *patterns7* s)))) (v (make-array (+ 4096 s) :element-type 'bit :initial-element 1))) (setf (sbit p 127) 0 (sbit v (+ 3999 s)) 0) (search p v)))

(row7 "scan7/string-search-periodic-prefix" 13
  (let* ((p (concatenate 'string (cdr (aref *patterns7* s)) "b")) (v (make-string (+ 8192 s) :initial-element #\a))) (setf (char v 8000) #\b) (search p v)))

(row7 "scan7/mismatch-from-end-offset" 160
  (let ((v (subseq *bytes7* s (+ s 8192)))) (setf (aref v (+ 79 s)) (logxor 255 (aref v (+ 79 s)))) (mismatch v *bytes7* :start2 s :end2 (+ s 8192) :from-end t)))

(row7 "scan7/first-different-record-key" 1195
  (let ((l (subseq *pairs7* s (+ s 1000)))) (setf (nth (+ 889 s) l) (cons -1 s)) (mismatch l *pairs7* :start2 s :key #'car)))

(row7 "scan7/trim-runtime-character-bag" 499
  (let ((bag (subseq *base7* s (+ s 9)))) (text7 (string-trim bag (concatenate 'string bag bag *base7* bag)) s)))

(row7 "scan7/position-long-run-key" 1469
  (or (position-if (lambda (i) (= i s)) *pairs7* :key #'car :from-end t) 0))

(row7 "conversion7/double-near-unit-ratio" 132
  (let* ((a (aref *mid7* s)) (b (aref *mid7* (logxor s 3))))
    (declare (ignorable a b))
    (round (* 8192 (float (/ (+ a b) (+ a (* 2 b))) 1d0)))))

(row7 "conversion7/long-near-unit-ratio" 137
  (let* ((a (aref *mid7* s)) (b (aref *mid7* (logxor s 3))))
    (declare (ignorable a b))
    (round (* 8192 (float (/ (- a b) (+ a b)) 1l0)))))

(row7 "conversion7/single-midpoint-rational" 2583
  (let* ((a (aref *mid7* s)) (b (aref *mid7* (logxor s 3))))
    (declare (ignorable a b))
    (round (* 8388608 (float (/ (+ (* a (+ 16777217 (* 2 s))) (if (oddp s) -1 1)) (ash a 24)) 1f0)))))

(row7 "conversion7/ratio-log-near-unity" 135
  (let* ((a (aref *mid7* s)) (b (aref *mid7* (logxor s 3))))
    (declare (ignorable a b))
    (round (* 16384 (log (float (/ (+ a b) a) 1d0))))))

(row7 "conversion7/giant-hex-reader" 604
  (let* ((a (aref *mid7* s)) (b (aref *mid7* (logxor s 3))))
    (declare (ignorable a b))
    (fold7 (read-from-string (concatenate 'string "#x-" (aref *digits167* s))))))

(row7 "conversion7/ratio-reader-reduction" 36
  (let* ((a (aref *mid7* s)) (b (aref *mid7* (logxor s 3))))
    (declare (ignorable a b))
    (fold7 (numerator (read-from-string (format nil "~D/~D" (* a 91) (* b 91)))))))

(row7 "conversion7/scientific-field-roundtrip" 7226
  (let* ((a (aref *mid7* s)) (b (aref *mid7* (logxor s 3))))
    (declare (ignorable a b))
    (round (* 8192 (read-from-string (format nil "~,9E" (/ (+ 7d0 s) 131d0)))))))

(row7 "conversion7/spell-index-cardinal" 56041
  (let* ((a (aref *mid7* s)) (b (aref *mid7* (logxor s 3))))
    (declare (ignorable a b))
    (last-word7 (format nil "~R" (+ 328000 s)) s)))

(row7 "conversion7/spell-index-ordinal" 55647
  (let* ((a (aref *mid7* s)) (b (aref *mid7* (logxor s 3))))
    (declare (ignorable a b))
    (last-word7 (format nil "~:R" (+ 328000 s)) s)))

;;; Number theory and exact algebra.
(defun modpow7 (b e m)
  (loop with r = 1 while (plusp e)
        do (when (oddp e) (setf r (mod (* r b) m)))
           (setf b (mod (* b b) m) e (ash e -1))
        finally (return r)))
(defun probable7 (n)
  (let ((d (1- n)) (k 0))
    (loop while (evenp d) do (incf k) (setf d (ash d -1)))
    (every (lambda (base)
             (let ((x (modpow7 base d n)))
               (or (= x 1) (= x (1- n))
                   (loop repeat (1- k) thereis (= (setf x (mod (* x x) n)) (1- n))))))
           '(2 3 5 7 11))))
(defun rsa7 (s)
  (flet ((prime (offset)
           (loop for n from (+ (ash 1 73) (* 2 (+ s offset)) 1) by 2
                 when (probable7 n) return n)))
    (let* ((p (prime 203)) (q (prime 8051)) (n (* p q)))
      (fold7 (modpow7 (+ 314159 s) 65537 n)))))
(defun chud7 (a b)
  (if (= (1+ a) b)
      (if (zerop a) (values 1 1 13591409)
          (let* ((p (* (- (* 6 a) 5) (1- (* 2 a)) (1- (* 6 a))))
                 (q (* a a a 10939058860032000))
                 (v (* p (+ 13591409 (* 545140134 a)))))
            (values p q (if (oddp a) (- v) v))))
      (let ((m (ash (+ a b) -1)))
        (multiple-value-bind (lp lq lt) (chud7 a m)
          (multiple-value-bind (rp rq rt) (chud7 m b)
            (values (* lp rp) (* lq rq) (+ (* lt rq) (* lp rt))))))))
(defun pi7 (s)
  (let* ((digits (+ 5000 s)) (scale (expt 10 digits)))
    (multiple-value-bind (p q series) (chud7 0 (+ 2 (floor digits 14)))
      (declare (ignore p))
      (fold7 (floor (* q 426880 (isqrt (* 10005 scale scale))) series)))))
(defun convolution7 (a b)
  (let* ((n (length a)) (c (make-array (1- (* n 2)) :initial-element 0)))
    (dotimes (i n c) (dotimes (j n) (incf (aref c (+ i j)) (* (aref a i) (aref b j)))))))
(defun karatsuba7 (a b)
  (let ((n (length a)))
    (if (<= n 8) (convolution7 a b)
        (let* ((m (floor n 2)) (al (subseq a 0 m)) (ah (subseq a m))
               (bl (subseq b 0 m)) (bh (subseq b m))
               (low (karatsuba7 al bl)) (high (karatsuba7 ah bh))
               (cross (karatsuba7 (map 'vector #'+ al ah) (map 'vector #'+ bl bh)))
               (out (make-array (1- (* 2 n)) :initial-element 0)))
          (dotimes (i (length low) out)
            (incf (aref out i) (aref low i))
            (incf (aref out (+ m i)) (- (aref cross i) (aref high i) (aref low i)))
            (incf (aref out (+ n i)) (aref high i)))))))
(defun poly7 (fn s)
  (let ((c (funcall fn (subseq *small7* 0 32) (subseq *small7* (mod s 32) (+ 32 (mod s 32))))))
    (loop for x across c sum (fold7 x))))
(defun bernstein7 (s)
  (let ((v (coerce (loop for i below 24 collect (aref *bytes7* (+ i s))) 'vector))
        (x (/ (+ s 1) 67)))
    (loop for k from 23 downto 1 do
      (dotimes (j k) (setf (aref v j) (+ (* (- 1 x) (aref v j)) (* x (aref v (1+ j)))))))
    (fold7 (numerator (aref v 0)))))
(defun sturm7 (s)
  ;; Count distinct real roots in an interval by signed polynomial remainders.
  (labels ((trim (p) (loop while (and p (zerop (car p))) do (pop p)) p)
           (remain (a b) (loop while (>= (length a) (length b)) do
                           (let ((f (/ (car a) (car b))))
                             (setf a (trim (append (mapcar (lambda (x y) (- x (* f y))) a b)
                                                   (nthcdr (length b) a)))))) a)
           (variations (ps x)
             (let ((sign 0) (count 0))
               (dolist (p ps count)
                 (let ((v (signum (reduce (lambda (a b) (+ (* a x) b)) p))))
                   (unless (zerop v) (when (minusp (* sign v)) (incf count)) (setf sign v)))))))
    (let* ((p (list 1 -3 -5 s -17 12)) (q (mapcar #'* p '(5 4 3 2 1))) (chain (list q p)))
      (loop for r = (mapcar #'- (remain p q)) while r do (push r chain) (setf p q q r))
      (- (variations chain -3) (variations chain 4)))))
;;; Data structures and parsers.
(defun bdd7 (s)
  (let ((nodes (make-hash-table :test 'equal)) (memo (make-hash-table :test 'equal)) (next 1))
    (labels ((build (depth total)
               (if (= depth 16) (if (< (mod total 11) 5) 1 0)
                   (let ((key (cons depth (mod total 11))))
                     (or (gethash key memo)
                         (setf (gethash key memo)
                               (let ((lo (build (1+ depth) total))
                                     (hi (build (1+ depth) (+ total depth s 1))))
                                 (if (= lo hi) lo
                                     (let ((k (list depth lo hi)))
                                       (or (gethash k nodes) (setf (gethash k nodes) (incf next))))))))))))
      (+ (build 0 0) (hash-table-count nodes)))))
(defun partitions7 (s)
  ;; Exact cover of a 3 by N rectangle by dominoes, branching on its first free cell.
  (let* ((n (+ 6 (* 2 (mod s 3)))) (cells (* n 3)) (full (1- (ash 1 cells)))
         (cache (make-hash-table)))
    (labels ((tile (used)
               (if (= used full) 1
                   (or (gethash used cache)
                       (let* ((empty (logxor full used)) (bit (logand empty (- empty)))
                              (i (1- (integer-length bit))) (a (logior used bit)))
                         (setf (gethash used cache)
                               (+ (if (and (< (mod i n) (1- n)) (not (logbitp (1+ i) a)))
                                      (tile (logior a (ash bit 1))) 0)
                                  (if (and (< (+ i n) cells) (not (logbitp (+ i n) a)))
                                      (tile (logior a (ash bit n))) 0))))))))
      (tile 0))))
(defun bloom7 (s)
  ;; False positives depend on SXHASH; count confirmed memberships only.
  (let ((bits (make-array 4096 :element-type 'bit :initial-element 0))
        (exact (make-hash-table :test 'equal)) (hits 0))
    (flet ((indexes (word)
             (values (logand 4095 (sxhash word)) (logand 4095 (sxhash (reverse word))))))
      (loop for i from s below (+ s 500) for w = (aref *words7* i) do
        (multiple-value-bind (a b) (indexes w)
          (setf (sbit bits a) 1 (sbit bits b) 1 (gethash w exact) t)))
      (dotimes (i 1024 hits)
        (let ((w (aref *words7* i)))
          (multiple-value-bind (a b) (indexes w)
            (when (and (= (sbit bits a) 1) (= (sbit bits b) 1) (gethash w exact)) (incf hits (1+ i)))))))))
(defun calc7 (s)
  (let* ((text (format nil "(~D+12)*(18-3*(4+2))+((17*~D-3)*5)" (+ s 9) (1+ s))) (pos 0))
    (labels ((peek () (if (< pos (length text)) (char text pos) #\Space))
             (atom7 () (if (char= (peek) #\() (progn (incf pos) (prog1 (expr) (incf pos)))
                           (multiple-value-bind (x end) (parse-integer text :start pos :junk-allowed t)
                             (setf pos end) x)))
             (term () (loop with a = (atom7) while (char= (peek) #\*) do (incf pos) (setf a (* a (atom7))) finally (return a)))
             (expr () (loop with a = (term) for op = (peek) while (find op "+-") do
                        (incf pos) (setf a (if (char= op #\+) (+ a (term)) (- a (term)))) finally (return a))))
      (expr))))
(defun xml7 (s)
  (labels ((node (level i)
             (if (zerop level) (aref *words7* (mod i 1024))
                 (list (+ s i) (node (1- level) (+ i i 1)) (node (1- level) (+ i i 2)))))
           (emit (x stream)
             (if (stringp x)
                 (loop for c across x do (case c (#\& (write-string "&amp;" stream))
                                            (#\< (write-string "&lt;" stream)) (t (write-char c stream))))
                 (progn (format stream "<n id=\"~D\">" (first x))
                        (emit (second x) stream) (emit (third x) stream) (write-string "</n>" stream)))))
    (text7 (with-output-to-string (o) (emit (node 6 s) o)) s)))
(defun suffix7 (s)
  (let* ((str (subseq *chars7* s (+ s 300))) (n (length str))
         (sa (sort (coerce (loop for i below n collect i) 'vector)
                   (lambda (a b) (string< str str :start1 a :start2 b)))))
    (loop for i from 1 below n for a = (aref sa i) for b = (aref sa (1- i))
          sum (loop for j below (- n (max a b)) while (char= (char str (+ a j)) (char str (+ b j))) count t))))
(defun robin7 (s)
  (let ((slots (make-array 1024 :initial-element -1)) (distance (make-array 1024 :initial-element 0)))
    (loop for i from s below (+ s 840) for orig = (lcg7 i) do
      (loop with x = orig with d = 0 for j = (logand 1023 (logxor orig (ash orig -7))) then (logand 1023 (1+ j))
            until (minusp (aref slots j)) do
              (when (> d (aref distance j)) (rotatef x (aref slots j)) (rotatef d (aref distance j))) (incf d)
            finally (setf (aref slots j) x (aref distance j) d)))
    (loop for i below 1024 sum (* (aref distance i) (aref slots i)))))
(defun radixsort7 (s)
  (let ((v (coerce (loop for i from s below (+ s 1024) collect (lcg7 i)) 'vector)) (buf (make-array 1024)))
    (dolist (shift '(0 8))
      (let ((offset (make-array 256 :initial-element 0)) (pos 0))
        (loop for x across v do (incf (aref offset (ldb (byte 8 shift) x))))
        (dotimes (j 256) (let ((n (aref offset j))) (setf (aref offset j) pos) (incf pos n)))
        (loop for x across v for b = (ldb (byte 8 shift) x) do
          (setf (aref buf (aref offset b)) x) (incf (aref offset b)))
        (rotatef v buf)))
    (loop for i below 1024 by 7 sum (* i (aref v i)))))
;;; Numerical kernels and streaming codecs.
(defun conjugate-gradient7 (s)
  ;; A tridiagonal positive definite operator, zero initial guess.
  (let* ((n 64) (x (make-array n :element-type 'double-float :initial-element 0d0))
         (r (map '(vector double-float) (lambda (v) (/ (1+ v) 256d0)) (subseq *bytes7* s (+ s n))))
         (p (copy-seq r)) (ap (copy-seq r)))
    (flet ((dot (a b) (loop for i below n sum (* (aref a i) (aref b i)) of-type double-float)))
      (let ((rr (dot r r)))
        (dotimes (step 10)
          (dotimes (i n)
            (setf (aref ap i) (- (* 4d0 (aref p i)) (if (> i 0) (aref p (1- i)) 0d0)
                                 (if (< (1+ i) n) (aref p (1+ i)) 0d0))))
          (let ((alpha (/ rr (dot p ap))))
            (dotimes (i n) (incf (aref x i) (* alpha (aref p i))) (decf (aref r i) (* alpha (aref ap i))))
            (let* ((next (dot r r)) (beta (/ next rr)))
              (dotimes (i n) (setf (aref p i) (+ (aref r i) (* beta (aref p i)))))
              (setf rr next)))))
      (round (* 10000 (dot x x))))))
(defun goertzel7 (s)
  (loop for bin from 3 to 13 sum
    (let ((w (* 2d0 (cos (/ (* 2d0 pi bin) 256d0)))) (a 0d0) (b 0d0))
      (dotimes (j 256) (let ((next (- (+ (aref *bytes7* (+ s j)) (* w a)) b))) (setf b a a next)))
      (round (/ (+ (* a a) (* b b) (- (* w a b))) 256d0)))))
(defun spline-area7 (s)
  ;; Area of a closed parametric polygon after three Chaikin corner-cutting passes.
  (let ((points (loop for i from s below (+ s 21) collect
                  (complex (float (aref *bytes7* i) 1d0) (float (aref *bytes7* (+ i 21)) 1d0)))))
    (dotimes (k 3)
      (setf points (loop for a in points for b in (append (cdr points) (list (car points)))
                         append (list (+ (* 0.75d0 a) (* 0.25d0 b)) (+ (* 0.25d0 a) (* 0.75d0 b))))))
    (round (loop for a in points for b in (append (cdr points) (list (car points)))
                 sum (imagpart (* (conjugate a) b))))))
(defun dct7 (s)
  (let ((a (make-array 64 :element-type 'double-float)) (b (make-array 64 :element-type 'double-float)))
    (dotimes (u 8) (dotimes (x 8) (setf (aref a (+ (* 8 u) x)) (cos (/ (* pi u (+ x 0.5d0)) 8d0)))))
    (dotimes (y 8) (dotimes (u 8) (setf (aref b (+ (* y 8) u))
      (loop for x below 8 sum (* (aref a (+ (* u 8) x)) (aref *bytes7* (+ s (* y 8) x))) of-type double-float))))
    (loop for v below 8 sum (loop for u below 8 sum
      (round (/ (loop for y below 8 sum (* (aref a (+ (* v 8) y)) (aref b (+ (* y 8) u))) of-type double-float) 17d0))))))
(defun range-min7 (s)
  (let* ((n 512) (tree (make-array (* n 2) :initial-element 256)) (out 0))
    (replace tree *bytes7* :start1 n :start2 s :end2 (+ n s))
    (loop for i from (1- n) downto 1 do (setf (aref tree i) (min (aref tree (* 2 i)) (aref tree (1+ (* 2 i))))))
    (dotimes (i 200 out)
      (let ((l (+ n (mod (+ s (* 37 i)) 400))) (r 0) (m 256))
        (setf r (+ l 1 (mod (* 7 i) 90)))
        (loop while (< l r) do
          (when (oddp l) (setf m (min m (aref tree l))) (incf l))
          (when (oddp r) (decf r) (setf m (min m (aref tree r))))
          (setf l (ash l -1) r (ash r -1)))
        (incf out m)))))
(defun median7 (s)
  (let ((counts (make-array 256 :initial-element 0)) (sum 0))
    (dotimes (j 63) (incf (aref counts (aref *bytes7* (+ s j)))))
    (dotimes (i 512 sum)
      (let ((rank 31))
        (dotimes (b 256) (decf rank (aref counts b)) (when (minusp rank) (incf sum b) (return))))
      (decf (aref counts (aref *bytes7* (+ s i)))) (incf (aref counts (aref *bytes7* (+ s i 63)))))))
(defun ots7 (s)
  ;; Optimal binary search tree with successful-search weights.
  (let ((dp (make-array '(25 25) :initial-element 0)) (prefix (make-array 25 :initial-element 0)))
    (dotimes (i 24) (setf (aref prefix (1+ i)) (+ (aref prefix i) (aref *bytes7* (+ i s)))))
    (loop for len from 1 to 24 do
      (loop for lo from 0 to (- 24 len) for hi = (+ lo len) do
        (setf (aref dp lo hi) (+ (- (aref prefix hi) (aref prefix lo))
          (loop for root from lo below hi minimize (+ (aref dp lo root) (aref dp (1+ root) hi)))))))
    (aref dp 0 24)))
(defun joseph7 (s)
  (let* ((n 511) (link (make-array n)) (p 0) (sum 0))
    (dotimes (j n) (setf (aref link j) (mod (1+ j) n)))
    (loop for left from n downto 2 do
      (dotimes (j (1+ (mod (+ s left) 17))) (setf p (aref link p)))
      (let ((victim (aref link p))) (incf sum (* left victim)) (setf (aref link p) (aref link victim))))
    (+ sum p)))
(defun pack12-7 (s)
  (let* ((n 512) (wire (make-array 768 :element-type '(unsigned-byte 8))) (sum 0))
    (loop for i from 0 below n by 2 for j from 0 by 3
          for x = (logand 4095 (lcg7 (+ i s))) for y = (logand 4095 (lcg7 (+ i s 1))) do
      (setf (aref wire j) (ash x -4) (aref wire (+ j 1)) (logior (ash (logand x 15) 4) (ash y -8))
            (aref wire (+ j 2)) (logand y 255)))
    (loop for j from 0 below 768 by 3 do
      (incf sum (logxor (+ (ash (aref wire j) 4) (ash (aref wire (1+ j)) -4))
                        (+ (ash (logand 15 (aref wire (1+ j))) 8) (aref wire (+ j 2))))))
    sum))
(defun paeth7 (s)
  (let ((v (subseq *bytes7* s (+ s 1024))) (sum 0))
    (loop for j from 33 below 1024 for a = (aref v (1- j)) for b = (aref v (- j 32))
          for c = (aref v (- j 33)) for p = (- (+ a b) c)
          for da = (abs (- p a)) for db = (abs (- p b)) for dc = (abs (- p c))
          do (incf sum (logand 255 (- (aref v j) (cond ((and (<= da db) (<= da dc)) a)
                                                       ((<= db dc) b) (t c)))))) sum))
(defun cobs7 (s)
  (let ((out (make-array 1032 :element-type '(unsigned-byte 8))) (code 1) (head 0) (pos 1))
    (dotimes (i 1024)
      (let ((v (aref *bytes7* (+ s i))))
        (cond ((zerop v) (setf (aref out head) code head pos code 1) (incf pos))
              (t (setf (aref out pos) v) (incf pos) (incf code)
                 (when (= code 255) (setf (aref out head) code head pos code 1) (incf pos))))))
    (setf (aref out head) code)
    (loop with i = 0 with sum = 0 while (< i pos) do (incf sum (* (1+ i) (aref out i))) (incf i (aref out i))
          finally (return sum))))
(defun simplifier7 (s)
  (labels ((term (op a b)
             (cond ((and (numberp a) (numberp b)) (funcall op a b))
                   ((and (eq op '*) (or (eql a 0) (eql b 0))) 0)
                   ((eql a (if (eq op '*) 1 0)) b) ((eql b (if (eq op '*) 1 0)) a)
                   (t (list op a b))))
           (diff (x)
             (cond ((numberp x) 0) ((atom x) 1)
                   ((eq (car x) '+) (term '+ (diff (second x)) (diff (third x))))
                   (t (term '+ (term '* (second x) (diff (third x)))
                              (term '* (diff (second x)) (third x))))))
           (ev (x) (cond ((numberp x) x) ((atom x) (+ 1 s))
                         (t (mod (funcall (car x) (ev (second x)) (ev (third x))) 65521)))))
    (let ((x 'x))
      (dotimes (i 12) (setf x (term '* (term '+ 'x (+ s i)) x)))
      (ev (diff (diff x))))))



(row7 "prog7/rsa-prime-search-encrypt" 66
  (rsa7 s))

(row7 "prog7/chudnovsky-5000-digits" 25
  (pi7 s))

(row7 "prog7/polynomial-schoolbook" 239
  (poly7 #'convolution7 s))

(row7 "prog7/polynomial-karatsuba" 307
  (poly7 #'karatsuba7 s))

(row7 "prog7/rational-bezier" 44
  (bernstein7 s))

(row7 "prog7/sturm-root-count" 1991
  (sturm7 s))

(row7 "prog7/ordered-decision-diagram" 491
  (bdd7 s))

(row7 "prog7/domino-exact-cover" 317
  (partitions7 s))

(row7 "prog7/bloom-confirmed-membership" 147
  (bloom7 s))

(row7 "prog7/infix-recursive-descent" 22974
  (calc7 s))

(row7 "prog7/xml-escaped-tree" 1316
  (xml7 s))

(row7 "prog7/suffix-array-common-prefix" 178
  (suffix7 s))

(row7 "prog7/robin-hood-insertion" 488
  (robin7 s))

(row7 "prog7/two-pass-radix-sort" 297
  (radixsort7 s))

(row7 "prog7/tridiagonal-conjugate-gradient" 2008
  (conjugate-gradient7 s))

(row7 "prog7/goertzel-filter-bank" 216
  (goertzel7 s))

(row7 "prog7/chaikin-polygon-area" 522
  (spline-area7 s))

(row7 "prog7/block-dct-quantization" 1403
  (dct7 s))

(row7 "prog7/segment-tree-range-min" 433
  (range-min7 s))

(row7 "prog7/sliding-histogram-median" 41
  (median7 s))

(row7 "prog7/optimal-search-tree" 497
  (ots7 s))

(row7 "prog7/josephus-ring" 606
  (joseph7 s))

(row7 "prog7/packed-12bit-codec" 3913
  (pack12-7 s))

(row7 "prog7/paeth-image-residuals" 309
  (paeth7 s))

(row7 "prog7/cobs-frame-index" 1471
  (cobs7 s))

(row7 "prog7/symbolic-second-derivative" 542
  (simplifier7 s))

;;; Cross several multiplication and division size regimes without timing input construction.
(defvar *giants7* nil)
(defun giant-pool7 ()
  (or *giants7*
      (setf *giants7*
        (pool7 (lambda (s)
          (loop with n = 0 for j below 12
                do (setf n (logior (ash n 12289) (aref *wide7* (logand 63 (+ s (* 13 j))))))
                finally (return n)))))))
(defun fibpair7 (n)
  (if (zerop n) (values 0 1)
      (multiple-value-bind (a b) (fibpair7 (ash n -1))
        (let ((c (* a (- (+ b b) a))) (d (+ (* a a) (* b b))))
          (if (oddp n) (values d (+ c d)) (values c d))))))
(defvar *fibonacci7* nil)
(defun fib-input7 (s)
  (aref (or *fibonacci7*
            (setf *fibonacci7*
              (pool7 (lambda (i) (multiple-value-bind (a b) (fibpair7 (+ 60000 i)) (let ((k (+ 3 i i))) (list (* k a) (* k b)))))))) s))


(row7 "giant7/dense-147k-product" 4
  (let* ((a (aref (giant-pool7) s)) (b (aref (giant-pool7) (logxor s 19))))
    (declare (ignorable a b))
    (fold7 (* a b))))

(row7 "giant7/dense-147k-by-12k-product" 51
  (let* ((a (aref (giant-pool7) s)) (b (aref (giant-pool7) (logxor s 19))))
    (declare (ignorable a b))
    (fold7 (* a (aref *wide7* (logxor s 27))))))

(row7 "giant7/square-divrem-by-neighbor" 1
  (let* ((a (aref (giant-pool7) s)) (b (aref (giant-pool7) (logxor s 19))))
    (declare (ignorable a b))
    (multiple-value-bind (q r) (floor (* a a) b) (logxor (fold7 q) (fold7 r)))))

(row7 "giant7/square-root-of-147k-sum" 7
  (let* ((a (aref (giant-pool7) s)) (b (aref (giant-pool7) (logxor s 19))))
    (declare (ignorable a b))
    (fold7 (isqrt (+ a b)))))

(row7 "giant7/gcd-after-bit-perturbation" 1
  (let* ((a (aref (giant-pool7) s)) (b (aref (giant-pool7) (logxor s 19))))
    (declare (ignorable a b))
    (fold7 (gcd a (logxor b (ash 1 (+ 4000 s)))))))

(row7 "giant7/near-cancelling-wide-ratio" 1
  (let* ((a (aref (giant-pool7) s)) (b (aref (giant-pool7) (logxor s 19))))
    (declare (ignorable a b))
    (let ((r (/ (- a b) (+ a b)))) (logxor (fold7 (numerator r)) (fold7 (denominator r))))))

(row7 "giant7/decimal-middle-and-tail" 3
  (let* ((a (aref (giant-pool7) s)) (b (aref (giant-pool7) (logxor s 19))))
    (declare (ignorable a b))
    (text7 (write-to-string a :base 10 :radix nil) s)))

(row7 "giant7/consecutive-fibonacci-gcd" 4
  (destructuring-bind (a b) (fib-input7 s) (gcd a b)))

(setq *adv-benches* (nreverse *adv-benches*))
(format t "~&IMPL ~A~%" (lisp-implementation-type))
(dolist (b *adv-benches*) (adv-run (car b) (cdr b)))
(format t "~&DONE~%")
