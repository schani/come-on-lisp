;;;; Come On Lisp — Head-to-Head Benchmark Suite (COL vs SBCL)
;;;; Runs identically under Come On Lisp and SBCL!

(in-package #:cl-user)

(defun bench-run (name fn expected &optional (check-fn #'eql))
  ;; Warmup not needed for compiled code, run and time directly
  (let* ((t0 (get-internal-real-time))
         (res (funcall fn))
         (t1 (get-internal-real-time))
         (ms (* 1000.0d0 (/ (- t1 t0) (float internal-time-units-per-second 1.0d0)))))
    (unless (funcall check-fn res expected)
      (error "Benchmark ~A WRONG RESULT: got ~S, expected ~S" name res expected))
    (format t "  ~18A ~8,2F ms   (result=~S)~%" name ms res)
    (finish-output)
    ms))

(defun approx= (a b)
  (< (abs (- a b)) 1.0d-6))

;;; ----------------------------------------------------------------------------
;;; 1. Untyped Fibonacci (tests generic fixnum fast path + recursion)
;;; ----------------------------------------------------------------------------
(defun bench-fib (n)
  (if (< n 2)
      n
      (+ (bench-fib (- n 1)) (bench-fib (- n 2)))))

;;; ----------------------------------------------------------------------------
;;; 2. Typed Fibonacci (tests speed 3 fixnum specialization)
;;; ----------------------------------------------------------------------------
(defun bench-fib-typed (n)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum n))
  (if (< n 2)
      n
      (the fixnum (+ (the fixnum (bench-fib-typed (the fixnum (- n 1))))
                     (the fixnum (bench-fib-typed (the fixnum (- n 2))))))))

;;; ----------------------------------------------------------------------------
;;; 3. Untyped Takeuchi Function (tak 24 16 8)
;;; ----------------------------------------------------------------------------
(defun bench-tak (x y z)
  (if (not (< y x))
      z
      (bench-tak (bench-tak (- x 1) y z)
                 (bench-tak (- y 1) z x)
                 (bench-tak (- z 1) x y))))

;;; ----------------------------------------------------------------------------
;;; 4. Typed Ackermann Function (ack 3 10)
;;; ----------------------------------------------------------------------------
(defun bench-ack (m n)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum m n))
  (cond ((= m 0) (the fixnum (+ n 1)))
        ((= n 0) (bench-ack (the fixnum (- m 1)) 1))
        (t (bench-ack (the fixnum (- m 1))
                      (the fixnum (bench-ack m (the fixnum (- n 1))))))))

;;; ----------------------------------------------------------------------------
;;; 5. Prime Sieve of Eratosthenes up to 1,000,000 (u8 array)
;;; ----------------------------------------------------------------------------
(defun bench-sieve (limit)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum limit))
  (let ((flags (make-array (1+ limit) :element-type '(unsigned-byte 8) :initial-element 1))
        (count 0))
    (declare (type (simple-array (unsigned-byte 8) (*)) flags)
             (type fixnum count))
    (setf (aref flags 0) 0 (aref flags 1) 0)
    (let ((p 2))
      (declare (type fixnum p))
      (loop while (<= (the fixnum (* p p)) limit) do
        (when (= (aref flags p) 1)
          (let ((j (the fixnum (* p p))))
            (declare (type fixnum j))
            (loop while (<= j limit) do
              (setf (aref flags j) 0)
              (setq j (the fixnum (+ j p))))))
        (setq p (the fixnum (+ p 1)))))
    (let ((i 2))
      (declare (type fixnum i))
      (loop while (<= i limit) do
        (when (= (aref flags i) 1)
          (setq count (the fixnum (+ count 1))))
        (setq i (the fixnum (+ i 1)))))
    count))

;;; ----------------------------------------------------------------------------
;;; 6. Mandelbrot (600x600, max-iter 50, unboxed double-float loop)
;;; ----------------------------------------------------------------------------
(defun bench-mandelbrot (n)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum n))
  (let ((inside 0)
        (inv-n (/ 2.0d0 (float n 1.0d0))))
    (declare (type fixnum inside)
             (type double-float inv-n))
    (let ((y 0))
      (declare (type fixnum y))
      (loop while (< y n) do
        (let ((ci (- (* (float y 1.0d0) inv-n) 1.0d0))
              (x 0))
          (declare (type double-float ci)
                   (type fixnum x))
          (loop while (< x n) do
            (let ((cr (- (* (float x 1.0d0) inv-n) 1.5d0))
                  (zr 0.0d0)
                  (zi 0.0d0)
                  (tr 0.0d0)
                  (ti 0.0d0)
                  (iter 0)
                  (escaped 0))
              (declare (type double-float cr zr zi tr ti)
                       (type fixnum iter escaped))
              (loop while (< iter 50) do
                (setq zi (+ (* 2.0d0 zr zi) ci))
                (setq zr (+ (- tr ti) cr))
                (setq tr (* zr zr))
                (setq ti (* zi zi))
                (when (> (+ tr ti) 4.0d0)
                  (setq escaped 1)
                  (return))
                (setq iter (the fixnum (+ iter 1))))
              (when (= escaped 0)
                (setq inside (the fixnum (+ inside 1)))))
            (setq x (the fixnum (+ x 1)))))
        (setq y (the fixnum (+ y 1)))))
    inside))

;;; ----------------------------------------------------------------------------
;;; 7. N-Body Gravitational Simulation (5 bodies, 500,000 steps)
;;; ----------------------------------------------------------------------------
(defun bench-nbody (steps)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum steps))
  (let* ((pi-val 3.141592653589793d0)
         (solar-mass (* 4.0d0 pi-val pi-val))
         (days-per-year 365.24d0)
         (x  (make-array 5 :element-type 'double-float :initial-element 0.0d0))
         (y  (make-array 5 :element-type 'double-float :initial-element 0.0d0))
         (z  (make-array 5 :element-type 'double-float :initial-element 0.0d0))
         (vx (make-array 5 :element-type 'double-float :initial-element 0.0d0))
         (vy (make-array 5 :element-type 'double-float :initial-element 0.0d0))
         (vz (make-array 5 :element-type 'double-float :initial-element 0.0d0))
         (m  (make-array 5 :element-type 'double-float :initial-element 0.0d0)))
    (declare (type (simple-array double-float (*)) x y z vx vy vz m))
    ;; Sun
    (setf (aref m 0) solar-mass)
    ;; Jupiter
    (setf (aref x 1) 4.84143144246472090d+00
          (aref y 1) -1.16032004402742839d+00
          (aref z 1) -1.03622044471123109d-01
          (aref vx 1) (* 1.66007664274403694d-03 days-per-year)
          (aref vy 1) (* 7.69901118419740425d-03 days-per-year)
          (aref vz 1) (* -6.90460016972063023d-05 days-per-year)
          (aref m 1) (* 9.54791938424326609d-04 solar-mass))
    ;; Saturn
    (setf (aref x 2) 8.34336671824457987d+00
          (aref y 2) 4.12479856412430479d+00
          (aref z 2) -4.03523417114321381d-01
          (aref vx 2) (* -2.76742510726862411d-03 days-per-year)
          (aref vy 2) (* 4.99852801234917238d-03 days-per-year)
          (aref vz 2) (* 2.30417297573763929d-05 days-per-year)
          (aref m 2) (* 2.85885980666130812d-04 solar-mass))
    ;; Uranus
    (setf (aref x 3) 1.28943695621391310d+01
          (aref y 3) -1.51111514016986312d+01
          (aref z 3) -2.23307578892655734d-01
          (aref vx 3) (* 2.96460137564761618d-03 days-per-year)
          (aref vy 3) (* 2.37847173959480950d-03 days-per-year)
          (aref vz 3) (* -2.96589568540237556d-05 days-per-year)
          (aref m 3) (* 4.36624404335156298d-05 solar-mass))
    ;; Neptune
    (setf (aref x 4) 1.53796971148509165d+01
          (aref y 4) -2.59193146099879641d+01
          (aref z 4) 1.79258772950371181d-01
          (aref vx 4) (* 2.68067772490389322d-03 days-per-year)
          (aref vy 4) (* 1.62824170038242295d-03 days-per-year)
          (aref vz 4) (* -9.51592254519715870d-05 days-per-year)
          (aref m 4) (* 5.15138902046611451d-05 solar-mass))
    ;; Offset momentum
    (let ((px 0.0d0) (py 0.0d0) (pz 0.0d0))
      (declare (type double-float px py pz))
      (dotimes (i 5)
        (setq px (+ px (* (aref vx i) (aref m i))))
        (setq py (+ py (* (aref vy i) (aref m i))))
        (setq pz (+ pz (* (aref vz i) (aref m i)))))
      (setf (aref vx 0) (/ (- px) solar-mass)
            (aref vy 0) (/ (- py) solar-mass)
            (aref vz 0) (/ (- pz) solar-mass)))
    ;; Advance
    (let ((dt 0.01d0)
          (s 0))
      (declare (type double-float dt)
               (type fixnum s))
      (loop while (< s steps) do
        (let ((i 0))
          (declare (type fixnum i))
          (loop while (< i 5) do
            (let ((xi (aref x i)) (yi (aref y i)) (zi (aref z i))
                  (vxi (aref vx i)) (vyi (aref vy i)) (vzi (aref vz i))
                  (mi (aref m i))
                  (j (the fixnum (+ i 1))))
              (declare (type double-float xi yi zi vxi vyi vzi mi)
                       (type fixnum j))
              (loop while (< j 5) do
                (let* ((dx (- xi (aref x j)))
                       (dy (- yi (aref y j)))
                       (dz (- zi (aref z j)))
                       (dsq (+ (* dx dx) (* dy dy) (* dz dz)))
                       (dist (sqrt dsq))
                       (mag (/ dt (* dsq dist)))
                       (mj (aref m j)))
                  (declare (type double-float dx dy dz dsq dist mag mj))
                  (setq vxi (- vxi (* dx mj mag)))
                  (setq vyi (- vyi (* dy mj mag)))
                  (setq vzi (- vzi (* dz mj mag)))
                  (setf (aref vx j) (+ (aref vx j) (* dx mi mag)))
                  (setf (aref vy j) (+ (aref vy j) (* dy mi mag)))
                  (setf (aref vz j) (+ (aref vz j) (* dz mi mag))))
                (setq j (the fixnum (+ j 1))))
              (setf (aref vx i) vxi (aref vy i) vyi (aref vz i) vzi))
            (setq i (the fixnum (+ i 1)))))
        (let ((i 0))
          (declare (type fixnum i))
          (loop while (< i 5) do
            (setf (aref x i) (+ (aref x i) (* dt (aref vx i))))
            (setf (aref y i) (+ (aref y i) (* dt (aref vy i))))
            (setf (aref z i) (+ (aref z i) (* dt (aref vz i))))
            (setq i (the fixnum (+ i 1)))))
        (setq s (the fixnum (+ s 1)))))
    ;; Energy
    (let ((e 0.0d0))
      (declare (type double-float e))
      (dotimes (i 5)
        (let ((vxi (aref vx i)) (vyi (aref vy i)) (vzi (aref vz i)) (mi (aref m i)))
          (declare (type double-float vxi vyi vzi mi))
          (setq e (+ e (* 0.5d0 mi (+ (* vxi vxi) (* vyi vyi) (* vzi vzi)))))
          (loop for j from (1+ i) below 5 do
            (let* ((dx (- (aref x i) (aref x j)))
                   (dy (- (aref y i) (aref y j)))
                   (dz (- (aref z i) (aref z j)))
                   (dist (sqrt (+ (* dx dx) (* dy dy) (* dz dz)))))
              (declare (type double-float dx dy dz dist))
              (setq e (- e (/ (* mi (aref m j)) dist)))))))
      e)))

;;; ----------------------------------------------------------------------------
;;; 8. Spectral Norm (N = 500, 10 iterations)
;;; ----------------------------------------------------------------------------
(defun spectral-eval-a (i j)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum i j))
  (let* ((ij (the fixnum (+ i j)))
         (denom (the fixnum (+ (the fixnum (ash (the fixnum (* ij (the fixnum (+ ij 1)))) -1))
                               (the fixnum (+ i 1))))))
    (declare (type fixnum ij denom))
    (/ 1.0d0 (float denom 1.0d0))))

(defun spectral-av (n v out)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum n)
           (type (simple-array double-float (*)) v out))
  (let ((i 0))
    (declare (type fixnum i))
    (loop while (< i n) do
      (let ((sum 0.0d0)
            (j 0))
        (declare (type double-float sum)
                 (type fixnum j))
        (loop while (< j n) do
          (let* ((ij (the fixnum (+ i j)))
                 (denom (the fixnum (+ (the fixnum (ash (the fixnum (* ij (the fixnum (+ ij 1)))) -1))
                                       (the fixnum (+ i 1))))))
            (declare (type fixnum ij denom))
            (setq sum (+ sum (/ (aref v j) (float denom 1.0d0)))))
          (setq j (the fixnum (+ j 1))))
        (setf (aref out i) sum))
      (setq i (the fixnum (+ i 1))))))

(defun spectral-atv (n v out)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum n)
           (type (simple-array double-float (*)) v out))
  (let ((i 0))
    (declare (type fixnum i))
    (loop while (< i n) do
      (let ((sum 0.0d0)
            (j 0))
        (declare (type double-float sum)
                 (type fixnum j))
        (loop while (< j n) do
          (let* ((ij (the fixnum (+ i j)))
                 (denom (the fixnum (+ (the fixnum (ash (the fixnum (* ij (the fixnum (+ ij 1)))) -1))
                                       (the fixnum (+ j 1))))))
            (declare (type fixnum ij denom))
            (setq sum (+ sum (/ (aref v j) (float denom 1.0d0)))))
          (setq j (the fixnum (+ j 1))))
        (setf (aref out i) sum))
      (setq i (the fixnum (+ i 1))))))

(defun bench-spectral-norm (n)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum n))
  (let ((u (make-array n :element-type 'double-float :initial-element 1.0d0))
        (v (make-array n :element-type 'double-float :initial-element 0.0d0))
        (tmp (make-array n :element-type 'double-float :initial-element 0.0d0)))
    (declare (type (simple-array double-float (*)) u v tmp))
    (dotimes (k 10)
      (spectral-av n u tmp)
      (spectral-atv n tmp v)
      (spectral-av n v tmp)
      (spectral-atv n tmp u))
    (let ((vbv 0.0d0) (vv 0.0d0))
      (declare (type double-float vbv vv))
      (dotimes (i n)
        (let ((ui (aref u i)) (vi (aref v i)))
          (declare (type double-float ui vi))
          (setq vbv (+ vbv (* ui vi)))
          (setq vv (+ vv (* vi vi)))))
      (sqrt (/ vbv vv)))))

;;; ----------------------------------------------------------------------------
;;; 9. Dense Double-Float Matrix Multiplication (256x256, i-k-j loop order)
;;; ----------------------------------------------------------------------------
(defun bench-matmul (n)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum n))
  (let* ((nn (the fixnum (* n n)))
         (a (make-array nn :element-type 'double-float :initial-element 0.0d0))
         (b (make-array nn :element-type 'double-float :initial-element 0.0d0))
         (c (make-array nn :element-type 'double-float :initial-element 0.0d0)))
    (declare (type fixnum nn)
             (type (simple-array double-float (*)) a b c))
    (let ((i 0))
      (declare (type fixnum i))
      (loop while (< i nn) do
        (setf (aref a i) (* (float (mod i 17) 1.0d0) 0.1d0))
        (setf (aref b i) (* (float (mod i 13) 1.0d0) 0.1d0))
        (setq i (the fixnum (+ i 1)))))
    (let ((i 0))
      (declare (type fixnum i))
      (loop while (< i n) do
        (let ((row-off (the fixnum (* i n)))
              (k 0))
          (declare (type fixnum row-off k))
          (loop while (< k n) do
            (let ((aik (aref a (the fixnum (+ row-off k))))
                  (k-off (the fixnum (* k n)))
                  (j 0))
              (declare (type double-float aik)
                       (type fixnum k-off j))
              (loop while (< j n) do
                (let ((ci (the fixnum (+ row-off j))))
                  (declare (type fixnum ci))
                  (setf (aref c ci) (+ (aref c ci) (* aik (aref b (the fixnum (+ k-off j)))))))
                (setq j (the fixnum (+ j 1)))))
            (setq k (the fixnum (+ k 1)))))
        (setq i (the fixnum (+ i 1)))))
    (aref c (the fixnum (+ (the fixnum (* 128 n)) 128)))))

;;; ----------------------------------------------------------------------------
;;; 10. Binary Trees (allocation & GC throughput)
;;; ----------------------------------------------------------------------------
(defun bt-make (d)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum d))
  (if (= d 0)
      (cons nil nil)
      (let ((d1 (the fixnum (- d 1))))
        (declare (type fixnum d1))
        (cons (bt-make d1) (bt-make d1)))))

(defun bt-check (node)
  (declare (optimize (speed 3) (safety 0)))
  (if (null (car node))
      1
      (the fixnum (+ 1 (the fixnum (bt-check (car node)))
                       (the fixnum (bt-check (cdr node)))))))

(defun bench-binary-trees (max-depth)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum max-depth))
  (let ((total 0))
    (declare (type fixnum total))
    (let ((depth 4))
      (declare (type fixnum depth))
      (loop while (<= depth max-depth) do
        (let ((iters (the fixnum (ash 1 (the fixnum (+ (the fixnum (- max-depth depth)) 4)))))
              (chk 0))
          (declare (type fixnum iters chk))
          (let ((i 0))
            (declare (type fixnum i))
            (loop while (< i iters) do
              (setq chk (the fixnum (+ chk (the fixnum (bt-check (bt-make depth))))))
              (setq i (the fixnum (+ i 1)))))
          (setq total (the fixnum (+ total chk))))
        (setq depth (the fixnum (+ depth 2)))))
    total))

;;; ----------------------------------------------------------------------------
;;; 11. In-Place Quicksort (200,000 fixnums)
;;; ----------------------------------------------------------------------------
(defun qsort-vec (vec lo hi)
  (declare (optimize (speed 3) (safety 0))
           (type (simple-array fixnum (*)) vec)
           (type fixnum lo hi))
  (when (< lo hi)
    (let ((pivot (aref vec (the fixnum (ash (the fixnum (+ lo hi)) -1))))
          (i lo)
          (j hi))
      (declare (type fixnum pivot i j))
      (loop
        (loop while (< (aref vec i) pivot) do (setq i (the fixnum (+ i 1))))
        (loop while (> (aref vec j) pivot) do (setq j (the fixnum (- j 1))))
        (when (>= i j) (return))
        (let ((tmp (aref vec i)))
          (declare (type fixnum tmp))
          (setf (aref vec i) (aref vec j))
          (setf (aref vec j) tmp))
        (setq i (the fixnum (+ i 1)))
        (setq j (the fixnum (- j 1))))
      (qsort-vec vec lo j)
      (qsort-vec vec (the fixnum (+ j 1)) hi))))

(defun bench-quicksort (n)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum n))
  (let ((v (make-array n :element-type 'fixnum :initial-element 0))
        (seed 1234567))
    (declare (type (simple-array fixnum (*)) v)
             (type fixnum seed))
    (let ((i 0))
      (declare (type fixnum i))
      (loop while (< i n) do
        (setq seed (the fixnum
                        (logand (the (unsigned-byte 61)
                                     (+ (the (unsigned-byte 61) (* seed 1103515245)) 12345))
                                #x3FFFFFFF)))
        (setf (aref v i) seed)
        (setq i (the fixnum (+ i 1)))))
    (qsort-vec v 0 (the fixnum (- n 1)))
    ;; Verify sorted and return checksum of first + last
    (let ((i 1))
      (declare (type fixnum i))
      (loop while (< i n) do
        (when (< (aref v i) (aref v (the fixnum (- i 1))))
          (error "Quicksort failed at index ~D" i))
        (setq i (the fixnum (+ i 1)))))
    (the fixnum (+ (aref v 0) (aref v (the fixnum (- n 1)))))))

;;; ----------------------------------------------------------------------------
;;; 12. Hash Table Benchmark (100,000 insert + 100,000 lookup)
;;; ----------------------------------------------------------------------------
(defun bench-hash (n)
  (declare (type fixnum n))
  (let ((ht (make-hash-table :test 'eql))
        (sum 0))
    (declare (type fixnum sum))
    (dotimes (i n)
      (setf (gethash i ht) (* i 3)))
    (dotimes (i n)
      (incf sum (the fixnum (gethash i ht))))
    sum))

;;; ----------------------------------------------------------------------------
;;; 13. CLOS Generic Dispatch (1,000,000 calls)
;;; ----------------------------------------------------------------------------
(defclass b-shape () ())
(defclass b-rect (b-shape) ((w :initarg :w :accessor b-w) (h :initarg :h :accessor b-h)))
(defclass b-circ (b-shape) ((r :initarg :r :accessor b-r)))
(defgeneric b-score (obj))
(defmethod b-score ((obj b-rect)) (+ (b-w obj) (b-h obj)))
(defmethod b-score ((obj b-circ)) (* 2 (b-r obj)))

(defun bench-clos (n)
  (let ((a (make-instance 'b-rect :w 3 :h 4))
        (b (make-instance 'b-circ :r 5))
        (sum 0))
    (declare (type fixnum n sum))
    (dotimes (i n)
      (incf sum (the fixnum (b-score (if (= (logand i 1) 0) a b)))))
    sum))

;;; ----------------------------------------------------------------------------
;;; Run All Benchmarks
;;; ----------------------------------------------------------------------------
(format t "~&========================================================================~%")
(format t " Benchmark Suite (~A ~A)~%" (lisp-implementation-type) (lisp-implementation-version))
(format t "========================================================================~%")
(finish-output)

(let ((total 0.0d0))
  (incf total (bench-run "fib(36) untyped"  (lambda () (bench-fib 36)) 14930352))
  (incf total (bench-run "fib(38) typed"    (lambda () (bench-fib-typed 38)) 39088169))
  (incf total (bench-run "tak(24 16 8)"     (lambda () (bench-tak 24 16 8)) 9))
  (incf total (bench-run "ack(3 10)"        (lambda () (bench-ack 3 10)) 8189))
  (incf total (bench-run "sieve(1M)"        (lambda () (bench-sieve 1000000)) 78498))
  (incf total (bench-run "mandelbrot(600)"  (lambda () (bench-mandelbrot 600)) 142946))
  (incf total (bench-run "nbody(500k)"      (lambda () (bench-nbody 500000)) -0.1690965666661507d0 #'approx=))
  (incf total (bench-run "spectral(500)"    (lambda () (bench-spectral-norm 500)) 1.274224115952906d0 #'approx=))
  (incf total (bench-run "matmul(256)"      (lambda () (bench-matmul 256)) 123.27d0 #'approx=))
  (incf total (bench-run "binary-trees(14)" (lambda () (bench-binary-trees 14)) 3123888))
  (incf total (bench-run "quicksort(200k)"  (lambda () (bench-quicksort 200000)) 1073742862))
  (incf total (bench-run "hash(100k)"       (lambda () (bench-hash 100000)) 14999850000))
  (incf total (bench-run "clos(500k)"       (lambda () (bench-clos 500000)) 4250000))
  (format t "------------------------------------------------------------------------~%")
  (format t "  ~18A ~8,2F ms~%" "TOTAL" total)
  (format t "========================================================================~%")
  (finish-output))
