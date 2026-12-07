;;;; End-to-End Compiler Verification & Early Benchmark vs SBCL
;;;; Run via: sbcl --noinform --non-interactive --load tests/test-compiler-e2e.lisp

(load "src/load-compiler.lisp")

(defpackage #:col-test
  (:use #:cl #:col-comp))
(in-package #:col-test)

(defparameter *test-forms*
  '(;; 1. Simple arithmetic & recursion (untyped!)
    (defun fib (n)
      (declare (optimize (speed 3) (safety 0)))
      (if (< n 2)
          n
          (+ (fib (- n 1)) (fib (- n 2)))))

    ;; 2. Typed fixnum fib
    (defun fib-typed (n)
      (declare (optimize (speed 3) (safety 0))
               (type fixnum n))
      (if (< n 2)
          n
          (the fixnum (+ (the fixnum (fib-typed (- n 1)))
                         (the fixnum (fib-typed (- n 2)))))))

    ;; 3. Takeuchi (tak)
    (defun tak (x y z)
      (declare (optimize (speed 3) (safety 0)))
      (if (not (< y x))
          z
          (tak (tak (- x 1) y z)
               (tak (- y 1) z x)
               (tak (- z 1) x y))))

    ;; 4. Self-tail-call recursion -> loop!
    (defun sum-tail (n acc)
      (declare (optimize (speed 3) (safety 0))
               (type fixnum n acc))
      (if (= n 0)
          acc
          (sum-tail (- n 1) (+ acc n))))

    ;; 5. Closures + mutable captured variable!
    (defun make-counter (start)
      (let ((c start))
        (lambda (delta)
          (setq c (+ c delta))
          c)))

    ;; 6. Multiple values
    (defun mv-test (x)
      (multiple-value-bind (a b c) (values (+ x 1) (+ x 2) (+ x 3))
        (+ a (+ b c))))

    ;; 7. Optional, &rest, &key parameters
    (defun opt-test (a &optional (b 10) (c 20 c-p))
      (if c-p (+ a (+ b c)) (+ a b)))

    (defun key-test (a &key (x 100) (y 200))
      (+ a (+ x y)))

    (defun rest-sum (&rest xs)
      (let ((s 0))
        (dolist (x xs s)
          (setq s (+ s x)))))

    ;; 8. Dynamic bindings (special vars)
    (defvar *dyn-x* 10)
    (defun read-dyn () *dyn-x*)
    (defun test-dyn ()
      (let ((before (read-dyn))
            (during (let ((*dyn-x* 99)) (read-dyn)))
            (after (read-dyn)))
        (+ before (+ (* during 1000) (* after 1000000)))))

    ;; 9. Catch / Throw + Unwind-Protect!
    (defvar *cleanup-ran* 0)
    (defun test-catch-uwp ()
      (setq *cleanup-ran* 0)
      (let ((r (catch 'done
                 (unwind-protect
                      (progn
                        (throw 'done 777)
                        999)
                   (setq *cleanup-ran* 42)))))
        (+ r (* *cleanup-ran* 1000))))

    ;; 10. Escaping block / return-from through closure!
    (defun call-fn (f) (funcall f 123))
    (defun test-escaping-block ()
      (block out
        (call-fn (lambda (v) (return-from out (+ v 1))))
        999))

    ;; 11. Unboxed double-float loop (Mandelbrot pixel count!)
    (defun mandelbrot-iter (cr ci max-iter)
      (declare (optimize (speed 3) (safety 0))
               (type double-float cr ci)
               (type fixnum max-iter))
      (let ((zr 0.0d0) (zi 0.0d0) (i 0))
        (declare (type double-float zr zi)
                 (type fixnum i))
        (tagbody
         loop
           (when (>= i max-iter) (go done))
           (let ((zr2 (* zr zr))
                 (zi2 (* zi zi)))
             (declare (type double-float zr2 zi2))
             (when (> (+ zr2 zi2) 4.0d0) (go done))
             (setq zi (+ (* 2.0d0 (* zr zi)) ci))
             (setq zr (+ (- zr2 zi2) cr)))
           (setq i (+ i 1))
           (go loop)
         done)
        i))

    (defun mandelbrot-bench (size)
      (declare (optimize (speed 3) (safety 0))
               (type fixnum size))
      (let ((sum 0)
            (inv-s (/ 2.0d0 (%dfloat-from-fixnum size))))
        (declare (type fixnum sum)
                 (type double-float inv-s))
        (dotimes (y size)
          (declare (type fixnum y))
          (let ((ci (- (* (%dfloat-from-fixnum y) inv-s) 1.0d0)))
            (declare (type double-float ci))
            (dotimes (x size)
              (declare (type fixnum x))
              (let ((cr (- (* (%dfloat-from-fixnum x) inv-s) 1.5d0)))
                (declare (type double-float cr))
                (when (= (the fixnum (mandelbrot-iter cr ci 50)) 50)
                  (setq sum (+ sum 1)))))))
        sum))

    ;; 12. Typed u8 array Sieve of Eratosthenes!
    (defun sieve (limit)
      (declare (optimize (speed 3) (safety 0))
               (type fixnum limit))
      (let ((flags (%alloc-vec 19 limit 1)) ; +wt-vec-u8+ = #x13 = 19
            (count 0))
        (declare (type (simple-array (unsigned-byte 8) (*)) flags)
                 (type fixnum count))
        (let ((i 2))
          (declare (type fixnum i))
          (tagbody
           outer
             (when (>= i limit) (go end-outer))
             (when (= (aref flags i) 0)
               (setq count (+ count 1))
               (let ((j (+ i i)))
                 (declare (type fixnum j))
                 (tagbody
                  inner
                    (when (>= j limit) (go end-inner))
                    (setf (aref flags j) 1)
                    (setq j (+ j i))
                    (go inner)
                  end-inner)))
             (setq i (+ i 1))
             (go outer)
           end-outer))
        count))

    ;; 13. Cons allocation + GC stress test!
    (defun alloc-lists (n)
      (declare (optimize (speed 3) (safety 0))
               (type fixnum n))
      (let ((lst nil) (i 0))
        (declare (type fixnum i))
        (tagbody
         lp
           (when (>= i n) (go dn))
           (setq lst (cons i lst))
           (setq i (+ i 1))
           (go lp)
         dn)
        ;; Sum first 100 elements
        (let ((s 0) (k 0))
          (declare (type fixnum s k))
          (tagbody
           lp2
             (when (or (>= k 100) (null lst)) (go dn2))
             (setq s (+ s (the fixnum (car lst))))
             (setq lst (cdr lst))
             (setq k (+ k 1))
             (go lp2)
           dn2)
          s)))

    ;; Helper to print label + value via rt_print_debug
    (defun check (label val)
      (%rt-call 61 label) ; +rt-print-debug+ = 61
      (%rt-call 61 val))

    (defun main ()
      (check "fib(35)" (fib 35))
      (check "fib-typed(35)" (fib-typed 35))
      (check "tak(18,12,6)" (tak 18 12 6))
      (check "sum-tail(1000000)" (sum-tail 1000000 0))
      (let ((c1 (make-counter 10))
            (c2 (make-counter 100)))
        (funcall c1 5)
        (funcall c2 20)
        (check "closures" (+ (funcall c1 3) (* 1000 (funcall c2 7)))))
      (check "mv-test" (mv-test 10))
      (check "opt-test" (+ (opt-test 1) (* 1000 (opt-test 1 2 3))))
      (check "key-test" (+ (key-test 5) (* 1000 (key-test 5 :y 7 :x 3))))
      (check "rest-sum" (rest-sum 1 2 3 4 5 6 7 8 9 10))
      (check "dyn-bind" (test-dyn))
      (check "catch-uwp" (test-catch-uwp))
      (check "esc-block" (test-escaping-block))
      (check "mandelbrot(200)" (mandelbrot-bench 200))
      (check "sieve(1000000)" (sieve 1000000))
      (check "alloc-gc(200000)" (alloc-lists 200000))
      ;; Quick timings in ms!
      (let ((t0 (%rt-call 53))) ; +rt-os-real-time-ns+ = 53
        (let ((r (fib 40)))
          (let ((t1 (%rt-call 53)))
            (check "BENCH fib(40) result" r)
            (check "BENCH fib(40) ms" (%fixnum-div (- t1 t0) 1000000)))))
      (let ((t0 (%rt-call 53)))
        (let ((r (tak 24 16 8)))
          (let ((t1 (%rt-call 53)))
            (check "BENCH tak(24,16,8) result" r)
            (check "BENCH tak(24,16,8) ms" (%fixnum-div (- t1 t0) 1000000)))))
      (let ((t0 (%rt-call 53)))
        (let ((r (mandelbrot-bench 1000)))
          (let ((t1 (%rt-call 53)))
            (check "BENCH mandelbrot(1000) result" r)
            (check "BENCH mandelbrot(1000) ms" (%fixnum-div (- t1 t0) 1000000)))))
      (let ((t0 (%rt-call 53)))
        (let ((r (sieve 10000000)))
          (let ((t1 (%rt-call 53)))
            (check "BENCH sieve(10M) result" r)
            (check "BENCH sieve(10M) ms" (%fixnum-div (- t1 t0) 1000000)))))
      0)))

(compile-forms-to-core *test-forms* "build/test-e2e.core" :entry-form '(main))
(format t "~%Compiled build/test-e2e.core successfully!~%")
