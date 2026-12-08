;;;; Adversarial micro-benchmarks, round 2: COL vs SBCL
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

;;; Shared inputs (special variables so nothing constant-folds)
(defvar *ints-10k* (loop for i below 10000 collect (mod (* i 7919) 10007)))
(defvar *vec-10k* (coerce *ints-10k* 'simple-vector))
(defvar *dvec-100k* (let ((v (make-array 100000 :element-type 'double-float)))
                      (dotimes (i 100000 v) (setf (aref v i) (float (mod (* i 7919) 100003) 1d0)))))
(defvar *strs-5k* (loop for i below 5000 collect (format nil "Item-~D-~R" (mod (* i 31) 5003) (mod i 20))))
(defvar *text* (with-output-to-string (o) (dotimes (i 20000) (format o "  word~D, Other Word ~D;~%" i (* i 3)))))
(defvar *plist* (loop for i below 50 append (list (intern (format nil "K~D" i) :keyword) i)))
(defvar *tree* (labels ((mk (d) (if (zerop d) (random 100) (cons (mk (1- d)) (mk (1- d)))))) (mk 16)))
(defvar *big-n* (expt 10 300))
(defvar *alist-1k* (loop for i below 1000 collect (cons i (* i i))))

;;; ---------------- strings ----------------
(defbench "str2/string-trim-200k"
  (let ((s 0) (str (copy-seq "   hello world   "))) (dotimes (i 200000 s) (incf s (length (string-trim " " str))))))
(defbench "str2/string-equal-ci-2M"
  (let ((a (copy-seq "Hello World Foo")) (b (copy-seq "hELLO wORLD fOO")) (s 0)) (dotimes (i 2000000 s) (when (string-equal a b) (incf s)))))
(defbench "str2/string<-sort-5k"
  (aref (sort (coerce *strs-5k* 'vector) #'string<) 0))
(defbench "str2/string-lessp-sort-5k"
  (aref (sort (coerce *strs-5k* 'vector) #'string-lessp) 0))
(defbench "str2/string-downcase-200k"
  (let ((s 0) (str (copy-seq "Hello World MIXED case 123"))) (dotimes (i 200000 s) (incf s (char-code (char (string-downcase str) (mod i 26)))))))
(defbench "str2/map-string-char-upcase-50k"
  (let ((s 0) (str (make-string 100 :initial-element #\q))) (dotimes (i 50000 s) (incf s (char-code (char (map 'string #'char-upcase str) 5))))))
(defbench "str2/subseq-string-1M"
  (let ((s 0) (str (copy-seq "the quick brown fox jumps over the lazy dog"))) (dotimes (i 1000000 s) (incf s (length (subseq str 4 (+ 10 (mod i 20))))))))
(defbench "str2/search-substring-10k"
  (let ((s 0)) (dotimes (i 20 s) (incf s (or (search "Word 59997" *text*) 0)))))
(defbench "str2/split-words"
  (let ((n 0) (start 0) (txt *text*))
    (loop for pos = (position #\Space txt :start start)
          do (incf n) (if pos (setq start (1+ pos)) (return)))
    n))
(defbench "str2/vector-push-extend-chars-2M"
  (let ((s (make-array 0 :element-type 'character :adjustable t :fill-pointer 0)))
    (dotimes (i 2000000 (length s)) (vector-push-extend (code-char (+ 97 (mod i 26))) s))))
(defbench "str2/write-string-to-string-stream"
  (length (with-output-to-string (o) (dotimes (i 500000) (write-string "abcdefgh" o)))))
(defbench "str2/princ-symbol-to-string-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (length (princ-to-string 'multiple-value-bind))))))
(defbench "str2/prin1-string-escapes-100k"
  (let ((s 0) (str (copy-seq "he said \"hi\\there\""))) (dotimes (i 100000 s) (incf s (length (prin1-to-string str))))))
(defbench "str2/char-equal-loop-10M"
  (let ((s 0)) (dotimes (i 10000000 s) (when (char-equal (code-char (+ 65 (mod i 26))) #\m) (incf s)))))
(defbench "str2/digit-char-p-5M"
  (let ((s 0)) (dotimes (i 5000000 s) (let ((d (digit-char-p (code-char (+ 40 (mod i 60))) 16))) (when d (incf s d))))))
(defbench "str2/string-to-number-parse-float-50k"
  (let ((s 0d0)) (dotimes (i 50000 s) (incf s (let ((*read-default-float-format* 'double-float)) (read-from-string "12345.678e-3"))))))
(defbench "str2/concatenate-many-20k"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (length (apply #'concatenate 'string (subseq *strs-5k* 0 20)))))))
(defbench "str2/format-~a-strings-join-5k"
  (let ((s 0)) (dotimes (i 50 s) (incf s (length (format nil "~{~A~^, ~}" *strs-5k*))))))
(defbench "str2/string-to-octets-ish-1M"
  (let ((s 0) (str (copy-seq "naïve café résumé"))) (dotimes (i 100000 s) (dotimes (j (length str)) (incf s (char-code (char str j)))))))

;;; ---------------- printer / format ----------------
(defbench "fmt/~F-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (length (format nil "~,3F" (/ i 7d0)))))))
(defbench "fmt/~E-50k"
  (let ((s 0)) (dotimes (i 50000 s) (incf s (length (format nil "~,4E" (/ (1+ i) 7d0)))))))
(defbench "fmt/~$-100k"
  (let ((s 0)) (dotimes (i 100000 s) (incf s (length (format nil "~$" (/ i 3d0)))))))
(defbench "fmt/~X-~B-~O-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (length (format nil "~X ~B ~O" i i i))))))
(defbench "fmt/~:D-commas-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (length (format nil "~:D" (* i 12345)))))))
(defbench "fmt/~10A-padding-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (length (format nil "~10A|~10@A" "ab" i))))))
(defbench "fmt/justify-~<~>-20k"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (length (format nil "~40<~A~;~A~;~A~>" "left" i "right"))))))
(defbench "fmt/~:{~}-nested-20k"
  (let ((s 0) (d '((a 1) (b 2) (c 3) (d 4)))) (dotimes (i 20000 s) (incf s (length (format nil "~:{[~A=~D]~}" d))))))
(defbench "fmt/~R-cardinal-50k"
  (let ((s 0)) (dotimes (i 50000 s) (incf s (length (format nil "~R" (* i 1001)))))))
(defbench "fmt/format-stream-t-null"
  (let ((o (make-broadcast-stream))) (dotimes (i 200000 i) (format o "~D: ~A~%" i "x"))))
(defbench "print/prin1-list-of-floats-5k"
  (let ((l (loop for i below 100 collect (/ i 3d0))) (s 0)) (dotimes (i 500 s) (incf s (length (prin1-to-string l))))))
(defbench "print/print-circle-tree"
  (let ((*print-circle* t) (s 0) (l (loop for i below 200 collect (list i (format nil "s~D" i)))))
    (dotimes (i 200 s) (incf s (length (prin1-to-string l))))))
(defbench "print/pprint-big-form"
  (let ((form (read-from-string "(defun foo (x y z) (let ((a (+ x y)) (b (* y z))) (loop for i from 0 below 100 when (evenp i) collect (list a b i) into r finally (return (mapcar (lambda (e) (cons e e)) r)))))")) (s 0))
    (dotimes (i 1000 s) (incf s (length (let ((*print-pretty* t) (*print-right-margin* 50)) (prin1-to-string form)))))))
(defbench "print/write-to-string-keys-100k"
  (let ((s 0)) (dotimes (i 100000 s) (incf s (length (write-to-string i :base 16 :radix t))))))
(defbench "print/prin1-symbol-pkg-100k"
  (let ((s 0)) (dotimes (i 100000 s) (incf s (length (prin1-to-string 'sb-or-col-sym))))))
(defbench "print/print-ratio-complex-100k"
  (let ((s 0)) (dotimes (i 100000 s) (incf s (length (prin1-to-string (list (/ i 7) (complex i 2))))))))

;;; ---------------- reader ----------------
(defbench "read/numbers-list-big"
  (let ((txt (with-output-to-string (o) (format o "(") (dotimes (i 50000) (format o "~D " (* i 37))) (format o ")"))))
    (length (read-from-string txt))))
(defbench "read/floats-list"
  (let ((txt (with-output-to-string (o) (format o "(") (dotimes (i 20000) (format o "~F " (/ i 7d0))) (format o ")"))))
    (length (read-from-string txt))))
(defbench "read/symbols-new-interning"
  (let ((txt (with-output-to-string (o) (format o "(") (dotimes (i 20000) (format o "sym-~D " i)) (format o ")"))))
    (length (let ((*package* (or (find-package "ADV2-R") (make-package "ADV2-R" :use nil)))) (read-from-string txt)))))
(defbench "read/strings-and-chars"
  (let ((txt (with-output-to-string (o) (format o "(") (dotimes (i 20000) (format o "\"str~D\" #\\a " i)) (format o ")"))))
    (length (read-from-string txt))))
(defbench "read/read-char-string-stream-2M"
  (let ((txt (make-string 2000000 :initial-element #\z)) (n 0))
    (with-input-from-string (in txt) (loop for c = (read-char in nil) while c do (incf n)))
    n))
(defbench "read/peek-unread-500k"
  (let ((txt (make-string 500000 :initial-element #\z)) (n 0))
    (with-input-from-string (in txt) (loop for c = (peek-char nil in nil) while c do (read-char in) (incf n)))
    n))

;;; ---------------- sequences 2 ----------------
(defbench "seq2/sort-fixnum-vector-200k"
  (let ((v (make-array 200000))) (dotimes (i 200000) (setf (svref v i) (mod (* i 7919) 200003))) (svref (sort v #'<) 100)))
(defbench "seq2/sort-double-vector-100k"
  (let ((v (copy-seq *dvec-100k*))) (aref (sort v #'<) 100)))
(defbench "seq2/sort-list-key-50k"
  (let ((l (loop for i below 50000 collect (cons (mod (* i 7919) 50021) i)))) (car (first (sort l #'< :key #'car)))))
(defbench "seq2/stable-sort-list-100k"
  (let ((l (loop for i below 100000 collect (mod (* i 7919) 1000)))) (first (stable-sort l #'<))))
(defbench "seq2/remove-if-not-vector-1k"
  (let ((s 0)) (dotimes (i 1000 s) (incf s (length (remove-if-not #'evenp *vec-10k*))))))
(defbench "seq2/delete-vector-1k"
  (let ((s 0)) (dotimes (i 1000 s) (incf s (length (delete 5 (copy-seq *vec-10k*)))))))
(defbench "seq2/count-test-equal-500"
  (let ((s 0)) (dotimes (i 500 s) (incf s (count "Item-5-zero" *strs-5k* :test #'string=)))))
(defbench "seq2/find-if-start-end-vector"
  (let ((s 0)) (dotimes (i 5000 s) (incf s (or (find-if (lambda (x) (> x 10000)) *vec-10k* :start 0 :end 10000) 0)))))
(defbench "seq2/reverse-vector-2k"
  (let ((s 0)) (dotimes (i 2000 s) (incf s (svref (reverse *vec-10k*) 0)))))
(defbench "seq2/map-nil-list-2k"
  (let ((s 0)) (dotimes (i 2000 s) (map nil (lambda (x) (incf s x)) *ints-10k*))))
(defbench "seq2/mapcan-500"
  (let ((s 0)) (dotimes (i 500 s) (incf s (length (mapcan (lambda (x) (if (evenp x) (list x))) *ints-10k*))))))
(defbench "seq2/maplist-200"
  (let ((s 0) (l (subseq *ints-10k* 0 1000))) (dotimes (i 4000 s) (incf s (length (maplist #'car l))))))
(defbench "seq2/reduce-key-vector-1k"
  (let ((s 0) (v (coerce *alist-1k* 'vector))) (dotimes (i 1000 s) (incf s (reduce #'+ v :key #'cdr)))))
(defbench "seq2/substitute-if-vector-1k"
  (let ((s 0)) (dotimes (i 1000 s) (incf s (svref (substitute-if 0 #'oddp *vec-10k*) 1)))))
(defbench "seq2/position-if-from-end-vec-5k"
  (let ((s 0)) (dotimes (i 500 s) (incf s (position-if #'zerop *vec-10k* :from-end t)))))
(defbench "seq2/mismatch-vectors-5k"
  (let ((a (copy-seq *vec-10k*)) (b (copy-seq *vec-10k*)) (s 0)) (setf (svref b 9990) -1) (dotimes (i 500 s) (incf s (mismatch a b)))))
(defbench "seq2/search-vector-test-200"
  (let ((s 0) (pat (subseq *vec-10k* 9000 9010))) (dotimes (i 200 s) (incf s (search pat *vec-10k* :test #'eql)))))
(defbench "seq2/fill-string-replace-50k"
  (let ((a (make-string 1000)) (b (make-string 1000 :initial-element #\b))) (dotimes (i 50000 (char a 3)) (fill a #\a) (replace a b :start1 10 :end1 500))))
(defbench "seq2/concatenate-vectors-20k"
  (let ((s 0) (a (subseq *vec-10k* 0 100))) (dotimes (i 20000 s) (incf s (length (concatenate 'vector a a a))))))
(defbench "seq2/coerce-vector-list-2k"
  (let ((s 0)) (dotimes (i 2000 s) (incf s (length (coerce *vec-10k* 'list))))))
(defbench "seq2/elt-on-vector-generic-20M"
  (let ((s 0) (v *vec-10k*)) (dotimes (k 2000 s) (dotimes (i 10000) (incf s (elt v i))))))
(defbench "seq2/length-of-list-50k"
  (let ((s 0)) (dotimes (i 5000 s) (incf s (length *ints-10k*)))))

;;; ---------------- lists 2 ----------------
(defbench "list2/union-big-200"
  (let ((a (subseq *ints-10k* 0 2000)) (b (subseq *ints-10k* 1000 3000)) (s 0)) (dotimes (i 200 s) (incf s (length (union a b))))))
(defbench "list2/intersection-big"
  (let ((a (subseq *ints-10k* 0 2000)) (b (subseq *ints-10k* 1000 3000)) (s 0)) (dotimes (i 200 s) (incf s (length (intersection a b))))))
(defbench "list2/set-difference-big"
  (let ((a (subseq *ints-10k* 0 2000)) (b (subseq *ints-10k* 1000 3000)) (s 0)) (dotimes (i 2 s) (incf s (length (set-difference a b))))))
(defbench "list2/pushnew-1k"
  (let ((s 0)) (dotimes (k 20 s) (let ((l nil)) (dotimes (i 2000) (pushnew (mod i 1000) l)) (incf s (length l))))))
(defbench "list2/assoc-key-test-2k"
  (let ((s 0)) (dotimes (i 2000 s) (incf s (cdr (assoc (mod i 1000) *alist-1k* :test #'= :key #'identity))))))
(defbench "list2/rassoc-1k"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (car (rassoc (let ((j (mod i 1000))) (* j j)) *alist-1k*))))))
(defbench "list2/member-equal-strings-1k"
  (let ((s 0)) (dotimes (i 1000 s) (when (member (format nil "Item-~D-zero" 4999) *strs-5k* :test #'equal) (incf s)))))
(defbench "list2/subst-tree"
  (let ((s 0)) (dotimes (i 20 s) (incf s (if (consp (subst 'x 42 *tree*)) 1 0)))))
(defbench "list2/sublis-tree"
  (let ((s 0) (al '((1 . a) (2 . b) (3 . c)))) (dotimes (i 20 s) (incf s (if (consp (sublis al *tree*)) 1 0)))))
(defbench "list2/copy-tree-tree-equal"
  (let ((s 0)) (dotimes (i 20 s) (when (tree-equal *tree* (copy-tree *tree*)) (incf s)))))
(defbench "list2/getf-plist-5M"
  (let ((s 0)) (dotimes (i 1000000 s) (incf s (getf *plist* :k25)))))
(defbench "list2/butlast-nthcdr-50k"
  (let ((s 0) (l (subseq *ints-10k* 0 100))) (dotimes (i 50000 s) (incf s (length (butlast l 3))) (incf s (car (nthcdr 50 l))))))
(defbench "list2/nconc-append-loop"
  (let ((s 0)) (dotimes (k 200 s) (let ((l nil)) (dotimes (i 500) (setq l (nconc l (list i)))) (incf s (length l))))))
(defbench "list2/list*-values-list-2M"
  (let ((s 0)) (dotimes (i 2000000 s) (incf s (length (list* 1 2 (list i)))))))
(defbench "list2/destructuring-loop"
  (let ((s 0) (l (loop for i below 1000 collect (list i (list (* 2 i) (* 3 i)))))) (dotimes (k 500 s) (loop for (a (b c)) in l do (incf s (+ a b c))))))

;;; ---------------- hash 2 ----------------
(defbench "hash2/large-table-1M-fixnum"
  (let ((h (make-hash-table)) (s 0)) (dotimes (i 1000000) (setf (gethash i h) i)) (dotimes (i 1000000 s) (incf s (gethash i h)))))
(defbench "hash2/string-equal-keys-insert-remove"
  (let ((h (make-hash-table :test 'equal)) (keys (coerce *strs-5k* 'vector)))
    (dotimes (k 20 (hash-table-count h)) (dotimes (i 5000) (setf (gethash (svref keys i) h) i)) (dotimes (i 2500) (remhash (svref keys i) h)))))
(defbench "hash2/sxhash-list-1M"
  (let ((s 0) (l (list 1 2 "abc" 'foo 4.5d0))) (dotimes (i 1000000 s) (setq s (logxor s (sxhash l))))))
(defbench "hash2/clrhash-reuse"
  (let ((h (make-hash-table)) (s 0)) (dotimes (k 2000 s) (dotimes (i 100) (setf (gethash i h) i)) (incf s (hash-table-count h)) (clrhash h))))
(defbench "hash2/with-hash-table-iterator"
  (let ((h (make-hash-table)) (s 0)) (dotimes (i 100000) (setf (gethash i h) i))
    (dotimes (k 10 s) (with-hash-table-iterator (next h) (loop (multiple-value-bind (more key val) (next) (unless more (return)) (incf s (+ key val))))))))
(defbench "hash2/loop-hash-keys"
  (let ((h (make-hash-table)) (s 0)) (dotimes (i 100000) (setf (gethash i h) i))
    (dotimes (k 10 s) (loop for v being the hash-values of h do (incf s v)))))
(defbench "hash2/weak-key-table"
  (let ((h (make-hash-table :test 'eq #+sbcl :weakness #+sbcl :key #-sbcl :weakness #-sbcl :key)) (keep (make-array 10000)) (s 0))
    (dotimes (i 10000) (let ((k (list i))) (setf (svref keep i) k (gethash k h) i)))
    (dotimes (i 10000 s) (incf s (gethash (svref keep i) h)))))
(defbench "hash2/equalp-struct-keys"
  (let ((h (make-hash-table :test 'equalp)) (s 0)) (dotimes (i 20000) (setf (gethash (vector i (* 2 i)) h) i))
    (dotimes (i 20000 s) (incf s (gethash (vector i (* 2 i)) h)))))
(defbench "hash2/symbol-keys-eq-intern"
  (let ((h (make-hash-table :test 'eq)) (syms (loop for i below 1000 collect (intern (format nil "ADV2-S~D" i) :cl-user))) (s 0))
    (dolist (x syms) (setf (gethash x h) 1)) (dotimes (k 1000 s) (dolist (x syms) (incf s (gethash x h))))))

;;; ---------------- numbers 2 ----------------
(defbench "num2/exp-log-1M"
  (let ((s 0d0)) (dotimes (i 1000000 s) (incf s (log (exp (/ (float i 1d0) 1000000d0)))))))
(defbench "num2/expt-double-1M"
  (let ((s 0d0)) (dotimes (i 1000000 s) (incf s (expt 1.000001d0 (float i 1d0))))))
(defbench "num2/expt-integer-bignum"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (integer-length (expt 3 (+ 500 (mod i 2000))))))))
(defbench "num2/isqrt-bignum-2k"
  (let ((s 0) (n *big-n*)) (dotimes (i 2000 s) (incf s (integer-length (isqrt (+ n i)))))))
(defbench "num2/logand-ash-bignum-200k"
  (let ((s 0) (b (expt 2 200))) (dotimes (i 200000 s) (incf s (logcount (logand (ash b (- (mod i 64))) (+ b i)))))))
(defbench "num2/ratio-add-mul-200k"
  (let ((s 0)) (dotimes (i 2000 (integer-length (numerator s))) (setq s (* (+ s (/ 1 (+ 2 (mod i 17)))) 1/2)))))
(defbench "num2/complex-arith-1M"
  (let ((z #c(0d0 0d0))) (dotimes (i 1000000 (realpart z)) (setq z (+ (* z #c(0.5d0 0.1d0)) #c(1d0 0.5d0))))))
(defbench "num2/sqrt-negative-complex-200k"
  (let ((s 0d0)) (dotimes (i 200000 s) (incf s (imagpart (sqrt (- (float i 1d0))))))))
(defbench "num2/coerce-ratio-double-1M"
  (let ((s 0d0)) (dotimes (i 1000000 s) (incf s (coerce (/ i 7) 'double-float)))))
(defbench "num2/rational-of-double-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (denominator (rational (/ (float i 1d0) 8d0)))))))
(defbench "num2/rationalize-50k"
  (let ((s 0)) (dotimes (i 50000 s) (incf s (denominator (rationalize (/ (float i 1d0) 7d0)))))))
(defbench "num2/decode-float-2M"
  (let ((s 0)) (dotimes (i 2000000 s) (multiple-value-bind (m e) (decode-float (float (1+ i) 1d0)) (declare (ignore m)) (incf s e)))))
(defbench "num2/integer-decode-float-2M"
  (let ((s 0)) (dotimes (i 2000000 s) (multiple-value-bind (m e) (integer-decode-float (float (1+ i) 1d0)) (incf s (+ (logand m 1) e))))))
(defbench "num2/round-truncate-divisor-5M"
  (let ((s 0)) (dotimes (i 5000000 s) (incf s (round i 7)) (incf s (mod (- i) 13)))))
(defbench "num2/min-max-mixed-5M"
  (let ((s 0d0)) (dotimes (i 5000000 s) (incf s (max 0.5d0 (min i 100))))))
(defbench "num2/single-float-untyped-2M"
  (let ((s 0f0)) (dotimes (i 2000000 s) (setq s (+ (* s 0.999f0) (float i 1f0))))))
(defbench "num2/parse-integer-hex-500k"
  (let ((s 0)) (dotimes (i 500000 s) (incf s (parse-integer "DEADBEEF" :radix 16)))))
(defbench "num2/number-to-string-base16-500k"
  (let ((s 0)) (dotimes (i 500000 s) (incf s (length (write-to-string (* i 99991) :base 16))))))
(defbench "num2/sin-cos-atan-1M"
  (let ((s 0d0)) (dotimes (i 1000000 s) (let ((x (/ (float i 1d0) 1000d0))) (incf s (+ (sin x) (cos x) (atan x 2d0)))))))
(defbench "num2/float-equality-compare-5M"
  (let ((s 0) (a 1.5d0)) (dotimes (i 5000000 s) (when (= a (* 0.5d0 (mod i 7))) (incf s)))))
(defbench "num2/fixnum-bignum-compare-5M"
  (let ((s 0) (b (expt 2 70))) (dotimes (i 5000000 s) (when (< i b) (incf s)))))
(defbench "num2/gcd-lcm-bignum-20k"
  (let ((s 0) (a (expt 6 100)) (b (expt 10 80))) (dotimes (i 20000 s) (incf s (integer-length (lcm (+ a i) b))))))
(defbench "num2/signum-abs-float-5M"
  (let ((s 0d0)) (dotimes (i 5000000 s) (incf s (* (signum (- i 2500000)) (abs (float i 1d0)))))))

;;; ---------------- typed numeric kernels ----------------
(defun k-crc32-table ()
  (let ((tab (make-array 256 :element-type '(unsigned-byte 32))))
    (dotimes (n 256 tab)
      (let ((c n)) (dotimes (k 8) (setq c (if (logbitp 0 c) (logxor #xEDB88320 (ash c -1)) (ash c -1)))) (setf (aref tab n) c)))))
(defvar *crc-tab* (k-crc32-table))
(defvar *bytes-1m* (let ((v (make-array 1000000 :element-type '(unsigned-byte 8)))) (dotimes (i 1000000 v) (setf (aref v i) (logand (* i 31) 255)))))
(defun k-crc32 (buf tab)
  (declare (optimize (speed 3) (safety 0)) (type (simple-array (unsigned-byte 8) (*)) buf) (type (simple-array (unsigned-byte 32) (256)) tab))
  (let ((crc #xFFFFFFFF)) (declare (type (unsigned-byte 32) crc))
    (dotimes (i (length buf) (logxor crc #xFFFFFFFF))
      (setq crc (logxor (aref tab (logand (logxor crc (aref buf i)) #xFF)) (ash crc -8))))))
(defbench "kern/crc32-1MB" (k-crc32 *bytes-1m* *crc-tab*))
(defun k-murmur-mix (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((h 0)) (declare (type (unsigned-byte 32) h))
    (dotimes (i n h)
      (let ((k (logand (* (logand i #xFFFFFFFF) #xcc9e2d51) #xFFFFFFFF)))
        (declare (type (unsigned-byte 32) k))
        (setq k (logand (logior (ash k 15) (ash k -17)) #xFFFFFFFF))
        (setq h (logand (+ (* (logxor h k) 5) #xe6546b64) #xFFFFFFFF))))))
(defbench "kern/murmur-mix-5M" (k-murmur-mix 5000000))
(defun k-ub16-sum (v)
  (declare (optimize (speed 3) (safety 0)) (type (simple-array (unsigned-byte 16) (*)) v))
  (let ((s 0)) (declare (fixnum s)) (dotimes (k 100 s) (dotimes (i (length v)) (incf s (aref v i))))))
(defbench "kern/ub16-array-sum" (k-ub16-sum (make-array 100000 :element-type '(unsigned-byte 16) :initial-element 7)))
(defun k-sb32-dot (a b)
  (declare (optimize (speed 3) (safety 0)) (type (simple-array (signed-byte 32) (*)) a b))
  (let ((s 0)) (declare (fixnum s)) (dotimes (k 100 s) (dotimes (i (length a)) (incf s (* (aref a i) (aref b i)))))))
(defbench "kern/sb32-dot" (k-sb32-dot (make-array 100000 :element-type '(signed-byte 32) :initial-element -3)
                                     (make-array 100000 :element-type '(signed-byte 32) :initial-element 5)))
(defun k-single-saxpy (x y)
  (declare (optimize (speed 3) (safety 0)) (type (simple-array single-float (*)) x y))
  (dotimes (k 100 (aref y 5)) (dotimes (i (length x)) (setf (aref y i) (+ (* 1.0001f0 (aref x i)) (aref y i))))))
(defbench "kern/single-saxpy" (k-single-saxpy (make-array 100000 :element-type 'single-float :initial-element 1f0)
                                              (make-array 100000 :element-type 'single-float :initial-element 0f0)))
(defun k-ldb-dpb (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((s 0)) (declare (fixnum s))
    (dotimes (i n s) (setq s (logand #xFFFFFF (+ s (ldb (byte 8 8) i) (dpb (logand i 15) (byte 4 4) 0)))))))
(defbench "kern/ldb-dpb-10M" (k-ldb-dpb 10000000))
(defun k-complex-mandel (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((count 0)) (declare (fixnum count))
    (dotimes (y n count)
      (dotimes (x n)
        (let ((c (complex (- (/ (* 2d0 x) n) 1.5d0) (- (/ (* 2d0 y) n) 1d0))) (z #c(0d0 0d0)))
          (declare (type (complex double-float) c z))
          (when (dotimes (k 50 t) (setq z (+ (* z z) c)) (when (> (abs z) 2d0) (return nil))) (incf count)))))))
(defbench "kern/complex-double-mandel-200" (k-complex-mandel 200))
(defun k-dvec-reduce (v)
  (declare (optimize (speed 3) (safety 0)) (type (simple-array double-float (*)) v))
  (let ((s 0d0) (m 0d0)) (declare (double-float s m))
    (dotimes (k 20 (+ s m)) (dotimes (i (length v)) (let ((x (aref v i))) (incf s (* x x)) (setq m (max m x)))))))
(defbench "kern/double-sumsq-max" (k-dvec-reduce *dvec-100k*))
(defun k-fib-double (n) (if (< n 2d0) n (+ (k-fib-double (- n 1d0)) (k-fib-double (- n 2d0)))))
(defbench "kern/fib-double-untyped-25" (k-fib-double 25d0))
(defun k-int-matmul (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((a (make-array (list n n) :element-type 'fixnum :initial-element 3))
        (b (make-array (list n n) :element-type 'fixnum :initial-element 2))
        (c (make-array (list n n) :element-type 'fixnum :initial-element 0)))
    (declare (type (simple-array fixnum (* *)) a b c))
    (dotimes (i n) (dotimes (j n) (let ((s 0)) (declare (fixnum s)) (dotimes (k n) (incf s (* (aref a i k) (aref b k j)))) (setf (aref c i j) s))))
    (aref c 1 1)))
(defbench "kern/int-matmul-unknown-dims-150" (k-int-matmul 150))
(defun k-bit-count (v)
  (declare (optimize (speed 3) (safety 0)) (type simple-bit-vector v))
  (let ((s 0)) (dotimes (k 2000 s) (incf s (count 1 v)))))
(defbench "kern/count-bits-200x100k" (k-bit-count (let ((b (make-array 100000 :element-type 'bit))) (dotimes (i 100000 b) (setf (sbit b i) (logand i 1))))))
(defun k-logcount64 (n)
  (declare (optimize (speed 3) (safety 0)) (fixnum n))
  (let ((s 0)) (declare (fixnum s)) (dotimes (i n s) (incf s (logcount (logand (* i 2654435761) #xFFFFFFFFFFFF))))))
(defbench "kern/logcount-5M" (k-logcount64 5000000))

;;; ---------------- CLOS 2 ----------------
(defclass c2-base () ((a :initarg :a :accessor c2-a :initform 0) (b :initarg :b :accessor c2-b :initform 0)))
(defclass c2-mid (c2-base) ((c :initarg :c :accessor c2-c :initform 0)))
(defclass c2-leaf (c2-mid) ((d :initarg :d :accessor c2-d :initform 0) (shared :allocation :class :accessor c2-shared :initform 7)))
(defmethod initialize-instance :after ((o c2-mid) &key) (setf (slot-value o 'c) 1))
(defgeneric c2-kw (o &key x y))
(defmethod c2-kw ((o c2-base) &key (x 1) (y 2)) (+ x y (c2-a o)))
(defgeneric c2-plus (o) (:method-combination +))
(defmethod c2-plus + ((o c2-base)) 1)
(defmethod c2-plus + ((o c2-mid)) 2)
(defmethod c2-plus + ((o c2-leaf)) 3)
(defbench "clos2/make-instance-after-method-200k"
  (let ((s 0)) (dotimes (i 200000 s) (incf s (c2-c (make-instance 'c2-mid :a i))))))
(defbench "clos2/make-instance-variable-class-200k"
  (let ((s 0) (classes (vector 'c2-base 'c2-mid 'c2-leaf))) (dotimes (i 200000 s) (incf s (c2-a (make-instance (svref classes (mod i 3)) :a 1))))))
(defbench "clos2/slot-value-variable-name-2M"
  (let ((o (make-instance 'c2-leaf :a 1 :b 2 :c 3 :d 4)) (names (vector 'a 'b 'c 'd)) (s 0))
    (dotimes (i 2000000 s) (incf s (slot-value o (svref names (logand i 3)))))))
(defbench "clos2/with-slots-2M"
  (let ((o (make-instance 'c2-leaf :a 1 :b 2)) (s 0)) (dotimes (i 2000000 s) (with-slots (a b) o (incf s (+ a b)) (setf a (logand i 7))))))
(defbench "clos2/class-allocation-slot-5M"
  (let ((o (make-instance 'c2-leaf)) (s 0)) (dotimes (i 5000000 s) (incf s (c2-shared o)))))
(defbench "clos2/keyword-method-1M"
  (let ((o (make-instance 'c2-base :a 1)) (s 0)) (dotimes (i 1000000 s) (incf s (c2-kw o :y i)))))
(defbench "clos2/method-combination-plus-1M"
  (let ((o (make-instance 'c2-leaf)) (s 0)) (dotimes (i 1000000 s) (incf s (c2-plus o)))))
(defbench "clos2/typep-class-instance-10M"
  (let ((o (make-instance 'c2-leaf)) (s 0)) (dotimes (i 10000000 s) (when (typep o 'c2-mid) (incf s)))))
(defbench "clos2/slot-boundp-5M"
  (let ((o (make-instance 'c2-leaf)) (s 0)) (dotimes (i 5000000 s) (when (slot-boundp o 'd) (incf s)))))
(defbench "clos2/change-class-50k"
  (let ((s 0)) (dotimes (i 50000 s) (let ((o (make-instance 'c2-base :a i))) (change-class o 'c2-leaf) (incf s (c2-a o))))))
(defbench "clos2/reinitialize-instance-200k"
  (let ((o (make-instance 'c2-base)) (s 0)) (dotimes (i 200000 s) (reinitialize-instance o :a i) (incf s (c2-a o)))))
(defbench "clos2/defmethod-at-runtime-200"
  (dotimes (i 200 t) (eval `(defmethod c2-dyn ((x integer) (y (eql ,i))) ,i))))
(defbench "clos2/many-classes-dispatch-1M"
  (progn
    (unless (find-class 'c2-k49 nil)
      (dotimes (i 50) (eval `(defclass ,(intern (format nil "C2-K~D" i)) () ())))
      (eval '(defgeneric c2-many (x)))
      (dotimes (i 50) (eval `(defmethod c2-many ((x ,(intern (format nil "C2-K~D" i)))) ,i))))
    (let ((objs (coerce (loop for i below 50 collect (make-instance (intern (format nil "C2-K~D" i)))) 'simple-vector)) (s 0))
      (dotimes (i 1000000 s) (incf s (funcall 'c2-many (svref objs (mod i 50))))))))
(defstruct (s2-base) (a 0 :type fixnum))
(defstruct (s2-mid (:include s2-base)) (b 0))
(defstruct (s2-leaf (:include s2-mid)) (c 0))
(defbench "struct2/include-accessor-typep-10M"
  (let ((o (make-s2-leaf :a 1 :b 2 :c 3)) (s 0)) (dotimes (i 10000000 s) (when (s2-mid-p o) (incf s (s2-base-a o))))))
(defbench "struct2/print-struct-20k"
  (let ((o (make-s2-leaf :a 1 :b "x" :c '(1 2))) (s 0)) (dotimes (i 20000 s) (incf s (length (prin1-to-string o))))))
(defbench "struct2/generic-on-struct-2M"
  (progn (unless (fboundp 's2-gf) (eval '(defgeneric s2-gf (x))) (eval '(defmethod s2-gf ((x s2-base)) 1)) (eval '(defmethod s2-gf ((x s2-leaf)) 2)))
         (let ((o (make-s2-leaf)) (s 0)) (dotimes (i 2000000 s) (incf s (funcall 's2-gf o))))))

;;; ---------------- control 2 ----------------
(defvar *d1* 0) (defvar *d2* 0) (defvar *d3* 0)
(defbench "ctl2/progv-200k"
  (let ((s 0) (syms '(*d1* *d2* *d3*))) (dotimes (i 200000 s) (progv syms (list i 1 2) (incf s (+ *d1* *d2* *d3*))))))
(defbench "ctl2/restart-case-invoke-50k"
  (let ((s 0)) (dotimes (i 50000 s) (incf s (restart-case (invoke-restart 'use-value i) (use-value (v) v))))))
(defbench "ctl2/handler-bind-nested-500k"
  (let ((s 0)) (dotimes (i 500000 s)
                 (handler-bind ((type-error #'identity))
                   (handler-bind ((arithmetic-error #'identity))
                     (handler-bind ((warning #'identity))
                       (incf s)))))))
(defbench "ctl2/signal-unhandled-condition-100k"
  (let ((s 0)) (dotimes (i 100000 s) (signal 'simple-condition :format-control "x") (incf s))))
(defbench "ctl2/ignore-errors-error-100k"
  (let ((s 0)) (dotimes (i 100000 s) (ignore-errors (error 'type-error :datum i :expected-type 'string)) (incf s))))
(defbench "ctl2/deep-recursion-100k"
  (labels ((d (n) (if (zerop n) 0 (1+ (d (1- n)))))) (let ((s 0)) (dotimes (i 200 s) (incf s (d 10000))))))
(defbench "ctl2/catch-throw-deep-10k"
  (labels ((d (n) (if (zerop n) (throw 'out n) (1+ (d (1- n))))))
    (let ((s 0)) (dotimes (i 1000 s) (incf s (catch 'out (d 1000)))))))
(defbench "ctl2/closure-counter-funcall-10M"
  (let* ((c 0) (f (lambda () (incf c)))) (dotimes (i 10000000 c) (funcall f))))
(defbench "ctl2/apply-many-args-200k"
  (let ((s 0) (l (loop for i below 50 collect i))) (dotimes (i 200000 s) (incf s (apply #'max l)))))
(defun ctl2-kw (&key a b c d e f g h) (+ (or a 0) (or b 0) (or c 0) (or d 0) (or e 0) (or f 0) (or g 0) (or h 0)))
(defbench "ctl2/many-keywords-2M"
  (let ((s 0)) (dotimes (i 2000000 s) (incf s (ctl2-kw :h 1 :a 2 :d i)))))
(defun ctl2-aok (&rest args &key a &allow-other-keys) (+ a (length args)))
(defbench "ctl2/allow-other-keys-2M"
  (let ((s 0)) (dotimes (i 2000000 s) (incf s (ctl2-aok :z 1 :a i :q 3)))))
(defbench "ctl2/multiple-value-list-nth-value-2M"
  (let ((s 0)) (dotimes (i 2000000 s) (incf s (length (multiple-value-list (floor i 7)))) (incf s (nth-value 1 (floor i 7))))))
(defbench "ctl2/values-list-2M"
  (let ((s 0) (l (list 1 2 3))) (dotimes (i 2000000 s) (multiple-value-bind (a b c) (values-list l) (incf s (+ a b c))))))
(defbench "ctl2/fdefinition-setf-fn-2M"
  (let ((s 0) (v (vector 1 2 3))) (dotimes (i 2000000 s) (funcall #'(setf svref) i v 0) (incf s (svref v 0)))))
(defbench "ctl2/funcall-generic-object-2M"
  (let ((s 0) (f #'c2-a) (o (make-instance 'c2-base :a 1))) (dotimes (i 2000000 s) (incf s (funcall f o)))))
(defbench "ctl2/tagbody-go-loop-50M"
  (let ((i 0) (s 0)) (tagbody top (when (< i 50000000) (incf s (logand i 3)) (incf i) (go top))) s))
(defbench "ctl2/loop-finally-collect-into-vector"
  (let ((s 0)) (dotimes (k 200 s) (incf s (length (loop for i below 10000 collect i into acc finally (return (coerce acc 'vector))))))))

;;; ---------------- symbols / packages / eval ----------------
(defbench "sym/gensym-500k"
  (let ((s 0)) (dotimes (i 500000 s) (incf s (length (symbol-name (gensym)))))))
(defbench "sym/find-symbol-2M"
  (let ((s 0)) (dotimes (i 2000000 s) (when (find-symbol "CAR" "COMMON-LISP") (incf s)))))
(defbench "sym/do-symbols-cl"
  (let ((s 0)) (dotimes (k 200 s) (do-external-symbols (x "COMMON-LISP") (incf s)))))
(defbench "sym/symbol-plist-set-get-2M"
  (let ((s 0)) (dotimes (i 2000000 s) (setf (get 'adv2-sym (if (evenp i) 'p 'q)) i) (incf s (get 'adv2-sym 'p 0)))))
(defbench "sym/keywordp-symbolp-10M"
  (let ((s 0) (v (vector :a 'b 1 "c"))) (dotimes (i 10000000 s) (when (keywordp (svref v (logand i 3))) (incf s)))))
(defbench "eval/eval-let-lambda-10k"
  (let ((s 0)) (dotimes (i 10000 s) (incf s (eval `(let ((x ,i)) (funcall (lambda (y) (* y 2)) x)))))))
(defbench "eval/compile-medium-function-50"
  (let ((s 0)) (dotimes (i 50 s)
                 (incf s (funcall (compile nil `(lambda (n) (let ((acc 0)) (dotimes (k n acc) (cond ((evenp k) (incf acc (* k ,i))) ((zerop (mod k 3)) (decf acc k)) (t (setq acc (logxor acc k)))))))) 10)))))
(defbench "eval/macroexpand-all-ish-2k"
  (let ((s 0)) (dotimes (i 2000 s) (incf s (length (princ-to-string (macroexpand '(defstruct foo a b))))))))
(defbench "eval/coerce-lambda-function-5k"
  (let ((s 0)) (dotimes (i 5000 s) (incf s (funcall (coerce `(lambda (x) (+ x ,i)) 'function) 1)))))
(defbench "eval/load-source-file"
  (let ((path "/tmp/adv2-load.lisp"))
    (with-open-file (o path :direction :output :if-exists :supersede)
      (dotimes (i 200) (format o "(defun adv2-loaded-~D (x) (if (> x ~D) (* x 2) (list x ~D)))~%" i i i)))
    (load path) (adv2-loaded-5 10)))

;;; ---------------- streams 2 ----------------
(defbench "io2/read-sequence-ub8-big"
  (let ((path "/tmp/adv2-big.bin"))
    (with-open-file (o path :direction :output :if-exists :supersede :element-type '(unsigned-byte 8)) (write-sequence *bytes-1m* o) (write-sequence *bytes-1m* o))
    (with-open-file (in path :element-type '(unsigned-byte 8))
      (let ((buf (make-array 65536 :element-type '(unsigned-byte 8))) (s 0))
        (loop for n = (read-sequence buf in) while (plusp n) do (incf s n)) s))))
(defbench "io2/read-sequence-chars"
  (let ((path "/tmp/adv2-text.txt"))
    (with-open-file (o path :direction :output :if-exists :supersede) (write-string *text* o))
    (with-open-file (in path) (let ((buf (make-string 65536)) (s 0)) (loop for n = (read-sequence buf in) while (plusp n) do (incf s n)) s))))
(defbench "io2/read-char-file"
  (let ((path "/tmp/adv2-text.txt"))
    (with-open-file (o path :direction :output :if-exists :supersede) (write-string *text* o))
    (with-open-file (in path) (loop for c = (read-char in nil) while c count t))))
(defbench "io2/format-to-file"
  (let ((path "/tmp/adv2-fmt.txt"))
    (with-open-file (o path :direction :output :if-exists :supersede) (dotimes (i 100000) (format o "~D,~A,~F~%" i "name" (/ i 4d0))))
    (with-open-file (in path) (file-length in))))
(defbench "io2/read-forms-from-file"
  (let ((path "/tmp/adv2-forms.lisp"))
    (with-open-file (o path :direction :output :if-exists :supersede) (dotimes (i 20000) (format o "(item ~D \"name~D\" (:a ~D :b 2.5))~%" i i i)))
    (with-open-file (in path) (let ((*package* (find-package :cl-user))) (loop for f = (read in nil) while f count t)))))
(defbench "io2/two-way-echo-concat-streams"
  (let ((s 0)) (dotimes (i 20000 s)
                 (let* ((in (make-concatenated-stream (make-string-input-stream "abc") (make-string-input-stream "def")))
                        (out (make-string-output-stream))
                        (e (make-echo-stream in out)))
                   (loop for c = (read-char e nil) while c do (incf s))
                   (incf s (length (get-output-stream-string out)))))))
(defbench "io2/probe-file-1k"
  (let ((s 0)) (dotimes (i 1000 s) (when (probe-file "/tmp/adv2-text.txt") (incf s)))))
(defbench "io2/pathname-parse-merge-100k"
  (let ((s 0)) (dotimes (i 100000 s) (incf s (length (namestring (merge-pathnames (parse-namestring "foo/bar.lisp") #p"/home/user/src/")))))))
(defbench "io2/string-input-stream-read-line"
  (let ((s 0)) (dotimes (k 10 s) (with-input-from-string (in *text*) (loop for l = (read-line in nil) while l do (incf s (length l)))))))

;;; ---------------- misc ----------------
(defbench "misc2/equalp-hash-tables"
  (let ((a (make-hash-table)) (b (make-hash-table)) (s 0)) (dotimes (i 1000) (setf (gethash i a) i (gethash i b) i))
    (dotimes (k 200 s) (when (equalp a b) (incf s)))))
(defbench "misc2/equal-strings-deep-lists"
  (let ((a (copy-tree (mapcar #'list *strs-5k*))) (b (copy-tree (mapcar #'list *strs-5k*))) (s 0)) (dotimes (k 100 s) (when (equal a b) (incf s)))))
(defbench "misc2/copy-seq-adjust-array"
  (let ((v (make-array 10 :adjustable t))) (dotimes (i 20000 (length v)) (setq v (adjust-array v (+ 10 i))))))
(defbench "misc2/make-array-initial-contents-5M"
  (let ((s 0) (l (list 1 2 3 4 5 6 7 8))) (dotimes (i 5000000 s) (incf s (aref (make-array 8 :initial-contents l) 7)))))
(defbench "misc2/vector-push-pop-5M"
  (let ((v (make-array 100 :fill-pointer 0)) (s 0)) (dotimes (i 5000000 s) (vector-push i v) (incf s (vector-pop v)))))
(defbench "misc2/decode-universal-time-200k"
  (let ((s 0)) (dotimes (i 200000 s) (multiple-value-bind (sec min hour) (decode-universal-time (+ 3900000000 (* i 61)) 0) (incf s (+ sec min hour))))))
(defbench "misc2/get-universal-time-1M"
  (let ((s 0)) (dotimes (i 1000000 s) (incf s (logand (get-universal-time) 1)))))
(defbench "misc2/random-state-copy-20k"
  (let ((s 0)) (dotimes (i 20000 s) (incf s (random 10 (make-random-state nil))))))
(defbench "misc2/char-name-name-char-200k"
  (let ((s 0)) (dotimes (i 200000 s) (when (name-char "Space") (incf s)))))
(defbench "misc2/sxhash-string-short-5M"
  (let ((s 0) (str (copy-seq "hello"))) (dotimes (i 5000000 s) (setq s (logxor s (sxhash str))))))

;;; ---------------- threads ----------------
#+sbcl (require :sb-concurrency)
(defun t2-make-thread (f) #+sbcl (sb-thread:make-thread f) #-sbcl (bt-shim-make-thread f))
(defun t2-join (th) #+sbcl (sb-thread:join-thread th) #-sbcl (bt-shim-join th))
(defbench "thread/create-join-500"
  (if (fboundp 't2-make-thread)
      (let ((s 0)) (dotimes (i 500 s) (incf s (or (ignore-errors (t2-join (t2-make-thread (lambda () 1)))) 0))))
      0))

(setq *adv-benches* (nreverse *adv-benches*))
(format t "~&IMPL ~A~%" (lisp-implementation-type))
(dolist (b *adv-benches*) (adv-run (car b) (cdr b)))
(format t "~&DONE~%")
