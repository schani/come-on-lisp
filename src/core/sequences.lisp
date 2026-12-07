;;;; Come On Lisp — Complete ANSI Sequence Library

(in-package #:cl-user)

;;; ============================================================================
;;; Core Sequence Accessors: LENGTH, ELT, COPY-SEQ, SUBSEQ, REVERSE, NREVERSE
;;; ============================================================================

(defun length (seq)
  (locally
      (declare (optimize (speed 3) (safety 0)))
    (cond
      ((null seq) 0)
      ((consp seq)
       (let ((n 0) (cur seq))
         (declare (type fixnum n))
         (tagbody
          lp
            (when (null cur) (return-from length n))
            (unless (consp cur) (%type-error cur 'list))
            (setq n (+ n 1))
            (setq cur (cdr cur))
            (go lp))))
      ((%otherp seq)
       (let ((wt (%widetag-of seq)))
         (declare (type fixnum wt))
         (cond
           ((and (>= wt 8) (<= wt 19)) (%hdr-data seq))
           ((and (= wt 20) (= (%hdr-data seq) 1))
            (or (%obj-ref seq 1) (%obj-ref seq 5))) ; fill-pointer or dim[0]
           (t (%type-error seq 'sequence)))))
      (t (%type-error seq 'sequence)))))

(defun elt (seq index)
  (unless (and (integerp index) (>= index 0))
    (%type-error index '(integer 0)))
  (cond
    ((listp seq)
     (let ((cell (nthcdr index seq)))
       (unless (consp cell)
         (%type-error index `(integer 0 (,(length seq)))))
       (car cell)))
    ((vectorp seq)
     (let ((n (length seq)))
       (unless (< index n)
         (%type-error index `(integer 0 (,n))))
       (aref seq index)))
    (t (%type-error seq 'sequence))))

(defun (setf elt) (val seq index)
  (unless (and (integerp index) (>= index 0))
    (%type-error index '(integer 0)))
  (cond
    ((listp seq)
     (let ((cell (nthcdr index seq)))
       (unless (consp cell)
         (%type-error index `(integer 0 (,(length seq)))))
       (rplaca cell val)
       val))
    ((vectorp seq)
     (let ((n (length seq)))
       (unless (< index n)
         (%type-error index `(integer 0 (,n))))
       (setf (aref seq index) val)))
    (t (%type-error seq 'sequence))))

(defun copy-seq (seq)
  (cond
    ((null seq) nil)
    ((consp seq) (copy-list seq))
    ((simple-base-string-p seq)
     (let* ((n (%hdr-data seq))
            (res (%alloc-vec 9 n 1)))
       (%rt-call 63 res 0 seq 0 n) ; RT_MEMCPY_RAW
       res))
    ((simple-vector-p seq)
     (let* ((n (%hdr-data seq))
            (res (%alloc-vec 8 n 8)))
       (dotimes (i n res)
         (%svset res i (svref seq i)))))
    ((vectorp seq)
     (let* ((n (length seq))
            (res (make-array n :element-type (array-element-type seq))))
       (dotimes (i n res)
         (setf (aref res i) (aref seq i)))))
    (t (%type-error seq 'sequence))))

(defun subseq (seq start &optional end)
  (let* ((len (length seq))
         (e (or end len))
         (n (- e start)))
    (cond
      ((listp seq)
       (if (<= n 0)
           nil
           (let ((head (cons nil nil))
                 (cur (nthcdr start seq)))
             (let ((tail head))
               (dotimes (i n (cdr head))
                 (let ((nc (cons (car cur) nil)))
                   (rplacd tail nc)
                   (setq tail nc)
                   (setq cur (cdr cur))))))))
      ((simple-base-string-p seq)
       (let ((res (%alloc-vec 9 n 1)))
         (when (> n 0) (%rt-call 63 res 0 seq start n))
         res))
      (t
       (let ((res (make-array n :element-type (array-element-type seq))))
         (dotimes (i n res)
           (setf (aref res i) (aref seq (+ start i)))))))))

(defun (setf subseq) (new-seq seq start &optional end)
  (replace seq new-seq :start1 start :end1 end)
  new-seq)

(defun reverse (seq)
  (cond
    ((null seq) nil)
    ((consp seq)
     (let ((res nil) (cur seq))
       (tagbody
        lp
          (when (null cur) (return-from reverse res))
          (setq res (cons (car cur) res))
          (setq cur (cdr cur))
          (go lp))))
    (t
     (let* ((n (length seq))
            (res (make-array n :element-type (array-element-type seq))))
       (dotimes (i n res)
         (setf (aref res i) (aref seq (- (- n 1) i))))))))

(defun nreverse (seq)
  (cond
    ((null seq) nil)
    ((consp seq) (nreconc seq nil))
    (t
     (let ((i 0)
           (j (- (length seq) 1)))
       (tagbody
        lp
          (when (>= i j) (return-from nreverse seq))
          (let ((tmp (aref seq i)))
            (setf (aref seq i) (aref seq j))
            (setf (aref seq j) tmp))
          (setq i (+ i 1) j (- j 1))
          (go lp))))))

;;; ============================================================================
;;; Sequence Creation, Concatenation, Filling, Mapping & Reducing
;;; ============================================================================

(defun %result-type-kind (type &optional (size nil size-p))
  "Classify sequence result-type -> (values kind et req-len); signal TYPE-ERROR for invalid sequence types."
  (let ((rt (if (fboundp '%expand-deftype) (%expand-deftype type) type)))
    (multiple-value-bind (kind et req-len)
        (cond
          ((eq rt 'list) (values :list t nil))
          ((eq rt 'null) (values :list t 0))
          ((or (eq rt 'cons) (and (consp rt) (eq (car rt) 'cons)))
           (when (and size-p (= size 0))
             (%type-error nil type))
           (values :list t nil))
          ((or (eq rt 'string) (eq rt 'simple-string) (eq rt 'base-string) (eq rt 'simple-base-string))
           (values :vector 'base-char nil))
          ((or (eq rt 'bit-vector) (eq rt 'simple-bit-vector))
           (values :vector 'bit nil))
          ((or (eq rt 'vector) (eq rt 'simple-vector))
           (values :vector t nil))
          ((and (consp rt) (member (car rt) '(string simple-string base-string simple-base-string)))
           (let ((sz (cadr rt)))
             (values :vector 'base-char (if (integerp sz) sz nil))))
          ((and (consp rt) (member (car rt) '(bit-vector simple-bit-vector)))
           (let ((sz (cadr rt)))
             (values :vector 'bit (if (integerp sz) sz nil))))
          ((and (consp rt) (eq (car rt) 'simple-vector))
           (let ((sz (cadr rt)))
             (values :vector t (if (integerp sz) sz nil))))
          ((and (consp rt) (eq (car rt) 'vector))
           (let ((et (if (or (null (cdr rt)) (eq (cadr rt) '*)) t (cadr rt)))
                 (sz (caddr rt)))
             (values :vector et (if (integerp sz) sz nil))))
          ((and (consp rt) (member (car rt) '(simple-array array)))
           (let ((et (if (or (null (cdr rt)) (eq (cadr rt) '*)) t (cadr rt)))
                 (dspec (caddr rt)))
             (cond
               ((eql dspec 1) (values :vector et nil))
               ((and (consp dspec) (null (cdr dspec)))
                (let ((sz (car dspec)))
                  (values :vector et (if (integerp sz) sz nil))))
               (t (%type-error type 'sequence)))))
          ((and (fboundp '%clos-class-p) (%clos-class-p rt))
           (let ((cn (class-name rt)))
             (if (member cn '(list cons null string simple-string base-string simple-base-string
                              bit-vector simple-bit-vector vector simple-vector))
                 (%result-type-kind cn size)
                 (%type-error type 'sequence))))
          (t (%type-error type 'sequence)))
      (when (and size-p req-len (/= size req-len))
        (%type-error size type))
      (values kind et req-len))))

(defun make-sequence (result-type size &key (initial-element nil ie-p))
  (unless (and (integerp size) (>= size 0))
    (%type-error size '(integer 0 *)))
  (multiple-value-bind (kind et) (%result-type-kind result-type size)
    (if (eq kind :list)
        (make-list size :initial-element initial-element)
        (if ie-p
            (make-array size :element-type et :initial-element initial-element)
            (make-array size :element-type et)))))

(defun concatenate (result-type &rest sequences)
  (multiple-value-bind (kind et) (%result-type-kind result-type)
    (if (eq kind :list)
        (let ((head (cons nil nil)))
          (let ((tail head))
            (dolist (s sequences (cdr head))
              (if (listp s)
                  (dolist (x s)
                    (let ((nc (cons x nil))) (rplacd tail nc) (setq tail nc)))
                  (let ((n (length s)))
                    (dotimes (i n)
                      (let ((nc (cons (aref s i) nil))) (rplacd tail nc) (setq tail nc))))))))
        (let ((total 0))
          (dolist (s sequences) (setq total (+ total (length s))))
          (let ((res (make-array total :element-type et))
                (pos 0))
            (dolist (s sequences res)
              (if (listp s)
                  (dolist (x s)
                    (setf (aref res pos) x)
                    (setq pos (+ pos 1)))
                  (let ((n (length s)))
                    (dotimes (i n)
                      (setf (aref res pos) (aref s i))
                      (setq pos (+ pos 1)))))))))))

(defun fill (seq item &key (start 0) end)
  (let ((len (length seq)))
    (unless (and (integerp start) (>= start 0) (<= start len))
      (%type-error start `(integer 0 ,len)))
    (when end
      (unless (and (integerp end) (>= end start) (<= end len))
        (%type-error end `(integer ,start ,len))))
    (let ((e (or end len)))
      (if (listp seq)
          (do ((cur (nthcdr start seq) (cdr cur))
               (i start (+ i 1)))
              ((or (null cur) (>= i e)) seq)
            (rplaca cur item))
          (do ((i start (+ i 1)))
              ((>= i e) seq)
            (setf (aref seq i) item))))))

(defun replace (seq1 seq2 &key (start1 0) end1 (start2 0) end2)
  (let* ((e1 (or end1 (length seq1)))
         (e2 (or end2 (length seq2)))
         (n (min (- e1 start1) (- e2 start2))))
    (when (> n 0)
      (if (and (eq seq1 seq2) (< start2 start1) (> (+ start2 n) start1))
          ;; Overlapping copy backwards
          (do ((k (- n 1) (- k 1)))
              ((< k 0))
            (setf (elt seq1 (+ start1 k)) (elt seq2 (+ start2 k))))
          ;; Copy forwards
          (dotimes (k n)
            (setf (elt seq1 (+ start1 k)) (elt seq2 (+ start2 k))))))
    seq1))

(defun map (result-type fn first-seq &rest more-seqs)
  (let* ((f (%coerce-fn fn))
         (seqs (cons first-seq more-seqs))
         (n (length first-seq)))
    (dolist (s more-seqs)
      (let ((ls (length s)))
        (when (< ls n) (setq n ls))))
    (cond
      ((null result-type)
       (dotimes (i n nil)
         (apply f (mapcar (lambda (s) (elt s i)) seqs))))
      (t
       (multiple-value-bind (kind et) (%result-type-kind result-type)
         (if (eq kind :list)
             (let ((head (cons nil nil)))
               (let ((tail head))
                 (dotimes (i n (cdr head))
                   (let ((nc (cons (apply f (mapcar (lambda (s) (elt s i)) seqs)) nil)))
                     (rplacd tail nc)
                     (setq tail nc)))))
             (let ((res (make-array n :element-type et)))
               (dotimes (i n res)
                 (setf (aref res i) (apply f (mapcar (lambda (s) (elt s i)) seqs)))))))))))

(defun map-into (result-seq fn &rest seqs)
  (let* ((f (%coerce-fn fn))
         (n (if (and (vectorp result-seq) (array-has-fill-pointer-p result-seq))
                (array-dimension result-seq 0)
                (length result-seq))))
    (dolist (s seqs)
      (let ((ls (length s)))
        (when (< ls n) (setq n ls))))
    (dotimes (i n)
      (let ((v (apply f (mapcar (lambda (s) (elt s i)) seqs))))
        (if (listp result-seq)
            (setf (nth i result-seq) v)
            (setf (row-major-aref result-seq i) v))))
    (when (and (vectorp result-seq) (array-has-fill-pointer-p result-seq))
      (setf (fill-pointer result-seq) n))
    result-seq))

(defun reduce (fn seq &key key from-end (start 0) end (initial-value nil iv-p))
  (let* ((f (%coerce-fn fn))
         (e (or end (length seq)))
         (n (- e start)))
    (cond
      ((<= n 0)
       (if iv-p initial-value (funcall f)))
      ((and (= n 1) (not iv-p))
       (let ((x (elt seq start)))
         (if key (funcall key x) x)))
      (from-end
       (let* ((idx (- e 1))
              (acc (if iv-p
                       initial-value
                       (let ((x (elt seq idx)))
                         (setq idx (- idx 1))
                         (if key (funcall key x) x)))))
         (do ((i idx (- i 1)))
             ((< i start) acc)
           (let ((x (elt seq i)))
             (setq acc (funcall f (if key (funcall key x) x) acc))))))
      (t
       (let* ((idx start)
              (acc (if iv-p
                       initial-value
                       (let ((x (elt seq idx)))
                         (setq idx (+ idx 1))
                         (if key (funcall key x) x)))))
         (do ((i idx (+ i 1)))
             ((>= i e) acc)
           (let ((x (elt seq i)))
             (setq acc (funcall f acc (if key (funcall key x) x))))))))))

;;; ============================================================================
;;; Predicates: EVERY, SOME, NOTEVERY, NOTANY
;;; ============================================================================

(defun col::%every2 (pred seq)
  (declare (optimize (speed 3) (safety 0)))
  (let ((f (if (functionp pred) pred (%coerce-fn pred))))
    (cond
      ((null seq) t)
      ((consp seq)
       (let ((cur seq))
         (tagbody
          lp
            (when (null cur) (return-from col::%every2 t))
            (unless (consp cur) (%type-error cur 'list))
            (unless (funcall f (car cur)) (return-from col::%every2 nil))
            (setq cur (cdr cur))
            (go lp))))
      ((simple-vector-p seq)
       (let ((n (%hdr-data seq)) (i 0))
         (declare (type fixnum n i))
         (tagbody
          vlp
            (when (>= i n) (return-from col::%every2 t))
            (unless (funcall f (svref seq i)) (return-from col::%every2 nil))
            (setq i (+ i 1))
            (go vlp))))
      ((vectorp seq)
       (let ((n (length seq)) (i 0))
         (declare (type fixnum n i))
         (tagbody
          glp
            (when (>= i n) (return-from col::%every2 t))
            (unless (funcall f (aref seq i)) (return-from col::%every2 nil))
            (setq i (+ i 1))
            (go glp))))
      (t (%type-error seq 'sequence)))))

(defun col::%some2 (pred seq)
  (declare (optimize (speed 3) (safety 0)))
  (let ((f (if (functionp pred) pred (%coerce-fn pred))))
    (cond
      ((null seq) nil)
      ((consp seq)
       (let ((cur seq))
         (tagbody
          lp
            (when (null cur) (return-from col::%some2 nil))
            (unless (consp cur) (%type-error cur 'list))
            (let ((v (funcall f (car cur))))
              (when v (return-from col::%some2 v)))
            (setq cur (cdr cur))
            (go lp))))
      ((simple-vector-p seq)
       (let ((n (%hdr-data seq)) (i 0))
         (declare (type fixnum n i))
         (tagbody
          vlp
            (when (>= i n) (return-from col::%some2 nil))
            (let ((v (funcall f (svref seq i))))
              (when v (return-from col::%some2 v)))
            (setq i (+ i 1))
            (go vlp))))
      ((vectorp seq)
       (let ((n (length seq)) (i 0))
         (declare (type fixnum n i))
         (tagbody
          glp
            (when (>= i n) (return-from col::%some2 nil))
            (let ((v (funcall f (aref seq i))))
              (when v (return-from col::%some2 v)))
            (setq i (+ i 1))
            (go glp))))
      (t (%type-error seq 'sequence)))))

(defun every (pred first-seq &rest more-seqs)
  (if (null more-seqs)
      (col::%every2 pred first-seq)
      (let* ((f (%coerce-fn pred))
             (seqs (cons first-seq more-seqs))
             (n (length first-seq)))
        (dolist (s more-seqs)
          (let ((ls (length s))) (when (< ls n) (setq n ls))))
        (dotimes (i n t)
          (unless (apply f (mapcar (lambda (s) (elt s i)) seqs))
            (return nil))))))

(defun some (pred first-seq &rest more-seqs)
  (if (null more-seqs)
      (col::%some2 pred first-seq)
      (let* ((f (%coerce-fn pred))
             (seqs (cons first-seq more-seqs))
             (n (length first-seq)))
        (dolist (s more-seqs)
          (let ((ls (length s))) (when (< ls n) (setq n ls))))
        (dotimes (i n nil)
          (let ((v (apply f (mapcar (lambda (s) (elt s i)) seqs))))
            (when v (return v)))))))

(defun notevery (pred first-seq &rest more-seqs)
  (not (apply #'every pred first-seq more-seqs)))

(defun notany (pred first-seq &rest more-seqs)
  (not (apply #'some pred first-seq more-seqs)))

;;; ============================================================================
;;; Search & Count: FIND, POSITION, COUNT, SEARCH, MISMATCH
;;; ============================================================================

(defun position-if (pred seq &key from-end (start 0) end key)
  (let* ((f (%coerce-fn pred))
         (e (or end (length seq))))
    (if from-end
        (do ((i (- e 1) (- i 1)))
            ((< i start) nil)
          (let ((x (elt seq i)))
            (when (funcall f (if key (funcall key x) x)) (return i))))
        (if (listp seq)
            (do ((cur (nthcdr start seq) (cdr cur))
                 (i start (+ i 1)))
                ((or (null cur) (>= i e)) nil)
              (unless (consp cur) (%type-error cur 'list))
              (when (funcall f (if key (funcall key (car cur)) (car cur)))
                (return i)))
            (do ((i start (+ i 1)))
                ((>= i e) nil)
              (let ((x (aref seq i)))
                (when (funcall f (if key (funcall key x) x)) (return i))))))))

(defun position-if-not (pred seq &key from-end (start 0) end key)
  (position-if (complement (%coerce-fn pred)) seq :from-end from-end :start start :end end :key key))

(defun col::%find-eq (item seq)
  (declare (optimize (speed 3) (safety 0)))
  (if (listp seq)
      (let ((cur seq))
        (tagbody
         lp
           (when (null cur) (return-from col::%find-eq nil))
           (unless (consp cur) (%type-error cur 'list))
           (let ((el (car cur)))
             (when (eq item el) (return-from col::%find-eq el)))
           (setq cur (cdr cur))
           (go lp)))
      (let ((n (length seq)) (i 0))
        (declare (type fixnum n i))
        (tagbody
         vlp
           (when (>= i n) (return-from col::%find-eq nil))
           (let ((el (aref seq i)))
             (when (eq item el) (return-from col::%find-eq el)))
           (setq i (+ i 1))
           (go vlp)))))

(defun col::%find-key-eq (item seq key)
  (declare (optimize (speed 3) (safety 0)))
  (let ((kf (%coerce-fn key)))
    (if (listp seq)
        (let ((cur seq))
          (tagbody
           lp
             (when (null cur) (return-from col::%find-key-eq nil))
             (unless (consp cur) (%type-error cur 'list))
             (let ((el (car cur)))
               (when (eq item (funcall kf el)) (return-from col::%find-key-eq el)))
             (setq cur (cdr cur))
             (go lp)))
        (let ((n (length seq)) (i 0))
          (declare (type fixnum n i))
          (tagbody
           vlp
             (when (>= i n) (return-from col::%find-key-eq nil))
             (let ((el (aref seq i)))
               (when (eq item (funcall kf el)) (return-from col::%find-key-eq el)))
             (setq i (+ i 1))
             (go vlp))))))

(defun col::%find-key-equal (item seq key)
  (declare (optimize (speed 3) (safety 0)))
  (let ((kf (%coerce-fn key)))
    (if (listp seq)
        (let ((cur seq))
          (tagbody
           lp
             (when (null cur) (return-from col::%find-key-equal nil))
             (unless (consp cur) (%type-error cur 'list))
             (let ((el (car cur)))
               (let ((k (funcall kf el)))
                 (when (or (eq item k) (equal item k))
                   (return-from col::%find-key-equal el))))
             (setq cur (cdr cur))
             (go lp)))
        (let ((n (length seq)) (i 0))
          (declare (type fixnum n i))
          (tagbody
           vlp
             (when (>= i n) (return-from col::%find-key-equal nil))
             (let ((el (aref seq i)))
               (let ((k (funcall kf el)))
                 (when (or (eq item k) (equal item k))
                   (return-from col::%find-key-equal el))))
             (setq i (+ i 1))
             (go vlp))))))

(defun col::%find-slot-eq (item seq slot-idx)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum slot-idx))
  (if (listp seq)
      (let ((cur seq))
        (tagbody
         lp
           (when (null cur) (return-from col::%find-slot-eq nil))
           (unless (consp cur) (%type-error cur 'list))
           (let ((el (car cur)))
             (when (eq item (%inst-ref el slot-idx))
               (return-from col::%find-slot-eq el)))
           (setq cur (cdr cur))
           (go lp)))
      (let ((n (length seq)) (i 0))
        (declare (type fixnum n i))
        (tagbody
         vlp
           (when (>= i n) (return-from col::%find-slot-eq nil))
           (let ((el (aref seq i)))
             (when (eq item (%inst-ref el slot-idx))
               (return-from col::%find-slot-eq el)))
           (setq i (+ i 1))
           (go vlp)))))

(defun col::%find-slot-equal (item seq slot-idx)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum slot-idx))
  (if (listp seq)
      (let ((cur seq))
        (tagbody
         lp
           (when (null cur) (return-from col::%find-slot-equal nil))
           (unless (consp cur) (%type-error cur 'list))
           (let* ((el (car cur))
                  (k (%inst-ref el slot-idx)))
             (when (or (eq item k) (equal item k))
               (return-from col::%find-slot-equal el)))
           (setq cur (cdr cur))
           (go lp)))
      (let ((n (length seq)) (i 0))
        (declare (type fixnum n i))
        (tagbody
         vlp
           (when (>= i n) (return-from col::%find-slot-equal nil))
           (let* ((el (aref seq i))
                  (k (%inst-ref el slot-idx)))
             (when (or (eq item k) (equal item k))
               (return-from col::%find-slot-equal el)))
           (setq i (+ i 1))
           (go vlp)))))

(defun position (item seq &key from-end test test-not (start 0) end key)
  (position-if (lambda (x) (%satisfies-test item x test test-not nil))
               seq :from-end from-end :start start :end end :key key))

(defun col::%find-if2 (pred seq)
  (declare (optimize (speed 3) (safety 0)))
  (let ((f (if (functionp pred) pred (%coerce-fn pred))))
    (cond
      ((null seq) nil)
      ((consp seq)
       (let ((cur seq))
         (tagbody
          lp
            (when (null cur) (return-from col::%find-if2 nil))
            (unless (consp cur) (%type-error cur 'list))
            (let ((el (car cur)))
              (when (funcall f el) (return-from col::%find-if2 el)))
            (setq cur (cdr cur))
            (go lp))))
      ((simple-vector-p seq)
       (let ((n (%hdr-data seq)) (i 0))
         (declare (type fixnum n i))
         (tagbody
          vlp
            (when (>= i n) (return-from col::%find-if2 nil))
            (let ((el (svref seq i)))
              (when (funcall f el) (return-from col::%find-if2 el)))
            (setq i (+ i 1))
            (go vlp))))
      (t
       (let ((n (length seq)) (i 0))
         (declare (type fixnum n i))
         (tagbody
          glp
            (when (>= i n) (return-from col::%find-if2 nil))
            (let ((el (aref seq i)))
              (when (funcall f el) (return-from col::%find-if2 el)))
            (setq i (+ i 1))
            (go glp)))))))

(defun find-if (pred seq &key from-end (start 0) end key)
  (if (and (null from-end) (= start 0) (null end) (null key))
      (col::%find-if2 pred seq)
      (let ((p (position-if pred seq :from-end from-end :start start :end end :key key)))
        (if p (elt seq p) nil))))

(defun find-if-not (pred seq &key from-end (start 0) end key)
  (let ((p (position-if-not pred seq :from-end from-end :start start :end end :key key)))
    (if p (elt seq p) nil)))

(defun find (item seq &key from-end test test-not (start 0) end key)
  (cond
    ((and (null from-end) (= start 0) (null end) (null test-not))
     (cond
       ((or (eq test #'eq) (eq test 'eq))
        (if key
            (col::%find-key-eq item seq key)
            (col::%find-eq item seq)))
       ((or (eq test #'equal) (eq test 'equal))
        (if key
            (col::%find-key-equal item seq key)
            (if (listp seq)
                (let ((cur seq))
                  (tagbody
                   lp
                     (when (null cur) (return-from find nil))
                     (let ((el (car cur)))
                       (when (or (eq item el) (equal item el))
                         (return-from find el)))
                     (setq cur (cdr cur))
                     (go lp)))
                (let ((n (length seq)))
                  (dotimes (i n nil)
                    (let ((el (aref seq i)))
                      (when (or (eq item el) (equal item el))
                        (return el))))))))
       (t
        (let ((p (position item seq :test test :key key)))
          (if p (elt seq p) nil)))))
    (t
     (let ((p (position item seq :from-end from-end :test test :test-not test-not
                        :start start :end end :key key)))
       (if p (elt seq p) nil)))))

(defun count-if (pred seq &key from-end (start 0) end key)
  (let* ((f (%coerce-fn pred))
         (e (or end (length seq)))
         (cnt 0))
    (if from-end
        (do ((i (- e 1) (- i 1)))
            ((< i start) cnt)
          (let ((x (elt seq i)))
            (when (funcall f (if key (funcall key x) x))
              (setq cnt (+ cnt 1)))))
        (do ((i start (+ i 1)))
            ((>= i e) cnt)
          (let ((x (elt seq i)))
            (when (funcall f (if key (funcall key x) x))
              (setq cnt (+ cnt 1))))))))

(defun count-if-not (pred seq &key from-end (start 0) end key)
  (count-if (complement (%coerce-fn pred)) seq :from-end from-end :start start :end end :key key))

(defun count (item seq &key from-end test test-not (start 0) end key)
  (count-if (lambda (x) (%satisfies-test item x test test-not nil))
            seq :from-end from-end :start start :end end :key key))

(defun mismatch (seq1 seq2 &key from-end test test-not key (start1 0) end1 (start2 0) end2)
  (let* ((e1 (or end1 (length seq1)))
         (e2 (or end2 (length seq2))))
    (if from-end
        (let ((i e1) (j e2))
          (tagbody
           lp
             (when (and (<= i start1) (<= j start2)) (return-from mismatch nil))
             (when (or (<= i start1) (<= j start2)) (return-from mismatch i))
             (let ((a (elt seq1 (- i 1)))
                   (b (elt seq2 (- j 1))))
               (when key (setq a (funcall key a) b (funcall key b)))
               (unless (cond (test (funcall test a b))
                             (test-not (not (funcall test-not a b)))
                             (t (eql a b)))
                 (return-from mismatch i)))
             (setq i (- i 1) j (- j 1))
             (go lp)))
        (let ((i start1) (j start2))
          (tagbody
           lp2
             (when (and (>= i e1) (>= j e2)) (return-from mismatch nil))
             (when (or (>= i e1) (>= j e2)) (return-from mismatch i))
             (let ((a (elt seq1 i))
                   (b (elt seq2 j)))
               (when key (setq a (funcall key a) b (funcall key b)))
               (unless (cond (test (funcall test a b))
                             (test-not (not (funcall test-not a b)))
                             (t (eql a b)))
                 (return-from mismatch i)))
             (setq i (+ i 1) j (+ j 1))
             (go lp2))))))

(defun search (seq1 seq2 &key from-end test test-not key (start1 0) end1 (start2 0) end2)
  (let* ((e1 (or end1 (length seq1)))
         (e2 (or end2 (length seq2)))
         (len1 (- e1 start1))
         (last-pos (- e2 len1)))
    (if (< last-pos start2)
        nil
        (if from-end
            (do ((pos last-pos (- pos 1)))
                ((< pos start2) nil)
              (when (null (mismatch seq1 seq2 :test test :test-not test-not :key key
                                    :start1 start1 :end1 e1 :start2 pos :end2 (+ pos len1)))
                (return pos)))
            (do ((pos start2 (+ pos 1)))
                ((> pos last-pos) nil)
              (when (null (mismatch seq1 seq2 :test test :test-not test-not :key key
                                    :start1 start1 :end1 e1 :start2 pos :end2 (+ pos len1)))
                (return pos)))))))

;;; ============================================================================
;;; Remove, Delete, Substitute, Remove-Duplicates
;;; ============================================================================

(defun col::%remove-if2 (pred seq)
  (declare (optimize (speed 3) (safety 0)))
  (let ((f (if (functionp pred) pred (%coerce-fn pred))))
    (cond
      ((null seq) nil)
      ((consp seq)
       (let ((kept nil) (cur seq))
         (tagbody
          lp
            (when (null cur) (return-from col::%remove-if2 (nreverse kept)))
            (unless (consp cur) (%type-error seq 'list))
            (let ((x (car cur)))
              (unless (funcall f x) (setq kept (cons x kept))))
            (setq cur (cdr cur))
            (go lp))))
      (t
       (let ((len (length seq)) (kept nil) (cnt 0) (i 0))
         (declare (type fixnum len cnt i))
         (tagbody
          vlp
            (when (>= i len) (go vdn))
            (let ((x (aref seq i)))
              (unless (funcall f x)
                (setq kept (cons x kept) cnt (+ cnt 1))))
            (setq i (+ i 1))
            (go vlp)
          vdn)
         (let ((res (make-array cnt :element-type (array-element-type seq)))
               (j (- cnt 1))
               (cur kept))
           (declare (type fixnum j))
           (tagbody
            flp
              (when (null cur) (return-from col::%remove-if2 res))
              (setf (aref res j) (car cur))
              (setq j (- j 1) cur (cdr cur))
              (go flp))))))))

(defun remove-if (pred seq &key from-end (start 0) end count key)
  (when (and (null from-end) (= start 0) (null end) (null count) (null key))
    (return-from remove-if (col::%remove-if2 pred seq)))
  (let* ((f (%coerce-fn pred))
         (len (length seq))
         (e (or end len))
         (rem-count (or count len)))
    (if from-end
        ;; Collect indices to remove from right to left
        (let ((skip nil) (removed 0))
          (do ((i (- e 1) (- i 1)))
              ((or (< i start) (>= removed rem-count)))
            (let ((x (elt seq i)))
              (when (funcall f (if key (funcall key x) x))
                (push i skip)
                (setq removed (+ removed 1)))))
          (let ((kept nil))
            (if (listp seq)
                (let ((cur seq) (i 0))
                  (tagbody
                   lp1
                     (when (null cur) (go dn1))
                     (unless (member i skip :test #'=)
                       (push (car cur) kept))
                     (setq cur (cdr cur) i (+ i 1))
                     (go lp1)
                   dn1)
                  (nreverse kept))
                (progn
                  (dotimes (i len)
                    (unless (member i skip :test #'=)
                      (push (aref seq i) kept)))
                  (let* ((res (make-array (length kept) :element-type (array-element-type seq)))
                         (j 0))
                    (dolist (x (nreverse kept) res)
                      (setf (aref res j) x)
                      (setq j (+ j 1))))))))
        (let ((kept nil) (removed 0))
          (if (listp seq)
              (let ((cur seq) (i 0))
                (tagbody
                 lp2
                   (when (null cur) (go dn2))
                   (let ((x (car cur)))
                     (if (and (>= i start) (< i e) (< removed rem-count)
                              (funcall f (if key (funcall key x) x)))
                         (setq removed (+ removed 1))
                         (push x kept)))
                   (setq cur (cdr cur) i (+ i 1))
                   (go lp2)
                 dn2)
                (nreverse kept))
              (progn
                (dotimes (i len)
                  (let ((x (aref seq i)))
                    (if (and (>= i start) (< i e) (< removed rem-count)
                             (funcall f (if key (funcall key x) x)))
                        (setq removed (+ removed 1))
                        (push x kept))))
                (let* ((res (make-array (length kept) :element-type (array-element-type seq)))
                       (j 0))
                  (dolist (x (nreverse kept) res)
                    (setf (aref res j) x)
                    (setq j (+ j 1))))))))))

(defun remove-if-not (pred seq &key from-end (start 0) end count key)
  (remove-if (complement (%coerce-fn pred)) seq :from-end from-end :start start :end end :count count :key key))

(defun remove (item seq &key from-end test test-not (start 0) end count key)
  (remove-if (lambda (x) (%satisfies-test item x test test-not nil))
             seq :from-end from-end :start start :end end :count count :key key))

(defun delete-if (pred seq &key from-end (start 0) end count key)
  (remove-if pred seq :from-end from-end :start start :end end :count count :key key))

(defun delete-if-not (pred seq &key from-end (start 0) end count key)
  (remove-if-not pred seq :from-end from-end :start start :end end :count count :key key))

(defun col::%delq-1 (item seq)
  (declare (optimize (speed 3) (safety 0)))
  (cond
    ((null seq) nil)
    ((consp seq)
     (if (eq (car seq) item)
         (cdr seq)
         (let ((prev seq)
               (cur (cdr seq)))
           (tagbody
            lp
              (when (null cur) (return-from col::%delq-1 seq))
              (unless (consp cur) (%type-error seq 'list))
              (when (eq (car cur) item)
                (rplacd prev (cdr cur))
                (return-from col::%delq-1 seq))
              (setq prev cur cur (cdr cur))
              (go lp)))))
    (t (delete item seq :test #'eq :count 1))))

(defun col::%deleql-1 (item seq)
  (declare (optimize (speed 3) (safety 0)))
  (cond
    ((null seq) nil)
    ((consp seq)
     (if (not (and (%otherp item)
                   (let ((w (%widetag-of item)))
                     (declare (type fixnum w))
                     (and (>= w 4) (<= w 7)))))
         (if (eq (car seq) item)
             (cdr seq)
             (let ((prev seq)
                   (cur (cdr seq)))
               (tagbody
                lp
                  (when (null cur) (return-from col::%deleql-1 seq))
                  (unless (consp cur) (%type-error seq 'list))
                  (when (eq (car cur) item)
                    (rplacd prev (cdr cur))
                    (return-from col::%deleql-1 seq))
                  (setq prev cur cur (cdr cur))
                  (go lp))))
         (if (eql (car seq) item)
             (cdr seq)
             (let ((prev seq)
                   (cur (cdr seq)))
               (tagbody
                lp2
                  (when (null cur) (return-from col::%deleql-1 seq))
                  (unless (consp cur) (%type-error seq 'list))
                  (when (eql (car cur) item)
                    (rplacd prev (cdr cur))
                    (return-from col::%deleql-1 seq))
                  (setq prev cur cur (cdr cur))
                  (go lp2))))))
    (t (delete item seq :count 1))))

(defun col::%delq (item seq)
  (declare (optimize (speed 3) (safety 0)))
  (cond
    ((null seq) nil)
    ((consp seq)
     (let ((head seq))
       (tagbody
        hd
          (when (null head) (return-from col::%delq nil))
          (unless (consp head) (%type-error seq 'list))
          (when (eq (car head) item)
            (setq head (cdr head))
            (go hd)))
       (let ((prev head)
             (cur (cdr head)))
         (tagbody
          lp
            (when (null cur) (return-from col::%delq head))
            (unless (consp cur) (%type-error seq 'list))
            (if (eq (car cur) item)
                (progn
                  (setq cur (cdr cur))
                  (rplacd prev cur))
                (setq prev cur cur (cdr cur)))
            (go lp)))))
    (t (delete item seq :test #'eq))))

(defun col::%deleql (item seq)
  (declare (optimize (speed 3) (safety 0)))
  (cond
    ((null seq) nil)
    ((consp seq)
     (if (not (and (%otherp item)
                   (let ((w (%widetag-of item)))
                     (declare (type fixnum w))
                     (and (>= w 4) (<= w 7)))))
         (col::%delq item seq)
         (let ((head seq))
           (tagbody
            hd
              (when (null head) (return-from col::%deleql nil))
              (unless (consp head) (%type-error seq 'list))
              (when (eql (car head) item)
                (setq head (cdr head))
                (go hd)))
           (let ((prev head)
                 (cur (cdr head)))
             (tagbody
              lp
                (when (null cur) (return-from col::%deleql head))
                (unless (consp cur) (%type-error seq 'list))
                (if (eql (car cur) item)
                    (progn
                      (setq cur (cdr cur))
                      (rplacd prev cur))
                    (setq prev cur cur (cdr cur)))
                (go lp))))))
    (t (delete item seq))))

(defun delete (item seq &key from-end test test-not (start 0) end count key)
  (when (and (listp seq) (null from-end) (null test-not) (null key)
             (eql start 0) (null end))
    (cond
      ((and (null test) (null count)) (return-from delete (col::%deleql item seq)))
      ((and (null test) (eql count 1)) (return-from delete (col::%deleql-1 item seq)))
      ((and (or (eq test 'eq) (eq test #'eq)) (null count))
       (return-from delete (col::%delq item seq)))
      ((and (or (eq test 'eq) (eq test #'eq)) (eql count 1))
       (return-from delete (col::%delq-1 item seq)))))
  (remove item seq :from-end from-end :test test :test-not test-not :start start :end end :count count :key key))

(defun nsubstitute-if (new pred seq &key from-end (start 0) end count key)
  (let* ((f (%coerce-fn pred))
         (e (or end (length seq)))
         (limit (or count (length seq)))
         (cnt 0))
    (if from-end
        (do ((i (- e 1) (- i 1)))
            ((or (< i start) (>= cnt limit)) seq)
          (let ((x (elt seq i)))
            (when (funcall f (if key (funcall key x) x))
              (setf (elt seq i) new)
              (setq cnt (+ cnt 1)))))
        (do ((i start (+ i 1)))
            ((or (>= i e) (>= cnt limit)) seq)
          (let ((x (elt seq i)))
            (when (funcall f (if key (funcall key x) x))
              (setf (elt seq i) new)
              (setq cnt (+ cnt 1))))))))

(defun nsubstitute-if-not (new pred seq &key from-end (start 0) end count key)
  (nsubstitute-if new (complement (%coerce-fn pred)) seq :from-end from-end :start start :end end :count count :key key))

(defun nsubstitute (new old seq &key from-end test test-not (start 0) end count key)
  (nsubstitute-if new (lambda (x) (%satisfies-test old x test test-not nil))
                  seq :from-end from-end :start start :end end :count count :key key))

(defun substitute-if (new pred seq &key from-end (start 0) end count key)
  (nsubstitute-if new pred (copy-seq seq) :from-end from-end :start start :end end :count count :key key))

(defun substitute-if-not (new pred seq &key from-end (start 0) end count key)
  (nsubstitute-if-not new pred (copy-seq seq) :from-end from-end :start start :end end :count count :key key))

(defun substitute (new old seq &key from-end test test-not (start 0) end count key)
  (nsubstitute new old (copy-seq seq) :from-end from-end :test test :test-not test-not :start start :end end :count count :key key))

(defun remove-duplicates (seq &key from-end test test-not (start 0) end key)
  (let* ((len (length seq))
         (e (or end len))
         (kept nil))
    (dotimes (i len)
      (let ((x (elt seq i)))
        (if (or (< i start) (>= i e))
            (push x kept)
            (let ((kx (if key (funcall key x) x))
                  (dup nil))
              (if from-end
                  ;; Keep first occurrence: check if already in [start, i)
                  (do ((j start (+ j 1)))
                      ((or (>= j i) dup))
                    (when (%satisfies-test kx (elt seq j) test test-not key)
                      (setq dup t)))
                  ;; Default ANSI: keep LAST occurrence: check if appears in (i, e)
                  (do ((j (+ i 1) (+ j 1)))
                      ((or (>= j e) dup))
                    (when (%satisfies-test kx (elt seq j) test test-not key)
                      (setq dup t))))
              (unless dup (push x kept))))))
    (if (listp seq)
        (nreverse kept)
        (let* ((res (make-array (length kept) :element-type (array-element-type seq)))
               (j 0))
          (dolist (x (nreverse kept) res)
            (setf (aref res j) x)
            (setq j (+ j 1)))))))

(defun delete-duplicates (seq &key from-end test test-not (start 0) end key)
  (remove-duplicates seq :from-end from-end :test test :test-not test-not :start start :end end :key key))

;;; ============================================================================
;;; Sorting & Merging: Fast Stable Merge Sort (Lists & Vectors)
;;; ============================================================================

(defun %list-merge (a b pred key)
  (let ((head (cons nil nil)))
    (let ((tail head))
      (tagbody
       lp
         (when (null a) (rplacd tail b) (return-from %list-merge (cdr head)))
         (when (null b) (rplacd tail a) (return-from %list-merge (cdr head)))
         (let ((ka (if key (funcall key (car a)) (car a)))
               (kb (if key (funcall key (car b)) (car b))))
           ;; Stable: take from b only if b < a!
           (if (funcall pred kb ka)
               (progn (rplacd tail b) (setq tail b b (cdr b)))
               (progn (rplacd tail a) (setq tail a a (cdr a)))))
         (go lp)))))

(defun %list-mergesort (lst len pred key)
  (declare (type fixnum len))
  (if (<= len 1)
      lst
      (let* ((half (%fixnum-ash len -1))
             (mid (nthcdr (- half 1) lst))
             (right (cdr mid)))
        (rplacd mid nil)
        (%list-merge (%list-mergesort lst half pred key)
                     (%list-mergesort right (- len half) pred key)
                     pred key))))

(defun %vec-mergesort (vec buf lo hi pred key)
  (declare (type fixnum lo hi))
  (when (> (- hi lo) 1)
    (let ((mid (%fixnum-ash (+ lo hi) -1)))
      (%vec-mergesort vec buf lo mid pred key)
      (%vec-mergesort vec buf mid hi pred key)
      (let ((i lo) (j mid) (k lo))
        (declare (type fixnum i j k))
        (tagbody
         lp
           (when (and (< i mid) (< j hi))
             (let* ((a (aref vec i))
                    (b (aref vec j))
                    (ka (if key (funcall key a) a))
                    (kb (if key (funcall key b) b)))
               (if (funcall pred kb ka)
                   (progn (%svset buf k b) (setq j (+ j 1)))
                   (progn (%svset buf k a) (setq i (+ i 1)))))
             (setq k (+ k 1))
             (go lp))
         r1
           (when (< i mid)
             (%svset buf k (aref vec i))
             (setq i (+ i 1) k (+ k 1))
             (go r1))
         r2
           (when (< j hi)
             (%svset buf k (aref vec j))
             (setq j (+ j 1) k (+ k 1))
             (go r2)))
        (do ((p lo (+ p 1)))
            ((>= p hi))
          (setf (aref vec p) (svref buf p))))))
  vec)

(defun %list-merge-slot-lt (a b slot-idx)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum slot-idx))
  (let* ((head (cons nil nil))
         (tail head))
    (tagbody
     lp
       (when (null a) (rplacd tail b) (return-from %list-merge-slot-lt (cdr head)))
       (when (null b) (rplacd tail a) (return-from %list-merge-slot-lt (cdr head)))
       (if (< (%inst-ref (car b) slot-idx) (%inst-ref (car a) slot-idx))
           (progn (rplacd tail b) (setq tail b b (cdr b)))
           (progn (rplacd tail a) (setq tail a a (cdr a))))
       (go lp))))

(defun %list-mergesort-slot-lt (lst len slot-idx)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum len slot-idx))
  (if (<= len 1)
      lst
      (let* ((half (%fixnum-ash len -1))
             (mid (nthcdr (- half 1) lst))
             (right (cdr mid)))
        (rplacd mid nil)
        (%list-merge-slot-lt (%list-mergesort-slot-lt lst half slot-idx)
                             (%list-mergesort-slot-lt right (- len half) slot-idx)
                             slot-idx))))

(defun %vec-mergesort-slot-lt (vec buf lo hi slot-idx)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum lo hi slot-idx))
  (when (> (- hi lo) 1)
    (let ((mid (%fixnum-ash (+ lo hi) -1)))
      (declare (type fixnum mid))
      (%vec-mergesort-slot-lt vec buf lo mid slot-idx)
      (%vec-mergesort-slot-lt vec buf mid hi slot-idx)
      (let ((i lo) (j mid) (k lo))
        (declare (type fixnum i j k))
        (tagbody
         lp
           (when (and (< i mid) (< j hi))
             (let ((a (aref vec i))
                   (b (aref vec j)))
               (if (< (%inst-ref b slot-idx) (%inst-ref a slot-idx))
                   (progn (%svset buf k b) (setq j (+ j 1)))
                   (progn (%svset buf k a) (setq i (+ i 1)))))
             (setq k (+ k 1))
             (go lp))
         r1
           (when (< i mid)
             (%svset buf k (aref vec i))
             (setq i (+ i 1) k (+ k 1))
             (go r1))
         r2
           (when (< j hi)
             (%svset buf k (aref vec j))
             (setq j (+ j 1) k (+ k 1))
             (go r2)))
        (let ((p lo))
          (declare (type fixnum p))
          (tagbody
           cp
             (when (>= p hi) (go cd))
             (setf (aref vec p) (svref buf p))
             (setq p (+ p 1))
             (go cp)
           cd)))))
  vec)

(defun col::%sort-slot-lt (seq slot-idx)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum slot-idx))
  (cond
    ((null seq) nil)
    ((consp seq) (%list-mergesort-slot-lt seq (length seq) slot-idx))
    ((vectorp seq)
     (let* ((n (length seq))
            (buf (%alloc-vec 8 n 8)))
       (declare (type fixnum n))
       (%vec-mergesort-slot-lt seq buf 0 n slot-idx)))
    (t (error "SORT: ~S is not a sequence" seq))))

(defun col::%sort2 (seq pred)
  (let ((f (%coerce-fn pred)))
    (cond
      ((null seq) nil)
      ((consp seq) (%list-mergesort seq (length seq) f nil))
      ((vectorp seq)
       (let* ((n (length seq))
              (buf (%alloc-vec 8 n 8)))
         (%vec-mergesort seq buf 0 n f nil)))
      (t (%type-error seq 'sequence)))))

(defun stable-sort (seq pred &key key)
  (if (null key)
      (col::%sort2 seq pred)
      (let ((f (%coerce-fn pred))
            (kf (%coerce-fn key)))
        (cond
          ((null seq) nil)
          ((consp seq) (%list-mergesort seq (length seq) f kf))
          ((vectorp seq)
           (let* ((n (length seq))
                  (buf (%alloc-vec 8 n 8)))
             (%vec-mergesort seq buf 0 n f kf)))
          (t (%type-error seq 'sequence))))))

(defun sort (seq pred &key key)
  (if (null key)
      (col::%sort2 seq pred)
      (stable-sort seq pred :key key)))

(defun merge (result-type seq1 seq2 pred &key key)
  (let* ((f (%coerce-fn pred))
         (kf (when key (%coerce-fn key)))
         (n1 (length seq1))
         (n2 (length seq2))
         (res (make-sequence result-type (+ n1 n2)))
         (i 0) (j 0) (k 0))
    (tagbody
     lp
       (when (and (< i n1) (< j n2))
         (let* ((a (elt seq1 i))
                (b (elt seq2 j))
                (ka (if kf (funcall kf a) a))
                (kb (if kf (funcall kf b) b)))
           (if (funcall f kb ka)
               (progn (setf (elt res k) b) (setq j (+ j 1)))
               (progn (setf (elt res k) a) (setq i (+ i 1)))))
         (setq k (+ k 1))
         (go lp))
     r1
       (when (< i n1)
         (setf (elt res k) (elt seq1 i))
         (setq i (+ i 1) k (+ k 1))
         (go r1))
     r2
       (when (< j n2)
         (setf (elt res k) (elt seq2 j))
         (setq j (+ j 1) k (+ k 1))
         (go r2)))
    res))
