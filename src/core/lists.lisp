;;;; Come On Lisp — Complete ANSI List, Cons, Tree, Alist, Set & Mapping Library

(in-package #:cl-user)

;;; ============================================================================
;;; C...R Accessors & Setters
;;; ============================================================================

(defun caar (x) (car (car x)))
(defun cadr (x) (car (cdr x)))
(defun cdar (x) (cdr (car x)))
(defun cddr (x) (cdr (cdr x)))

(defun caaar (x) (car (car (car x))))
(defun caadr (x) (car (car (cdr x))))
(defun cadar (x) (car (cdr (car x))))
(defun caddr (x) (car (cdr (cdr x))))
(defun cdaar (x) (cdr (car (car x))))
(defun cdadr (x) (cdr (car (cdr x))))
(defun cddar (x) (cdr (cdr (car x))))
(defun cdddr (x) (cdr (cdr (cdr x))))

(defun caaaar (x) (car (caaar x)))
(defun caaadr (x) (car (caadr x)))
(defun caadar (x) (car (cadar x)))
(defun caaddr (x) (car (caddr x)))
(defun cadaar (x) (car (cdaar x)))
(defun cadadr (x) (car (cdadr x)))
(defun caddar (x) (car (cddar x)))
(defun cadddr (x) (car (cdddr x)))
(defun cdaaar (x) (cdr (caaar x)))
(defun cdaadr (x) (cdr (caadr x)))
(defun cdadar (x) (cdr (cadar x)))
(defun cdaddr (x) (cdr (caddr x)))
(defun cddaar (x) (cdr (cdaar x)))
(defun cddadr (x) (cdr (cdadr x)))
(defun cdddar (x) (cdr (cddar x)))
(defun cddddr (x) (cdr (cdddr x)))

(defun (setf caar) (v x) (rplaca (car x) v) v)
(defun (setf cadr) (v x) (rplaca (cdr x) v) v)
(defun (setf cdar) (v x) (rplacd (car x) v) v)
(defun (setf cddr) (v x) (rplacd (cdr x) v) v)
(defun (setf caaar) (v x) (rplaca (caar x) v) v)
(defun (setf caadr) (v x) (rplaca (cadr x) v) v)
(defun (setf cadar) (v x) (rplaca (cdar x) v) v)
(defun (setf caddr) (v x) (rplaca (cddr x) v) v)
(defun (setf cdaar) (v x) (rplacd (caar x) v) v)
(defun (setf cdadr) (v x) (rplacd (cadr x) v) v)
(defun (setf cddar) (v x) (rplacd (cdar x) v) v)
(defun (setf cdddr) (v x) (rplacd (cddr x) v) v)
(defun (setf caaaar) (v x) (rplaca (caaar x) v) v)
(defun (setf caaadr) (v x) (rplaca (caadr x) v) v)
(defun (setf caadar) (v x) (rplaca (cadar x) v) v)
(defun (setf caaddr) (v x) (rplaca (caddr x) v) v)
(defun (setf cadaar) (v x) (rplaca (cdaar x) v) v)
(defun (setf cadadr) (v x) (rplaca (cdadr x) v) v)
(defun (setf caddar) (v x) (rplaca (cddar x) v) v)
(defun (setf cadddr) (v x) (rplaca (cdddr x) v) v)
(defun (setf cdaaar) (v x) (rplacd (caaar x) v) v)
(defun (setf cdaadr) (v x) (rplacd (caadr x) v) v)
(defun (setf cdadar) (v x) (rplacd (cadar x) v) v)
(defun (setf cdaddr) (v x) (rplacd (caddr x) v) v)
(defun (setf cddaar) (v x) (rplacd (cdaar x) v) v)
(defun (setf cddadr) (v x) (rplacd (cdadr x) v) v)
(defun (setf cdddar) (v x) (rplacd (cddar x) v) v)
(defun (setf cddddr) (v x) (rplacd (cdddr x) v) v)

(defun first (x) (car x))
(defun second (x) (cadr x))
(defun third (x) (caddr x))
(defun fourth (x) (cadddr x))
(defun fifth (x) (car (cddddr x)))
(defun sixth (x) (cadr (cddddr x)))
(defun seventh (x) (caddr (cddddr x)))
(defun eighth (x) (cadddr (cddddr x)))
(defun ninth (x) (car (cddddr (cddddr x))))
(defun tenth (x) (cadr (cddddr (cddddr x))))
(defun rest (x) (cdr x))

(defun (setf first) (v x) (rplaca x v) v)
(defun (setf second) (v x) (rplaca (cdr x) v) v)
(defun (setf third) (v x) (rplaca (cddr x) v) v)
(defun (setf fourth) (v x) (rplaca (cdddr x) v) v)
(defun (setf fifth) (v x) (rplaca (cddddr x) v) v)
(defun (setf sixth) (v x) (rplaca (cdr (cddddr x)) v) v)
(defun (setf seventh) (v x) (rplaca (cddr (cddddr x)) v) v)
(defun (setf eighth) (v x) (rplaca (cdddr (cddddr x)) v) v)
(defun (setf ninth) (v x) (rplaca (cddddr (cddddr x)) v) v)
(defun (setf tenth) (v x) (rplaca (cdr (cddddr (cddddr x))) v) v)
(defun (setf rest) (v x) (rplacd x v) v)

;;; ============================================================================
;;; List Construction, Copying & Indexing
;;; ============================================================================

(defun endp (x)
  (cond
    ((null x) t)
    ((consp x) nil)
    (t (%type-error x 'list))))

(defun list* (arg &rest others)
  (if (null others)
      arg
      (let* ((head (cons arg nil))
             (tail head)
             (cur others))
        (tagbody
         lp
           (when (null (cdr cur))
             (rplacd tail (car cur))
             (return-from list* head))
           (let ((nc (cons (car cur) nil)))
             (rplacd tail nc)
             (setq tail nc)
             (setq cur (cdr cur)))
           (go lp)))))

(defun make-list (size &key initial-element)
  (unless (and (integerp size) (>= size 0))
    (%type-error size '(integer 0)))
  (locally
      (declare (optimize (speed 3) (safety 0))
               (type fixnum size))
    (let ((res nil)
          (i 0))
      (declare (type fixnum i))
      (tagbody
       lp
         (when (>= i size) (return-from make-list res))
         (setq res (cons initial-element res))
         (setq i (+ i 1))
         (go lp)))))

(defun copy-list (list)
  (if (not (consp list))
      list
      (let* ((head (cons (car list) nil))
             (tail head)
             (cur (cdr list)))
        (tagbody
         lp
           (when (not (consp cur))
             (rplacd tail cur)
             (return-from copy-list head))
           (let ((nc (cons (car cur) nil)))
             (rplacd tail nc)
             (setq tail nc)
             (setq cur (cdr cur)))
           (go lp)))))

(defun copy-tree (tree)
  (if (consp tree)
      (cons (copy-tree (car tree)) (copy-tree (cdr tree)))
      tree))

(defun copy-alist (alist)
  (if (null alist)
      nil
      (let ((head (cons nil nil)))
        (let ((tail head))
          (dolist (pair alist (cdr head))
            (let ((nc (cons (if (consp pair) (cons (car pair) (cdr pair)) pair) nil)))
              (rplacd tail nc)
              (setq tail nc)))))))

(defun %list-length-or-dotted (list)
  ;; Floyd's tortoise-and-hare cycle detection (returns NIL for circular lists)
  (let ((n 0)
        (fast list)
        (slow list))
    (declare (type fixnum n))
    (tagbody
     lp
       (when (null fast) (return-from %list-length-or-dotted n))
       (when (not (consp fast)) (return-from %list-length-or-dotted :dotted))
       (setq fast (cdr fast))
       (when (null fast) (return-from %list-length-or-dotted (+ n 1)))
       (when (not (consp fast)) (return-from %list-length-or-dotted :dotted))
       (setq fast (cdr fast))
       (setq slow (cdr slow))
       (when (eq fast slow) (return-from %list-length-or-dotted nil))
       (setq n (+ n 2))
       (go lp))))

(defun %proper-or-circular-list-p (list)
  (not (eq (%list-length-or-dotted list) :dotted)))

(defun list-length (list)
  (let ((length (%list-length-or-dotted list)))
    (if (eq length :dotted)
        (%type-error list '(satisfies %proper-or-circular-list-p))
        length)))

(defun nthcdr (n list)
  (if (and (%fixnump n) (>= (the fixnum n) 0))
      (locally
          (declare (optimize (speed 3) (safety 0))
                   (type fixnum n))
        (let ((cur list)
              (i n))
          (declare (type fixnum i))
          (tagbody
           lp
             (when (or (<= i 0) (null cur)) (return-from nthcdr cur))
             (unless (consp cur) (%type-error cur 'list))
             (when (>= i 8)
               (let ((next (%strided-list-tail cur)))
                 (when next
                   (setq cur next i (- i 8))
                   (go lp))))
             (setq cur (cdr cur))
             (setq i (- i 1))
             (go lp))))
      (progn
        (unless (and (integerp n) (>= n 0)) (%type-error n '(integer 0)))
        (do ((cur list) (slow list) (i 0 (1+ i))) ((or (null cur) (= i n)) cur)
          (unless (consp cur) (%type-error cur 'list))
          (setq cur (cdr cur))
          (when (oddp i)
            (setq slow (cdr slow))
            (when (and cur (eq cur slow))
              (let ((period (do ((p (cdr cur) (cdr p)) (k 1 (1+ k))) ((eq p cur) k))))
                (return (nthcdr (mod (- n i 1) period) cur)))))))))

(defun nth (n list)
  (car (nthcdr n list)))

(setf (compiler-macro-function 'nth)
      (lambda (form env)
        (declare (ignore env))
        (if (= (length form) 3) `(car (nthcdr ,@(cdr form))) form)))

(defun (setf nth) (val n list)
  (let ((cell (nthcdr n list)))
    (rplaca cell val)
    val))

(defun last (list &optional (n 1))
  (unless (listp list) (%type-error list 'list))
  (unless (and (integerp n) (>= n 0)) (%type-error n '(integer 0)))
  (cond
    ((eql n 1)
     (locally
         (declare (optimize (speed 3) (safety 0)))
       (let ((cur list))
         (macrolet ((step-tail ()
                      `(let ((next (cdr cur)))
                         (when (atom next) (return-from last cur))
                         (setq cur next))))
           (tagbody lp (step-tail) (step-tail) (step-tail) (step-tail) (go lp))))))
    ((= n 0)
     (let ((cur list))
       (tagbody lp (when (not (consp cur)) (return-from last cur))
                (setq cur (cdr cur)) (go lp))))
    ((not (fixnump n))
     list)
    (t
     (locally
         (declare (type fixnum n))
       (let ((lead list)
             (lag list)
             (i 0))
         (declare (type fixnum i))
         (tagbody
          lp1
            (when (or (>= i n) (not (consp lead))) (go lp2))
            (setq lead (cdr lead))
            (setq i (+ i 1))
            (go lp1)
          lp2
            (when (not (consp lead)) (return-from last lag))
            (setq lead (cdr lead))
            (setq lag (cdr lag))
            (go lp2)))))))

(defun %list-spine-length (list)
  "Return the number of conses, the terminal atom, and the final cons."
  (declare (optimize (speed 3) (safety 0)))
  (let ((fast list) (slow list) (len 0))
    (declare (type fixnum len))
    (unless (consp fast) (return-from %list-spine-length (values 0 fast nil)))
    (tagbody
     scan
       (let ((tail (%strided-list-tail fast)))
         (if tail
             (setq fast tail)
             (macrolet ((scan-eight ()
                          `(progn
                             ,@(loop for offset below 8 collect
                                     `(let ((next (cdr fast)))
                                        (unless (consp next)
                                          (return-from %list-spine-length (values (+ len ,(1+ offset)) next fast)))
                                        (setq fast next))))))
               (scan-eight))))
       (setq slow (cdr slow) len (+ len 8))
       (when (eq fast slow) (%type-error list 'list))
       (go scan))))

(defun butlast (list &optional (n 1))
  (unless (listp list) (%type-error list 'list))
  (unless (and (integerp n) (>= n 0)) (%type-error n '(integer 0)))
  (let ((keep (- (%list-spine-length list) n)))
    (cond
      ((zerop n) (copy-list list))
      ((<= keep 0) nil)
      (t
       (let ((head (cons nil nil))
             (cur list))
         (let ((tail head))
           (dotimes (i keep (cdr head))
             (let ((cell (cons (car cur) nil)))
               (rplacd tail cell)
               (setq tail cell cur (cdr cur))))))))))

(defun nbutlast (list &optional (n 1))
  (unless (listp list) (%type-error list 'list))
  (unless (and (integerp n) (>= n 0)) (%type-error n '(integer 0)))
  (let ((keep (- (%list-spine-length list) n)))
    (cond
      ((zerop n) list)
      ((<= keep 0) nil)
      (t
       (rplacd (nthcdr (- keep 1) list) nil)
       list))))

(defun ldiff (list object)
  (locally
      (declare (optimize (speed 3) (safety 0)))
    (unless (listp list) (%type-error list 'list))
    (when (or (null list) (eq list object)) (return-from ldiff nil))
    (let* ((head (cons (%car list) nil))
           (tail head)
           (cur (%cdr list)))
      (do () (nil)
        (when (eq cur object) (return-from ldiff head))
        (unless (consp cur)
          (unless (eql cur object) (rplacd tail cur))
          (return-from ldiff head))
        (let ((cell (cons (%car cur) nil)))
          (rplacd tail cell)
          (setq tail cell cur (%cdr cur)))))))

(defun tailp (object list)
  (locally
    (declare (optimize (speed 3) (safety 0)))
    (unless (listp list) (%type-error list 'list))
    (let ((cur list) (anchor list) (budget 1) (stride 1))
      (declare (fixnum budget stride))
      (do () (nil)
        (macrolet ((scan ()
                     `(progn
                        (when (eq cur object) (return-from tailp t))
                        (unless (consp cur) (return-from tailp (eql cur object)))
                        (setq cur (%cdr cur)))))
          (scan) (scan) (scan) (scan))
        (when (eq cur anchor) (return-from tailp nil))
        (when (zerop (decf budget))
          (setq anchor cur stride (+ stride stride) budget stride))))))

;;; ============================================================================
;;; Concatenation & Reversal
;;; ============================================================================

(defun %append2 (a b)
  (if (null a)
      b
      (let* ((head (cons (car a) nil))
             (tail head)
             (cur (cdr a)))
        (tagbody
         lp
           (when (null cur)
             (rplacd tail b)
             (return-from %append2 head))
           (let ((nc (cons (car cur) nil)))
             (rplacd tail nc)
             (setq tail nc)
             (setq cur (cdr cur)))
           (go lp)))))

(defun %append-many (lists)
  (let ((head (cons nil nil)))
    (let ((tail head)
          (ls lists))
      (tagbody
       outer
         (when (null (cdr ls))
           (rplacd tail (car ls))
           (return-from %append-many (cdr head)))
         (let ((cur (car ls)))
           (tagbody
            inner
              (when (null cur) (go next))
              (let ((nc (cons (car cur) nil)))
                (rplacd tail nc)
                (setq tail nc)
                (setq cur (cdr cur)))
              (go inner)))
       next
         (setq ls (cdr ls))
         (go outer)))))

(defun append (&optional a (b nil supplied-p) &rest more)
  (cond (more (%append-many (cons a (cons b more))))
        (supplied-p (%append2 a b))
        (t a)))

(defun nconc (&optional a (b nil supplied-p) &rest more)
  (cond (more (%nconc-list (cons a (cons b more))))
        ((not supplied-p) a)
        ((null a) b)
        (t (rplacd (last a) b) a)))

(defun %nconc-list (lists)
  (let ((head nil)
        (tail nil)
        (ls lists))
    (tagbody
     lp
       (when (null ls) (return-from %nconc-list head))
       (let ((cur (car ls)))
         (if (null (cdr ls))
             (if tail
                 (progn (rplacd tail cur) (return-from %nconc-list head))
                 (return-from %nconc-list cur))
             (when cur
               (if tail
                   (rplacd tail cur)
                   (setq head cur))
               (setq tail (last cur)))))
       (setq ls (cdr ls))
       (go lp))))

(defun revappend (list tail)
  (let ((res tail)
        (cur list))
    (tagbody
     lp
       (when (null cur) (return-from revappend res))
       (setq res (cons (car cur) res))
       (setq cur (cdr cur))
       (go lp))))

(defun nreconc (list tail)
  (declare (optimize (speed 3) (safety 1)))
  (let ((cur list) (res tail))
    (macrolet ((reverse-cell ()
                 '(progn
                    (unless (consp cur)
                      (when cur (%type-error cur 'list))
                      (return-from nreconc res))
                    (let ((next (cdr cur)))
                      (rplacd cur res)
                      (setq res cur cur next)))))
      (tagbody
       lp
         (reverse-cell) (reverse-cell) (reverse-cell) (reverse-cell)
         (go lp)))))

;;; ============================================================================
;;; Search, Membership, Association Lists, Trees & Sets
;;; ============================================================================

(defun %satisfies-test (item elem test test-not key)
  (let ((k (if key (funcall key elem) elem)))
    (cond
      (test (funcall test item k))
      (test-not (not (funcall test-not item k)))
      (t (eql item k)))))

(defun col::%memq (item list)
  (declare (optimize (speed 3) (safety 0)))
  (let ((cur list))
    (macrolet ((scan-cell ()
                 '(progn
                    (unless (consp cur)
                      (when cur (%type-error cur 'list))
                      (return-from col::%memq nil))
                    (when (eq item (car cur)) (return-from col::%memq cur))
                    (setq cur (cdr cur)))))
      (tagbody
       lp
         (scan-cell) (scan-cell) (scan-cell) (scan-cell)
         (go lp)))))

(defun %memq (item list)
  (col::%memq item list))

(defun col::%memeql (item list)
  (declare (optimize (speed 3) (safety 0)))
  (unless (and (%otherp item)
               (let ((w (%widetag-of item)))
                 (declare (type fixnum w))
                 (and (>= w 4) (<= w 7))))
    (return-from col::%memeql (col::%memq item list)))
  (let ((cur list))
    (tagbody
     lp
       (when (null cur) (return-from col::%memeql nil))
       (unless (consp cur) (%type-error cur 'list))
       (when (eql item (car cur)) (return-from col::%memeql cur))
       (setq cur (cdr cur))
       (go lp))))

(defun %memeql (item list)
  (col::%memeql item list))

(defun member (item list &key key test test-not)
  ;; Fast paths when no key/test-not!
  (cond
    ((and (null key) (null test) (null test-not))
     (col::%memeql item list))
    ((and (null key) (null test-not) (or (eq test #'eq) (eq test 'eq)))
     (col::%memq item list))
    ((and (null key) (null test-not) (or (eq test #'equal) (eq test 'equal)))
     (let ((wt (if (%otherp item) (%widetag-of item) 0)))
       (do ((cur list (cdr cur))) ((null cur) nil)
         (let ((value (car cur)))
           (when (or (eq item value)
                     (if (and (or (= wt 9) (= wt 10)) (%otherp value)
                              (= wt (%widetag-of value)))
                         (%simple-string-data-equal item value wt)
                         (equal item value)))
             (return cur))))))
    (t
     (let ((cur list))
       (tagbody
        lp2
          (when (null cur) (return-from member nil))
          (when (%satisfies-test item (car cur) test test-not key)
            (return-from member cur))
          (setq cur (cdr cur))
          (go lp2))))))

(defun member-if (pred list &key key)
  (let ((cur list))
    (tagbody
     lp
       (when (null cur) (return-from member-if nil))
       (when (funcall pred (if key (funcall key (car cur)) (car cur)))
         (return-from member-if cur))
       (setq cur (cdr cur))
       (go lp))))

(defun member-if-not (pred list &key key)
  (let ((cur list))
    (tagbody
     lp
       (when (null cur) (return-from member-if-not nil))
       (when (not (funcall pred (if key (funcall key (car cur)) (car cur))))
         (return-from member-if-not cur))
       (setq cur (cdr cur))
       (go lp))))

(defun acons (key datum alist)
  (cons (cons key datum) alist))

(defun pairlis (keys data &optional alist)
  (let ((res alist)
        (ks keys)
        (ds data))
    (tagbody
     lp
       (when (null ks) (return-from pairlis res))
       (setq res (cons (cons (car ks) (car ds)) res))
       (setq ks (cdr ks))
       (setq ds (cdr ds))
       (go lp))))

(defun col::%assq (item alist)
  (declare (optimize (speed 3) (safety 0)))
  (let ((cur alist))
    (tagbody
     lp
       (when (null cur) (return-from col::%assq nil))
       (unless (consp cur) (%type-error cur 'list))
       (let ((pair (car cur)))
         (when pair
           (unless (consp pair) (%type-error pair 'list))
           (when (eq item (car pair))
             (return-from col::%assq pair))))
       (setq cur (cdr cur))
       (go lp))))

(defun %assq (item alist)
  (col::%assq item alist))

(defun col::%asseql (item alist)
  (declare (optimize (speed 3) (safety 0)))
  (unless (and (%otherp item)
               (let ((w (%widetag-of item)))
                 (declare (type fixnum w))
                 (and (>= w 4) (<= w 7))))
    (return-from col::%asseql (col::%assq item alist)))
  (let ((cur alist))
    (tagbody
     lp
       (when (null cur) (return-from col::%asseql nil))
       (unless (consp cur) (%type-error cur 'list))
       (let ((pair (car cur)))
         (when pair
           (unless (consp pair) (%type-error pair 'list))
           (when (eql item (car pair))
             (return-from col::%asseql pair))))
       (setq cur (cdr cur))
       (go lp))))

(defun %asseql (item alist)
  (col::%asseql item alist))

(defun assoc (item alist &key key test test-not)
  (when (and (null test-not) (fixnump item)
             (or (null key) (eq key #'identity) (eq key 'identity))
             (or (eq test #'=) (eq test '=)))
    (let ((result (%rt-call 156 item alist)))
      (unless (eql result 0) (return-from assoc result)))
    (locally
        (declare (optimize (speed 3) (safety 0)))
      (do ((cur alist (cdr cur))) ((null cur) (return-from assoc nil))
        (unless (consp cur) (%type-error cur 'list))
        (let ((pair (car cur)))
          (when pair
            (unless (consp pair) (%type-error pair 'list))
            (let ((candidate (car pair)))
              (when (if (fixnump candidate) (eq item candidate) (= item candidate))
                (return-from assoc pair))))))))
  (cond
    ((and (null key) (null test) (null test-not))
     (col::%asseql item alist))
    ((and (null key) (null test-not) (or (eq test #'eq) (eq test 'eq)))
     (col::%assq item alist))
    ((and (null key) (null test-not) (or (eq test #'equal) (eq test 'equal)))
     (locally
         (declare (optimize (speed 3) (safety 0)))
       (let ((wt (if (%otherp item) (%widetag-of item) 0)))
         (declare (type fixnum wt))
         (do ((cur alist (cdr cur))) ((null cur) nil)
           (unless (consp cur) (%type-error cur 'list))
           (let ((pair (car cur)))
             (when pair
               (unless (consp pair) (%type-error pair 'list))
               (let ((key (car pair)))
                 (when (or (eq item key)
                           (if (and (or (= wt 9) (= wt 10)) (%otherp key)
                                    (= wt (the fixnum (%widetag-of key))))
                               (%simple-string-data-equal item key wt)
                               (equal item key)))
                   (return pair)))))))))
    (t
     (let ((f (%coerce-fn (or test test-not 'eql)))
           (kf (when key (%coerce-fn key)))
           (negate (and test-not (not test))))
       (dolist (pair alist)
         (when pair
           (let* ((candidate (car pair))
                  (match (funcall f item (if kf (funcall kf candidate) candidate))))
             (when (if negate (not match) match)
               (return pair)))))))))

(defun %sequence-standard-function (form)
  (when (and (consp form) (member (car form) '(function quote))
             (consp (cdr form)) (null (cddr form))
             (symbolp (cadr form))
             (eq (symbol-package (cadr form)) (find-package "COMMON-LISP"))
             (not (macro-function (cadr form)))
             (not (special-operator-p (cadr form)))
             (fboundp (cadr form)))
    (cadr form)))

(setf (compiler-macro-function 'assoc)
      (lambda (form env)
        (declare (ignore env))
        (cond
          ((= (length form) 3)
           (let ((item (gensym)) (alist (gensym)) (p (gensym)) (pair (gensym)))
             `(let ((,item ,(second form)) (,alist ,(third form)))
                (if (%otherp ,item)
                    (col::%asseql ,item ,alist)
                    (locally (declare (optimize (safety 1)))
                      (do ((,p ,alist (cdr ,p))) ((null ,p))
                        (let ((,pair (car ,p)))
                          (when (and ,pair (eq ,item (car ,pair))) (return ,pair)))))))))
          ((and (= (length form) 5) (member (fourth form) '(:test :test-not)))
           (let ((test (%sequence-standard-function (fifth form)))
                 (item (gensym)) (alist (gensym)) (pair (gensym)))
             (if (and test (or (eq (fourth form) :test-not)
                               (not (member test '(eq eql equal =)))))
                 (let ((call `(,test ,item (car ,pair))))
                   `(let* ((,item ,(second form)) (,alist ,(third form)))
                      (dolist (,pair ,alist)
                        (when (and ,pair ,(if (eq (fourth form) :test-not) `(not ,call) call))
                          (return ,pair)))))
                 form)))
          (t form))))

(defun assoc-if (pred alist &key key)
  (dolist (pair alist nil)
    (when (and pair (funcall pred (if key (funcall key (car pair)) (car pair))))
      (return pair))))

(defun assoc-if-not (pred alist &key key)
  (dolist (pair alist nil)
    (when (and pair (not (funcall pred (if key (funcall key (car pair)) (car pair)))))
      (return pair))))

(defun rassoc (item alist &key key test test-not)
  (when (and (null key) (null test-not)
             (or (null test) (eq test #'eql) (eq test 'eql) (eq test #'eq) (eq test 'eq)))
    (locally
        (declare (optimize (speed 3) (safety 0)))
      (let ((identity-only (or (eq test #'eq) (eq test 'eq)
                               (not (and (%otherp item)
                                         (<= 4 (the fixnum (%widetag-of item)) 7))))))
        (when identity-only
          (let ((result (%rt-call 155 item alist)))
            (unless (eql result 0) (return-from rassoc result))))
        (do ((cur alist (cdr cur))) ((null cur) (return-from rassoc nil))
          (unless (consp cur) (%type-error cur 'list))
          (let ((pair (car cur)))
            (when pair
              (unless (consp pair) (%type-error pair 'list))
              (let ((value (cdr pair)))
                (when (or (eq item value)
                          (and (not identity-only) (eql item value)))
                  (return-from rassoc pair)))))))))
  (dolist (pair alist nil)
    (when (and pair (%satisfies-test item (cdr pair) test test-not key))
      (return pair))))

(defun rassoc-if (pred alist &key key)
  (dolist (pair alist nil)
    (when (and pair (funcall pred (if key (funcall key (cdr pair)) (cdr pair))))
      (return pair))))

(defun rassoc-if-not (pred alist &key key)
  (dolist (pair alist nil)
    (when (and pair (not (funcall pred (if key (funcall key (cdr pair)) (cdr pair)))))
      (return pair))))

(defun get-properties (plist indicator-list)
  (let ((cur plist))
    (tagbody
     lp
       (when (null cur) (return-from get-properties (values nil nil nil)))
       (when (member (car cur) indicator-list :test #'eq)
         (return-from get-properties (values (car cur) (cadr cur) cur)))
       (setq cur (cddr cur))
       (go lp))))

(defmacro %subst-tree (new tree node matches)
  (let ((walk (gensym)) (a (gensym)) (d (gensym)))
    `(labels ((,walk (,node)
                (declare (optimize (speed 3)))
                (cond
                  (,matches ,new)
                  ((consp ,node)
                   (let* ((,a (,walk (%car ,node)))
                          (,d (,walk (%cdr ,node))))
                     (if (and (eq ,a (%car ,node)) (eq ,d (%cdr ,node))) ,node (cons ,a ,d))))
                  (t ,node))))
       (,walk ,tree))))

(defun subst (new old tree &key key test test-not)
  (if (or key test test-not)
      (%subst-tree new tree node (%satisfies-test old node test test-not key))
      (%subst-tree new tree node (eql old node))))

(defun subst-if (new pred tree &key key)
  (let ((f (%coerce-fn pred)))
    (if key
        (let ((k (%coerce-fn key)))
          (%subst-tree new tree node (funcall f (funcall k node))))
        (%subst-tree new tree node (funcall f node)))))

(defun subst-if-not (new pred tree &key key)
  (let ((f (%coerce-fn pred)))
    (if key
        (let ((k (%coerce-fn key)))
          (%subst-tree new tree node (not (funcall f (funcall k node)))))
        (%subst-tree new tree node (not (funcall f node))))))

(dolist (name '(subst-if subst-if-not))
  (setf (compiler-macro-function name)
        (lambda (form env)
          (declare (ignore env))
          (let* ((fn (third form))
                 (lam (cond ((and (consp fn) (eq (car fn) 'lambda)) fn)
                            ((and (consp fn) (eq (car fn) 'function)
                                  (consp (cadr fn)) (eq (caadr fn) 'lambda))
                             (cadr fn)))))
            (if (and lam (= (length form) 4))
                (let ((new (gensym)) (node (gensym)))
                  `(let ((,new ,(second form)))
                     (%subst-tree ,new ,(fourth form) ,node
                       ,(if (eq (car form) 'subst-if) `(,lam ,node) `(not (,lam ,node))))))
                form)))))

(defun nsubst (new old tree &key key test test-not)
  (labels ((rec (tr)
             (cond
               ((%satisfies-test old tr test test-not key) new)
               ((consp tr)
                (rplaca tr (rec (car tr)))
                (rplacd tr (rec (cdr tr)))
                tr)
               (t tr))))
    (rec tree)))

(defun nsubst-if (new pred tree &key key)
  (labels ((rec (tr)
             (cond
               ((funcall pred (if key (funcall key tr) tr)) new)
               ((consp tr)
                (rplaca tr (rec (car tr)))
                (rplacd tr (rec (cdr tr)))
                tr)
               (t tr))))
    (rec tree)))

(defun nsubst-if-not (new pred tree &key key)
  (nsubst-if new (complement pred) tree :key key))

(defun sublis (alist tree &key key test test-not)
  (macrolet ((walk (lookup)
               `(labels ((rec (tr)
                           (let ((pair ,lookup))
                             (cond
                               (pair (cdr pair))
                               ((consp tr)
                                (let ((a (rec (%car tr))) (d (rec (%cdr tr))))
                                  (if (and (eq a (%car tr)) (eq d (%cdr tr))) tr (cons a d))))
                               (t tr)))))
                  (rec tree))))
    (if (and (null key) (null test) (null test-not))
        (walk (assoc tr alist))
        (walk (assoc (if key (funcall key tr) tr) alist :test test :test-not test-not)))))

(defun nsublis (alist tree &key key test test-not)
  (labels ((rec (tr)
             (let* ((k (if key (funcall key tr) tr))
                    (pair (assoc k alist :test test :test-not test-not)))
               (cond
                 (pair (cdr pair))
                 ((consp tr)
                  (rplaca tr (rec (car tr)))
                  (rplacd tr (rec (cdr tr)))
                  tr)
                 (t tr)))))
    (rec tree)))

(defun %tree-eql (a b)
  (declare (optimize (speed 3) (safety 0)))
  (or (eq a b)
      (if (consp a)
          (and (consp b) (%tree-eql (car a) (car b)) (%tree-eql (cdr a) (cdr b)))
          (eql a b))))

(defun tree-equal (t1 t2 &key test test-not)
  (when (and (null test-not) (or (null test) (eq test 'eql) (eq test #'eql)))
    (return-from tree-equal (%tree-eql t1 t2)))
  (cond
    ((and (consp t1) (consp t2))
     (and (tree-equal (car t1) (car t2) :test test :test-not test-not)
          (tree-equal (cdr t1) (cdr t2) :test test :test-not test-not)))
    ((or (consp t1) (consp t2)) nil)
    (test (values (funcall test t1 t2)))
    (test-not (not (funcall test-not t1 t2)))
    (t (eql t1 t2))))

;;; ============================================================================
;;; Set Operations
;;; ============================================================================

(defun col::%adjoin-eq (item list)
  (declare (optimize (speed 3) (safety 0)))
  (if (col::%memq item list) list (cons item list)))

(defun col::%adjoin-eql (item list)
  (declare (optimize (speed 3) (safety 0)))
  (if (col::%memeql item list) list (cons item list)))

(defun %check-proper-list (lst)
  (let ((cur lst))
    (tagbody
     lp
       (when (null cur) (return-from %check-proper-list lst))
       (unless (consp cur) (%type-error cur 'list))
       (setq cur (cdr cur))
       (go lp))))

(defun %set-match-p (k1 k2 test test-not)
  (cond
    (test (funcall test k1 k2))
    (test-not (not (funcall test-not k1 k2)))
    (t (eql k1 k2))))

(defun adjoin (item list &key key test test-not)
  (%check-proper-list list)
  (cond
    ((and (null key) (null test) (null test-not))
     (col::%adjoin-eql item list))
    ((and (null key) (null test-not) (or (eq test #'eq) (eq test 'eq)))
     (col::%adjoin-eq item list))
    (t
     (let ((k (if key (funcall key item) item)))
       (if (member k list :key key :test test :test-not test-not)
           list
           (cons item list))))))

(defun %set-hash-test (test)
  (cond ((or (null test) (eq test 'eql) (eq test #'eql)) 'eql)
        ((or (eq test 'eq) (eq test #'eq)) 'eq)
        ((or (eq test 'equal) (eq test #'equal)) 'equal)))

(defun %sequence-equalp-hash (key depth)
  (declare (optimize (speed 3) (safety 0)) (type fixnum depth))
  (cond
    ((<= depth 0) 0)
    ((vectorp key)
     ;; EQUALP compares contents across different vector representations.
     (let* ((n (length key)) (h n))
       (declare (fixnum n h))
       (dotimes (i (min n 8) h)
         (setq h (+ (%fixnum-mul h 31)
                    (the fixnum (%sequence-equalp-hash (aref key i) (- depth 1))))))))
    ((consp key)
     (+ (%fixnum-mul (the fixnum (%sequence-equalp-hash (car key) (- depth 1))) 31)
        (the fixnum (%sequence-equalp-hash (cdr key) (- depth 1)))))
    ((complexp key)
     (logxor (%sequence-equalp-hash (realpart key) depth)
             (%sequence-equalp-hash (imagpart key) depth)))
    ((or (and (double-float-p key)
              (= (%fixnum-logand (%raw-u32-ref key 1) #x7ff00000) #x7ff00000))
         (and (single-float-p key)
              (= (%fixnum-logand (%sfloat-bits key) #x7f800000) #x7f800000)))
     0)
    ((arrayp key) (sxhash (array-dimensions key)))
    ((hash-table-p key) (hash-table-count key))
    ((pathnamep key) 0)
    (t (%equalp-hash key depth))))

(defun %index-equalp (index key insert-p)
  (let* ((hash (%sequence-equalp-hash key 6))
         (bucket (gethash hash index)))
    (cond ((member key bucket :test #'equalp) t)
          (insert-p (setf (gethash hash index) (cons key bucket)) nil))))

(defun %dense-fixnum-list-range (list size)
  (declare (optimize (speed 3) (safety 0)) (type fixnum size))
  (let ((lo most-positive-fixnum)
        (hi most-negative-fixnum))
    (declare (type fixnum lo hi))
    (dolist (item list)
      (unless (fixnump item) (return-from %dense-fixnum-list-range (values nil nil)))
      (let ((x (the fixnum item)))
        (when (< x lo) (setq lo x))
        (when (> x hi) (setq hi x))))
    (let* ((limit (* 8 (min size 131072)))
           (width (if (and (< lo 0) (>= hi 0)
                           (or (<= lo (- limit)) (>= hi limit)))
                      limit
                      (- hi lo))))
      (declare (type fixnum limit width))
      (if (< width limit)
          (values lo (+ width 1))
          (values nil nil)))))

(defun %dense-set-operation (operation list1 list2 keys size key)
  (declare (optimize (speed 3) (safety 0)) (type fixnum size))
  (multiple-value-bind (lo width) (%dense-fixnum-list-range keys size)
    (unless width (return-from %dense-set-operation (values nil nil)))
    (let* ((lo (the fixnum lo))
           (width (the fixnum width))
           (index (%alloc-vec 19 width 1))
           (hi (+ lo (- width 1)))
           (want (eq operation :intersection))
           (result (if (eq operation :union) list2 nil)))
      (declare (type fixnum lo width hi))
      (dolist (item keys)
        (%raw-u8-set index (- (the fixnum item) lo) 1))
      (macrolet ((collect-matches (key-form)
                   `(dolist (item list1)
                      (let* ((k ,key-form)
                             (found (and (fixnump k)
                                         (<= lo (the fixnum k))
                                         (<= (the fixnum k) hi)
                                         (= 1 (the fixnum (%raw-u8-ref index (- (the fixnum k) lo)))))))
                        (when (eq found want) (push item result))))))
        (if key
            (collect-matches (funcall (the function key) item))
            (collect-matches item)))
      (values (if (eq operation :union) result (nreconc result nil)) t))))

(defun %indexed-set-operation (operation list1 list2 test size key)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((kf (when key (%coerce-fn key)))
         (dense-p (or (eq test 'eq) (eq test 'eql)))
         (keys (if (and kf dense-p) (mapcar kf list2) list2)))
    (when dense-p
      (multiple-value-bind (result handled) (%dense-set-operation operation list1 list2 keys size kf)
        (when handled (return-from %indexed-set-operation result))))
    (let ((index (make-hash-table :test (if (eq test 'equalp) 'eql test) :size size))
          (result (if (eq operation :union) list2 nil)))
      (dolist (item keys)
        (let ((k (if (and kf (not dense-p)) (funcall kf item) item)))
          (if (eq test 'equalp)
              (%index-equalp index k t)
              (setf (gethash k index) t))))
      (dolist (item list1)
        (let* ((k (if kf (funcall kf item) item))
               (found (if (eq test 'equalp) (%index-equalp index k nil) (gethash k index))))
          (when (eq found (eq operation :intersection))
            (push item result))))
      (if (eq operation :union) result (nreconc result nil)))))

(defun %try-indexed-set-operation (operation list1 list2 test key test-not)
  (let ((hash-test (and (null test-not) (listp list2)
                        (consp list1) (consp (cdr list1))
                        (or (%set-hash-test test)
                            (and (or (eq test 'equalp) (eq test #'equalp)) 'equalp)))))
    (if hash-test
        (let ((size (length list2)))
          (when (>= size 32)
            (return-from %try-indexed-set-operation
              (values (%indexed-set-operation operation list1 list2 hash-test size key) t))))
        (%check-proper-list list2))
    (values nil nil)))

(defun union (list1 list2 &key key test test-not)
  (%check-proper-list list1)
  (multiple-value-bind (result handled)
      (%try-indexed-set-operation :union list1 list2 test key test-not)
    (when handled (return-from union result)))
  (let ((tf (when test (%coerce-fn test)))
        (tnf (when test-not (%coerce-fn test-not)))
        (kf (when key (%coerce-fn key)))
        (res list2))
    (dolist (x list1 res)
      (let ((kx (if kf (funcall kf x) x))
            (found nil))
        (dolist (y list2)
          (when (%set-match-p kx (if kf (funcall kf y) y) tf tnf)
            (setq found t)
            (return)))
        (unless found (push x res))))))

(defun nunion (list1 list2 &key key test test-not)
  (union list1 list2 :key key :test test :test-not test-not))

(defun intersection (list1 list2 &key key test test-not)
  (%check-proper-list list1)
  (multiple-value-bind (result handled)
      (%try-indexed-set-operation :intersection list1 list2 test key test-not)
    (when handled (return-from intersection result)))
  (let ((tf (when test (%coerce-fn test)))
        (tnf (when test-not (%coerce-fn test-not)))
        (kf (when key (%coerce-fn key)))
        (res nil))
    (dolist (x list1 (nreverse res))
      (let ((kx (if kf (funcall kf x) x)))
        (dolist (y list2)
          (when (%set-match-p kx (if kf (funcall kf y) y) tf tnf)
            (push x res)
            (return)))))))

(defun nintersection (list1 list2 &key key test test-not)
  (intersection list1 list2 :key key :test test :test-not test-not))

(defun set-difference (list1 list2 &key key test test-not)
  (%check-proper-list list1)
  (multiple-value-bind (result handled)
      (%try-indexed-set-operation :set-difference list1 list2 test key test-not)
    (when handled (return-from set-difference result)))
  (let ((tf (when test (%coerce-fn test)))
        (tnf (when test-not (%coerce-fn test-not)))
        (kf (when key (%coerce-fn key)))
        (res nil))
    (dolist (x list1 (nreverse res))
      (let ((kx (if kf (funcall kf x) x))
            (found nil))
        (dolist (y list2)
          (when (%set-match-p kx (if kf (funcall kf y) y) tf tnf)
            (setq found t)
            (return)))
        (unless found (push x res))))))

(defun nset-difference (list1 list2 &key key test test-not)
  (set-difference list1 list2 :key key :test test :test-not test-not))

(defun %keyed-eql-exclusive-or (list1 list2 key)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((f (%coerce-fn key))
         (keys1 (mapcar f list1))
         (keys2 (mapcar f list2))
         (result nil))
    (macrolet ((collect-unique (items keys others)
                 `(do ((tail ,items (%cdr tail))
                       (ks ,keys (%cdr ks)))
                      ((null tail))
                    (unless (col::%memeql (%car ks) ,others)
                      (push (%car tail) result)))))
      (collect-unique list1 keys1 keys2)
      (collect-unique list2 keys2 keys1))
    (nreconc result nil)))

(defun set-exclusive-or (list1 list2 &key key test test-not)
  (%check-proper-list list1)
  (%check-proper-list list2)
  (when (and (null test-not) (%set-hash-test test)
             (>= (length list1) 32) (>= (length list2) 32))
    (return-from set-exclusive-or
      (nconc (set-difference list1 list2 :test test :key key)
             (set-difference list2 list1 :test test :key key))))
  (when (and key (null test-not) (eq (%set-hash-test test) 'eql))
    (return-from set-exclusive-or (%keyed-eql-exclusive-or list1 list2 key)))
  (let ((tf (when test (%coerce-fn test)))
        (tnf (when test-not (%coerce-fn test-not)))
        (kf (when key (%coerce-fn key)))
        (res nil))
    ;; Elements of list1 not in list2: call (test elem1 elem2)
    (dolist (x list1)
      (let ((kx (if kf (funcall kf x) x))
            (found nil))
        (dolist (y list2)
          (when (%set-match-p kx (if kf (funcall kf y) y) tf tnf)
            (setq found t)
            (return)))
        (unless found (push x res))))
    ;; Elements of list2 not in list1: STILL call (test elem1 elem2) per ANSI CL 14.2.42!
    (dolist (y list2)
      (let ((ky (if kf (funcall kf y) y))
            (found nil))
        (dolist (x list1)
          (when (%set-match-p (if kf (funcall kf x) x) ky tf tnf)
            (setq found t)
            (return)))
        (unless found (push y res))))
    (nreverse res)))

(defun nset-exclusive-or (list1 list2 &key key test test-not)
  (set-exclusive-or list1 list2 :key key :test test :test-not test-not))

(defun subsetp (list1 list2 &key key test test-not)
  (%check-proper-list list1)
  (%check-proper-list list2)
  (let ((hash-test (and (null key) (null test-not) (%set-hash-test test))))
    (when (and hash-test (consp list1) (consp (cdr list1)))
      (let ((size (length list2)))
        (when (>= size 32)
          (let ((index (make-hash-table :test hash-test :size size)))
            (dolist (x list2) (setf (gethash x index) t))
            (dolist (x list1 (return-from subsetp t))
              (unless (gethash x index) (return-from subsetp nil))))))))
  (let ((tf (when test (%coerce-fn test)))
        (tnf (when test-not (%coerce-fn test-not)))
        (kf (when key (%coerce-fn key))))
    (dolist (x list1 t)
      (let ((kx (if kf (funcall kf x) x))
            (found nil))
        (dolist (y list2)
          (when (%set-match-p kx (if kf (funcall kf y) y) tf tnf)
            (setq found t)
            (return)))
        (unless found (return nil))))))

;;; ============================================================================
;;; Mapping Functions: MAPCAR, MAPLIST, MAPC, MAPL, MAPCAN, MAPCON
;;; ============================================================================

(defun %mapcar1 (fn list)
  (let ((f (if (functionp fn) fn (%coerce-fn fn))))
    (if (null list)
        nil
        (let* ((head (cons (funcall f (car list)) nil))
               (tail head)
               (cur (cdr list)))
          (tagbody
           lp
             (when (null cur) (return-from %mapcar1 head))
             (let ((nc (cons (funcall f (car cur)) nil)))
               (rplacd tail nc)
               (setq tail nc)
               (setq cur (cdr cur)))
             (go lp))))))

(defun mapcar (fn list &rest more-lists)
  (if (null more-lists)
      (%mapcar1 fn list)
      (let ((f (if (functionp fn) fn (%coerce-fn fn)))
            (head (cons nil nil))
            (lists (cons list more-lists)))
          (let ((tail head))
            (tagbody
             lp2
               (let ((args nil) (p lists) (next-ls nil))
                 (tagbody
                  al
                    (when (null p) (go call))
                    (when (null (car p)) (return-from mapcar (cdr head)))
                    (push (car (car p)) args)
                    (push (cdr (car p)) next-ls)
                    (setq p (cdr p))
                    (go al)
                  call)
                 (let ((nc (cons (apply f (nreverse args)) nil)))
                   (rplacd tail nc)
                   (setq tail nc)
                   (setq lists (nreverse next-ls))))
               (go lp2))))))

(defun mapc (fn list &rest more-lists)
  (let ((f (%coerce-fn fn)))
    (if (null more-lists)
        (dolist (x list list)
          (funcall f x))
        (let ((lists (cons list more-lists)))
          (tagbody
           lp
             (let ((args nil) (p lists) (next-ls nil))
               (tagbody
                al
                  (when (null p) (go call))
                  (when (null (car p)) (return-from mapc list))
                  (push (car (car p)) args)
                  (push (cdr (car p)) next-ls)
                  (setq p (cdr p))
                  (go al)
                call)
               (apply f (nreverse args))
               (setq lists (nreverse next-ls)))
             (go lp))))))

(defun maplist (fn list &rest more-lists)
  (when (null more-lists)
    (let ((f (%coerce-fn fn))
          (head (cons nil nil)))
      (do ((cur list (cdr cur))
           (tail head))
          ((null cur) (return-from maplist (cdr head)))
        (unless (consp cur) (%type-error cur 'list))
        (let ((cell (cons (funcall f cur) nil)))
          (rplacd tail cell)
          (setq tail cell)))))
  (let ((f (%coerce-fn fn))
        (head (cons nil nil))
        (lists (cons list more-lists)))
    (let ((tail head))
      (tagbody
       lp
         (let ((p lists) (next-ls nil))
           (tagbody
            al
              (when (null p) (go call))
              (when (null (car p)) (return-from maplist (cdr head)))
              (push (cdr (car p)) next-ls)
              (setq p (cdr p))
              (go al)
            call)
           (let ((nc (cons (apply f lists) nil)))
             (rplacd tail nc)
             (setq tail nc)
             (setq lists (nreverse next-ls))))
         (go lp)))))

(defun mapl (fn list &rest more-lists)
  (let ((f (%coerce-fn fn))
        (lists (cons list more-lists)))
    (tagbody
     lp
       (let ((p lists) (next-ls nil))
         (tagbody
          al
            (when (null p) (go call))
            (when (null (car p)) (return-from mapl list))
            (push (cdr (car p)) next-ls)
            (setq p (cdr p))
            (go al)
          call)
         (apply f lists)
         (setq lists (nreverse next-ls)))
       (go lp))))

(defun mapcan (fn list &rest more-lists)
  (%nconc-list (if more-lists (apply #'mapcar fn list more-lists) (mapcar fn list))))

(defun mapcon (fn list &rest more-lists)
  (%nconc-list (if more-lists (apply #'maplist fn list more-lists) (maplist fn list))))
