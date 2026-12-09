;;;; Come On Lisp — Complete ANSI Pathnames & File System Operations

(in-package #:cl-user)

;;; ============================================================================
;;; Pathname Object Layout (WT_PATHNAME = 25, 6 Lisp slots)
;;;   0: host
;;;   1: device
;;;   2: directory  (nil or (:absolute ...) or (:relative ...))
;;;   3: name       (string, :wild, :unspecific, or nil)
;;;   4: type       (string, :wild, :unspecific, or nil)
;;;   5: version    (:newest, :wild, :unspecific, integer, or nil)
;;; ============================================================================

(defun %alloc-pathname (host device directory name type version)
  (let ((p (%alloc-vec 25 6 8)))
    (%obj-set p 0 host)
    (%obj-set p 1 device)
    (%obj-set p 2 directory)
    (%obj-set p 3 name)
    (%obj-set p 4 type)
    (%obj-set p 5 version)
    p))

(defun pathname-host (p &key case) (declare (ignore case)) (%obj-ref (pathname p) 0))
(defun pathname-device (p &key case) (declare (ignore case)) (%obj-ref (pathname p) 1))
(defun pathname-directory (p &key case) (declare (ignore case)) (%obj-ref (pathname p) 2))
(defun pathname-name (p &key case) (declare (ignore case)) (%obj-ref (pathname p) 3))
(defun pathname-type (p &key case) (declare (ignore case)) (%obj-ref (pathname p) 4))
(defun pathname-version (p) (%obj-ref (pathname p) 5))

(defun %pathname-accessor-expansion (form env)
  (declare (ignore env))
  (let ((slot (position (car form) '(pathname-host pathname-device pathname-directory
                                    pathname-name pathname-type pathname-version))))
    (if (and slot (= (length form) 2))
        (let ((p (gensym)))
          `(let ((,p ,(second form)))
             (%obj-ref (if (and (%otherp ,p) (= (%widetag-of ,p) 25)) ,p (pathname ,p))
                       ,slot)))
        form)))

(dolist (accessor '(pathname-host pathname-device pathname-directory pathname-name
                    pathname-type pathname-version))
  (setf (compiler-macro-function accessor) #'%pathname-accessor-expansion))

(defvar *default-pathname-defaults* (%alloc-pathname nil nil nil nil nil nil))

(defun make-pathname (&key (host nil host-p) (device nil device-p)
                           (directory nil dir-p) (name nil name-p)
                           (type nil type-p) (version nil ver-p)
                           defaults case)
  (declare (ignore case))
  (let ((def (when defaults (pathname defaults))))
    (let ((d (if dir-p
                 (cond
                   ((stringp directory) (list :absolute directory))
                   ((eq directory :wild) (list :absolute :wild-inferiors))
                   (t directory))
                 (when def (pathname-directory def)))))
      (%alloc-pathname
       (if host-p host (when def (pathname-host def)))
       (if device-p device (when def (pathname-device def)))
       d
       (if name-p name (when def (pathname-name def)))
       (if type-p type (when def (pathname-type def)))
       (if ver-p version (when def (pathname-version def)))))))

(defun %make-pathname-compiler-macro (form env)
  (declare (ignore env))
  (let ((keys '(:host :device :directory :name :type :version))
        (bindings nil) (fields nil))
    (do ((tail (cdr form) (cddr tail))) ((null tail))
      (let ((key (car tail)) (var (gensym)))
        (unless (and (cdr tail) (member key keys) (not (assoc key fields)))
          (return-from %make-pathname-compiler-macro form))
        (push (list var (cadr tail)) bindings)
        (push (cons key var) fields)))
    (let ((dir (cdr (assoc :directory fields))))
      `(let ,(nreverse bindings)
         (%alloc-pathname ,@(mapcar (lambda (key)
                                    (let ((v (cdr (assoc key fields))))
                                      (if (and (eq key :directory) dir)
                                          `(cond ((stringp ,dir) (list :absolute ,dir))
                                                 ((eq ,dir :wild) (list :absolute :wild-inferiors))
                                                 (t ,dir))
                                          v)))
                                  keys))))))

(setf (compiler-macro-function 'make-pathname) #'%make-pathname-compiler-macro)

(defun %split-string-by-char (str ch start end)
  (let ((parts nil)
        (cur start))
    (do ((i start (+ i 1)))
        ((>= i end)
         (push (subseq str cur end) parts)
         (nreverse parts))
      (when (char= (char str i) ch)
        (push (subseq str cur i) parts)
        (setq cur (+ i 1))))))

;;; ============================================================================
;;; Logical Pathname Registry
;;; ============================================================================

(defvar *logical-pathname-translations* (make-hash-table :test 'equalp))

(defun %logical-host-p (host)
  (and (stringp host)
       (> (length host) 0)
       (not (null (gethash host *logical-pathname-translations*)))))

(defun logical-pathname-translations (host)
  (let* ((h (string-upcase (string host)))
         (entry (gethash h *logical-pathname-translations*)))
    (unless entry
      (error 'type-error :datum host :expected-type 'logical-pathname))
    (car entry)))

(defun (setf logical-pathname-translations) (new-val host)
  (let ((h (string-upcase (string host)))
        (parsed nil))
    (dolist (rule new-val)
      (let ((from (first rule))
            (to (second rule)))
        (push (list (if (pathnamep from) from (logical-pathname (if (find #\: (string from))
                                                                    from
                                                                    (%concat-bstrings h (%concat-bstrings ":" (string from))))))
                    (pathname to))
              parsed)))
    (setf (gethash h *logical-pathname-translations*) (cons (nreverse parsed) t))
    new-val))

(defun load-logical-pathname-translations (host)
  (let ((h (string-upcase (string host))))
    (if (gethash h *logical-pathname-translations*)
        nil
        (error "LOAD-LOGICAL-PATHNAME-TRANSLATIONS: no translations found for host ~S" host))))

(defun %parse-logical-namestring (host-str rest-str &optional junk-allowed)
  (let* ((h (string-upcase host-str))
         (len (length rest-str)))
    (when (= len 0)
      (return-from %parse-logical-namestring (%alloc-pathname h :unspecific nil nil nil nil)))
    (let* ((rel-p (char= (char rest-str 0) #\;))
           (parts (%split-string-by-char rest-str #\; (if rel-p 1 0) len))
           (file-part (car (last parts)))
           (dir-parts (butlast parts))
           (dir-list nil)
           (name nil)
           (type nil)
           (version nil))
      (let ((clean nil))
        (dolist (dp dir-parts)
          (let ((u (string-upcase dp)))
            (cond
              ((= (length u) 0) nil)
              ((string= u "**") (push :wild-inferiors clean))
              ((string= u "*") (push :wild clean))
              (t (push u clean)))))
        (setq clean (nreverse clean))
        (when (or clean (not rel-p) (cdr parts))
          (setq dir-list (cons (if rel-p :relative :absolute) clean))))
      (when (> (length file-part) 0)
        (let* ((u (string-upcase file-part))
               (fparts (%split-string-by-char u #\. 0 (length u)))
               (n (first fparts))
               (ty (second fparts))
               (v (third fparts)))
          (when (plusp (length n))
            (setq name (if (string= n "*") :wild n)))
          (when ty
            (if (zerop (length ty))
                (if junk-allowed
                    (return-from %parse-logical-namestring (values nil (+ (- len (length u)) (length n) 1)))
                    (error 'parse-error))
                (setq type (if (string= ty "*") :wild ty))))
          (when v
            (let* ((start (+ (- len (length u)) (length n) (length ty) 2))
                   (end (or (position-if-not #'digit-char-p v) (length v))))
              (setq version (cond ((string= v "*") :wild)
                                  ((string= v "NEWEST") :newest)
                                  ((plusp end)
                                   (let ((num (parse-integer v :end end))) (when (plusp num) num)))))
              (unless (and version (null (cdddr fparts))
                           (or (symbolp version) (= end (length v))))
                (unless junk-allowed (error 'parse-error))
                (return-from %parse-logical-namestring
                  (values (when (and version (null (cdddr fparts)))
                            (%alloc-pathname h :unspecific dir-list name type version))
                          (+ start (if (keywordp version) (length v) end)))))))))
      (%alloc-pathname h :unspecific dir-list name type version))))

(defun %physical-pathname (s len)
  (declare (optimize (speed 3) (safety 0)) (fixnum len))
  (let ((absolute (char= (char s 0) #\/))
        (base (= (%widetag-of s) 9))
        (dirs nil) (start 0) (dot nil) (name nil) (type nil))
    (declare (fixnum start))
    (flet ((piece (start end)
             (declare (fixnum start end))
             (if (and (= (- end start) 1) (char= (char s start) #\*))
                 :wild (subseq s start end))))
      (do ((i 0 (1+ i))) ((> i len))
        (declare (fixnum i))
        (let ((c (if (= i len) -1
                     (if base (%raw-u8-ref s i) (char-code (char s i))))))
          (declare (fixnum c))
          (cond
            ((or (= c -1) (= c 47))
             (let ((size (- i start)))
               (cond
                 ((zerop size))
                 ((and (= size 1) (eql dot start)) (push "." dirs))
                 ((and (= size 2) (eql dot (1- i)) (char= (char s start) #\.))
                  (push :up dirs))
                 ((= c -1)
                  (if (and dot (> (the fixnum dot) start))
                      (setq name (piece start dot) type (piece (1+ (the fixnum dot)) i))
                      (setq name (piece start i))))
                 ((and (= size 2) (char= (char s start) #\*) (char= (char s (1+ start)) #\*))
                  (push :wild-inferiors dirs))
                 (t (push (piece start i) dirs))))
             (setq start (1+ i) dot nil))
            ((= c 46) (setq dot i))))))
    (%alloc-pathname nil nil
                     (when (or absolute dirs)
                       (cons (if absolute :absolute :relative) (nreverse dirs)))
                     name type nil)))

(defun parse-namestring (thing &optional host (default-pathname *default-pathname-defaults*)
                               &key (start 0) end junk-allowed)
  (declare (ignore default-pathname))
  (when (and host (not (stringp host))) (%type-error host '(or null string)))
  (cond
    ((pathnamep thing)
     (when (and host (not (equalp host (pathname-host thing))))
       (error "PARSE-NAMESTRING: host mismatch ~S vs ~S" host (pathname-host thing)))
     (values thing start))
    ((streamp thing)
     (let ((sp (%stream-pathname thing)))
       (if sp (parse-namestring sp host) (values (%alloc-pathname nil nil nil nil nil nil) 0))))
    ((stringp thing)
     (let* ((e (if end end (length thing)))
            (s (if (and (= start 0) (= e (length thing))) thing (subseq thing start e)))
            (len (length s)))
       (when (= len 0)
         (return-from parse-namestring
           (values (%alloc-pathname (when (stringp host) (string-upcase host)) nil nil nil nil nil) e)))
       (flet ((parse-logical (h rest)
                (multiple-value-bind (p offset) (%parse-logical-namestring h rest junk-allowed)
                  (values p (if offset (+ (- e (length rest)) offset) e)))))
         ;; Check logical pathname syntax: HOST:... or explicit string host
         (let ((colon (if (= (%widetag-of s) 9)
                          (do ((i 0 (1+ i))) ((= i len))
                            (declare (fixnum i))
                            (case (%raw-u8-ref s i) (58 (return i)) (47 (return nil))))
                          (position #\: s :end (position #\/ s)))))
           (when colon
             (let ((hpart (subseq s 0 colon)))
               (when (or (and (stringp host) (string-equal host hpart))
                         (%logical-host-p hpart))
                 (return-from parse-namestring
                   (parse-logical hpart (subseq s (+ colon 1)))))))
           (when (and (stringp host) (%logical-host-p host))
             (return-from parse-namestring
               (parse-logical host s)))))
       (values (%physical-pathname s len) e)))
    (t (error "PARSE-NAMESTRING: invalid argument ~S" thing))))

(defun logical-pathname (pathspec)
  (cond
    ((and (pathnamep pathspec) (stringp (pathname-host pathspec)))
     pathspec)
    ((stringp pathspec)
     (let ((colon (position #\: pathspec)))
       (unless colon
         (%type-error pathspec 'logical-pathname))
       (%parse-logical-namestring (subseq pathspec 0 colon) (subseq pathspec (+ colon 1)))))
    ((streamp pathspec)
     (let ((p (pathname pathspec)))
       (if (and (pathnamep p) (stringp (pathname-host p)))
           p
           (%type-error pathspec 'logical-pathname))))
    (t (%type-error pathspec 'logical-pathname))))

(defun %pathname-designator-p (obj)
  (or (pathnamep obj) (stringp obj)
      (and (%otherp-wt obj 23)
           (if (eq (%stream-kind obj) :synonym)
               (%pathname-designator-p (symbol-value (%stream-extra obj)))
               (%stream-pathname obj)))))

(defun pathname (pathspec)
  (cond
    ((pathnamep pathspec) pathspec)
    ((stringp pathspec) (values (parse-namestring pathspec)))
    ((streamp pathspec)
     (let ((s pathspec))
       (tagbody
        slp
          (when (and (%otherp-wt s 23) (eq (%stream-kind s) :synonym))
            (setq s (symbol-value (%stream-extra s)))
            (go slp)))
       (let ((p (and (%otherp-wt s 23) (%stream-pathname s))))
         (if p
             (pathname p)
             (%type-error pathspec '(satisfies %pathname-designator-p))))))
    (t (%type-error pathspec '(or pathname string file-stream synonym-stream)))))

(defun %write-directory-namestring (dir logical out)
  (when dir
    (when (if logical (eq (car dir) :relative) (eq (car dir) :absolute))
      (write-char (if logical #\; #\/) out))
    (dolist (comp (cdr dir))
      (cond
        ((stringp comp) (write-string comp out))
        ((and (not logical) (or (eq comp :up) (eq comp :back))) (write-string ".." out))
        ((eq comp :wild) (write-char #\* out))
        ((eq comp :wild-inferiors) (write-string "**" out)))
      (write-char (if logical #\; #\/) out))))

(defun directory-namestring (pathspec)
  (let ((p (pathname pathspec)))
    (with-output-to-string (out)
      (%write-directory-namestring (%obj-ref p 2) (stringp (%obj-ref p 0)) out))))

(defun %write-file-namestring (name type out)
  (cond
    ((stringp name) (write-string name out))
    ((eq name :wild) (write-char #\* out)))
  (when (and type (not (eq type :unspecific)))
    (write-char #\. out)
    (cond
      ((stringp type) (write-string type out))
      ((eq type :wild) (write-char #\* out)))))

(defun file-namestring (pathspec)
  (let ((p (pathname pathspec)))
    (with-output-to-string (out)
      (%write-file-namestring (%obj-ref p 3) (%obj-ref p 4) out))))

(defun host-namestring (pathspec)
  (let ((h (pathname-host (pathname pathspec))))
    (if (stringp h) h "")))

(defun %base-physical-namestring (p)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((dir (%obj-ref p 2))
         (name (%obj-ref p 3))
         (type (%obj-ref p 4))
         (root (and (consp dir) (eq (car dir) :absolute)))
         (dot (and type (not (eq type :unspecific))))
         (len (+ (if root 1 0) (if dot 1 0))))
    (declare (fixnum len))
    (unless (or (null dir) (consp dir)) (return-from %base-physical-namestring nil))
    (flet ((size (component)
             (cond ((simple-base-string-p component) (%hdr-data component))
                   ((or (null component) (eq component :unspecific)) 0)
                   (t (return-from %base-physical-namestring nil)))))
      (incf len (the fixnum (size name)))
      (incf len (the fixnum (size type)))
      (do ((tail (cdr dir) (cdr tail))) ((null tail))
        (unless (and (consp tail) (simple-base-string-p (car tail)))
          (return-from %base-physical-namestring nil))
        (incf len (+ 1 (the fixnum (%hdr-data (car tail)))))))
    (let ((out (if (<= len 4096) (%alloc-base-string-for-overwrite len)
                   (%alloc-vec 9 len 1)))
          (pos 0))
      (declare (fixnum pos))
      (flet ((emit (component)
               (let ((n (the fixnum (%hdr-data component))))
                 (%rt-call 63 out pos component 0 n)
                 (incf pos n))))
        (when root (%raw-u8-set out 0 47) (incf pos))
        (dolist (component (cdr dir))
          (emit component)
          (%raw-u8-set out pos 47)
          (incf pos))
        (unless (or (null name) (eq name :unspecific)) (emit name))
        (when dot
          (%raw-u8-set out pos 46)
          (incf pos)
          (emit type)))
      out)))

(defun namestring (pathspec)
  (if (stringp pathspec)
      pathspec
      (let* ((p (pathname pathspec))
             (h (%obj-ref p 0))
             (logical (stringp h)))
        (unless logical
          (let ((base (%base-physical-namestring p)))
            (when base (return-from namestring base))))
        (with-output-to-string (out)
          (when logical
            (write-string h out)
            (write-char #\: out))
          (%write-directory-namestring (%obj-ref p 2) logical out)
          (let ((start (when logical (%string-out-length out))))
            (%write-file-namestring (%obj-ref p 3) (%obj-ref p 4) out)
            (when logical
              (let ((v (%obj-ref p 5)))
                (when (and v (not (eq v :unspecific)) (> (%string-out-length out) start))
                  (write-char #\. out)
                  (cond
                    ((eq v :wild) (write-char #\* out))
                    ((eq v :newest) (write-string "NEWEST" out))
                    ((integerp v) (princ v out)))))))))))

(defun enough-namestring (pathspec &optional (defaults *default-pathname-defaults*))
  (let* ((p (pathname pathspec))
         (d (pathname defaults))
         (pdir (pathname-directory p))
         (ddir (pathname-directory d)))
    (if (and pdir ddir (eq (car pdir) (car ddir))
             (equalp (pathname-host p) (pathname-host d)))
        (let ((pc (cdr pdir))
              (dc (cdr ddir)))
          ;; Strip matching directory prefix if defaults dir is a prefix of p dir
          (let ((prefix-match t)
                (p-rem pc)
                (d-rem dc))
            (tagbody
             lp
               (when (null d-rem) (go dn))
               (when (or (null p-rem) (not (equal (car p-rem) (car d-rem))))
                 (setq prefix-match nil)
                 (go dn))
               (setq p-rem (cdr p-rem) d-rem (cdr d-rem))
               (go lp)
             dn)
            (if prefix-match
                (namestring
                 (%alloc-pathname nil nil
                                  (when p-rem (cons :relative p-rem))
                                  (pathname-name p)
                                  (pathname-type p)
                                  (pathname-version p)))
                (namestring p))))
        (namestring p))))

(defun merge-pathnames (pathspec &optional (default-pathname *default-pathname-defaults*)
                                           (default-version :newest))
  (let* ((p (pathname pathspec))
         (d (pathname default-pathname))
         (pdir (%obj-ref p 2))
         (ddir (%obj-ref d 2))
         (name (%obj-ref p 3))
         (mdir (cond
                 ((null pdir) ddir)
                 ((and (eq (car pdir) :relative) ddir)
                  (append ddir (cdr pdir)))
                 (t pdir))))
    (%alloc-pathname
     (or (%obj-ref p 0) (%obj-ref d 0))
     (or (%obj-ref p 1) (%obj-ref d 1))
     mdir
     (or name (%obj-ref d 3))
     (or (%obj-ref p 4) (%obj-ref d 4))
     (or (%obj-ref p 5) (and (null name) (%obj-ref d 5)) default-version))))

(defun %wild-string-p (x)
  (and (stringp x) (not (null (position #\* x)))))

(defun wild-pathname-p (pathspec &optional field-key)
  (let ((p (pathname pathspec)))
    (flet ((wild-p (x) (or (eq x :wild) (eq x :wild-inferiors) (%wild-string-p x))))
      (case field-key
        (:host (wild-p (pathname-host p)))
        (:device (wild-p (pathname-device p)))
        (:directory (not (null (some #'wild-p (pathname-directory p)))))
        (:name (wild-p (pathname-name p)))
        (:type (wild-p (pathname-type p)))
        (:version (wild-p (pathname-version p)))
        ((nil) (or (wild-p (pathname-host p))
                   (wild-p (pathname-device p))
                   (wild-p (pathname-name p))
                   (wild-p (pathname-type p))
                   (wild-p (pathname-version p))
                   (not (null (some #'wild-p (pathname-directory p))))))
        (otherwise (error "WILD-PATHNAME-P: invalid field-key ~S" field-key))))))

;;; ============================================================================
;;; Wildcard Matching & Translation (PATHNAME-MATCH-P & TRANSLATE-PATHNAME)
;;; ============================================================================

(defmacro %define-wild-string-matcher (name ref length star)
  `(defun ,name (str pat si pi-index capture case-insensitive)
     (declare (optimize (speed 3) (safety 0)) (fixnum si pi-index))
     (let ((slen (,length str)) (plen (,length pat)))
       (declare (fixnum slen plen))
       (tagbody
        next
          (when (= pi-index plen)
            (return-from ,name (values (= si slen) nil)))
          (let ((p (,ref pat pi-index)))
            (incf pi-index)
            (when (eq p ,star)
              (when (= pi-index plen)
                (return-from ,name (values t (when capture (list (subseq str si slen))))))
              (do ((k si (1+ k))) ((> k slen) (return-from ,name (values nil nil)))
                (declare (fixnum k))
                (multiple-value-bind (ok caps) (,name str pat k pi-index capture case-insensitive)
                  (when ok
                    (return-from ,name (values t (when capture (cons (subseq str si k) caps))))))))
            (when (< si slen)
              (let ((s (,ref str si)))
                (when ,(if (eq ref 'char) '(or (eq s p) (and case-insensitive (char-equal s p))) '(eq s p))
                  (incf si)
                  (go next))))))
       (values nil nil))))

(%define-wild-string-matcher %wild-match-base %raw-u8-ref %hdr-data 42)
(%define-wild-string-matcher %wild-match-characters char length #\*)

(defun %wild-str-match (str pat case-insensitive capture)
  (if (and (not case-insensitive) (simple-base-string-p str) (simple-base-string-p pat))
      (%wild-match-base str pat 0 0 capture nil)
      (%wild-match-characters str pat 0 0 capture case-insensitive)))

(defun %wild-comp-match (src pat &optional case-insensitive capture)
  (cond
    ((or (null pat) (eq pat :wild))
     (values t (when capture (list src))))
    ((eq pat :unspecific)
     (values (or (null src) (eq src :unspecific)) nil))
    ((stringp pat)
     (if (stringp src)
         (%wild-str-match src pat case-insensitive capture)
         (values nil nil)))
    (t (values (equal src pat) nil))))

(defun %wild-dir-match (sdir pdir &optional case-insensitive capture)
  (cond
    ((null pdir) (values t (when capture (list (cdr sdir)))))
    ((null sdir)
     (if (and (consp pdir) (equal (cdr pdir) '(:wild-inferiors)))
         (values t (when capture (list nil)))
         (values nil nil)))
    ((not (eq (car sdir) (car pdir)))
     (values nil nil))
    (t
     (labels ((match-seq (sc pc)
                (cond
                  ((null pc) (values (null sc) nil))
                  ((eq (car pc) :wild-inferiors)
                   (if (null (cdr pc))
                       (values t (when capture (list sc)))
                       (do ((rem sc (cdr rem))
                            (n 0 (1+ n)))
                           (nil)
                         (multiple-value-bind (ok caps) (match-seq rem (cdr pc))
                           (when ok
                             (return (values t (when capture (cons (subseq sc 0 n) caps))))))
                         (unless rem (return (values nil nil))))))
                  ((null sc) (values nil nil))
                  (t
                   (multiple-value-bind (ok caps)
                       (%wild-comp-match (car sc) (car pc) case-insensitive capture)
                     (if ok
                         (multiple-value-bind (rest-ok rest-caps) (match-seq (cdr sc) (cdr pc))
                           (values rest-ok (when (and capture rest-ok) (nconc caps rest-caps))))
                         (values nil nil)))))))
       (match-seq (cdr sdir) (cdr pdir))))))

(defun pathname-match-p (pathspec wildcard)
  (let* ((s (pathname pathspec))
         (w (pathname wildcard))
         (sh (%obj-ref s 0))
         (wh (%obj-ref w 0))
         (ci (or (stringp sh) (stringp wh))))
    (and (%wild-comp-match sh wh t nil)
         (%wild-comp-match (%obj-ref s 1) (%obj-ref w 1) ci nil)
         (%wild-dir-match (%obj-ref s 2) (%obj-ref w 2) ci nil)
         (%wild-comp-match (%obj-ref s 3) (%obj-ref w 3) ci nil)
         (%wild-comp-match (%obj-ref s 4) (%obj-ref w 4) ci nil)
         (%wild-comp-match (%obj-ref s 5) (%obj-ref w 5) ci nil)
         t)))

(defun %apply-base-str-caps (pat caps)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((pn (%hdr-data pat)) (n pn) (rest caps))
    (declare (fixnum pn n))
    (dotimes (i pn)
      (when (= (%raw-u8-ref pat i) 42)
        (decf n)
        (let ((part (pop rest)))
          (when (stringp part)
            (unless (simple-base-string-p part) (return-from %apply-base-str-caps nil))
            (incf n (the fixnum (%hdr-data part)))))))
    (let ((out (if (<= n 4096) (%alloc-base-string-for-overwrite n) (%alloc-vec 9 n 1)))
          (pos 0))
      (declare (fixnum pos))
      (dotimes (i pn out)
        (let ((c (%raw-u8-ref pat i)))
          (if (= c 42)
              (let ((part (pop caps)))
                (when (simple-base-string-p part)
                  (let ((len (the fixnum (%hdr-data part))))
                    (%rt-call 63 out pos part 0 len)
                    (incf pos len))))
              (progn (%raw-u8-set out pos c) (incf pos))))))))

(defun %apply-str-caps (pat caps downcase)
  (when (and (not downcase) (simple-base-string-p pat))
    (let ((out (%apply-base-str-caps pat caps)))
      (when out (return-from %apply-str-caps out))))
  (with-output-to-string (out)
    (let ((rem caps))
      (dotimes (i (length pat))
        (let ((ch (char pat i)))
          (if (char= ch #\*)
              (let ((c (pop rem)))
                (when (stringp c)
                  (write-string (if downcase (string-downcase c) c) out)))
              (write-char ch out)))))))

(defun %translate-comp (src from to caps downcase)
  (declare (ignore from))
  (cond
    ((or (null to) (eq to :wild))
     (if (and downcase (stringp src)) (string-downcase src) src))
    ((and (stringp to) (%wild-string-p to))
     (%apply-str-caps to caps downcase))
    (t to)))

(defun %translate-dir (sdir fdir tdir caps downcase)
  (declare (ignore sdir fdir))
  (cond
    ((null tdir) nil)
    (t
     (let ((rem caps)
           (out nil))
       (dolist (el (cdr tdir))
         (cond
           ((eq el :wild-inferiors)
            (let ((c (pop rem)))
              (if (listp c)
                  (dolist (item c)
                    (push (if (and downcase (stringp item)) (string-downcase item) item) out))
                  (when c
                    (push (if (and downcase (stringp c)) (string-downcase c) c) out)))))
           ((eq el :wild)
            (let ((c (pop rem)))
              (cond
                ((listp c)
                 (dolist (item c)
                   (push (if (and downcase (stringp item)) (string-downcase item) item) out)))
                (c
                 (push (if (and downcase (stringp c)) (string-downcase c) c) out)))))
           ((and (stringp el) (%wild-string-p el))
            (let ((nstars (count #\* el))
                  (scaps nil))
              (dotimes (i nstars) (push (pop rem) scaps))
              (push (%apply-str-caps el (nreverse scaps) downcase) out)))
           (t (push el out))))
       (cons (car tdir) (nreverse out))))))

(defun translate-pathname (source from-wildcard to-wildcard &key)
  (let* ((s (pathname source))
         (fw (pathname from-wildcard))
         (tw (pathname to-wildcard))
         (source-logical (stringp (%obj-ref s 0)))
         (logical-to-phys (and source-logical (not (stringp (%obj-ref tw 0)))))
         (ci (or source-logical (stringp (%obj-ref fw 0)))))
    (multiple-value-bind (dok dcaps) (%wild-dir-match (%obj-ref s 2) (%obj-ref fw 2) ci t)
      (unless dok
        (error "TRANSLATE-PATHNAME: ~S does not match ~S" s fw))
      (multiple-value-bind (nok ncaps) (%wild-comp-match (%obj-ref s 3) (%obj-ref fw 3) ci t)
        (unless nok
          (error "TRANSLATE-PATHNAME: ~S does not match ~S" s fw))
        (multiple-value-bind (tok tcaps) (%wild-comp-match (%obj-ref s 4) (%obj-ref fw 4) ci t)
          (unless tok
            (error "TRANSLATE-PATHNAME: ~S does not match ~S" s fw))
          (multiple-value-bind (vok vcaps) (%wild-comp-match (%obj-ref s 5) (%obj-ref fw 5) ci t)
            (unless vok
              (error "TRANSLATE-PATHNAME: ~S does not match ~S" s fw))
            (%alloc-pathname
             (%obj-ref tw 0)
             (%obj-ref tw 1)
             (%translate-dir (%obj-ref s 2) (%obj-ref fw 2) (%obj-ref tw 2) dcaps logical-to-phys)
             (%translate-comp (%obj-ref s 3) (%obj-ref fw 3) (%obj-ref tw 3) ncaps logical-to-phys)
             (%translate-comp (%obj-ref s 4) (%obj-ref fw 4) (%obj-ref tw 4) tcaps logical-to-phys)
             (%translate-comp (%obj-ref s 5) (%obj-ref fw 5) (%obj-ref tw 5) vcaps logical-to-phys))))))))

(defun translate-logical-pathname (pathspec &key)
  (let ((p (pathname pathspec)))
    (if (not (stringp (pathname-host p)))
        p
        (let ((rules (logical-pathname-translations (pathname-host p))))
          (dolist (rule rules)
            (when (pathname-match-p p (first rule))
              (let ((res (translate-pathname p (first rule) (second rule))))
                (return-from translate-logical-pathname
                  (if (stringp (pathname-host res))
                      (translate-logical-pathname res)
                      res)))))
          (error 'file-error :pathname p)))))

;;; ============================================================================
;;; File System Operations (via POSIX rt_table hooks!)
;;; ============================================================================

(defun %physical-namestring (pathspec)
  (let ((p (merge-pathnames pathspec)))
    (when (stringp (pathname-host p))
      (setq p (translate-logical-pathname p)))
    (namestring p)))

(defun %check-non-wild-pathname (pathspec)
  (let ((p (pathname pathspec)))
    (when (wild-pathname-p p)
      (error 'file-error :pathname p))
    p))

(defun probe-file (pathspec)
  (%check-non-wild-pathname pathspec)
  (let* ((ns (%physical-namestring pathspec))
         (st (%rt-call 43 ns))) ; RT_OS_STAT
    (when st
      (let* ((real (or (%rt-call 51 ns) ns)) ; RT_OS_REALPATH
             (is-dir (svref st 1)))
        (pathname
         (if (and is-dir (> (length real) 0)
                  (not (char= (char real (- (length real) 1)) #\/)))
             (%concatenate-two-strings real "/")
             real))))))

(defun truename (pathspec)
  (let* ((orig (%check-non-wild-pathname pathspec))
         (p (probe-file orig)))
    (if p p (error 'file-error :pathname orig))))

(defun delete-file (filespec)
  (let* ((p (merge-pathnames (%check-non-wild-pathname filespec)))
         (ns (%physical-namestring p))
         (r (if (and (pathname-directory p) (null (pathname-name p)) (null (pathname-type p)))
                (%rt-call 69 ns)   ; RT_OS_RMDIR
                (%rt-call 44 ns)))) ; RT_OS_UNLINK
    (when (< r 0)
      (error 'file-error :pathname p))
    t))

(defun rename-file (filespec new-name)
  (let* ((old-p (merge-pathnames (%check-non-wild-pathname filespec)))
         (new-p (merge-pathnames (%check-non-wild-pathname new-name) old-p))
         (old-ns (%physical-namestring old-p))
         (new-ns (%physical-namestring new-p))
         (old-true (or (probe-file old-ns) old-p))
         (r (%rt-call 45 old-ns new-ns))) ; RT_OS_RENAME
    (when (< r 0)
      (error 'file-error :pathname old-p))
    (values new-p old-true (or (probe-file new-ns) new-p))))

(defun file-write-date (pathspec)
  (let* ((orig (%check-non-wild-pathname pathspec))
         (ns (%physical-namestring orig))
         (st (%rt-call 43 ns)))
    (unless st
      (error 'file-error :pathname orig))
    ;; Convert Unix epoch (1970) to CL Universal Time (1900): +2208988800
    (+ (svref st 3) 2208988800)))

(defun file-author (pathspec)
  (let* ((orig (%check-non-wild-pathname pathspec))
         (ns (%physical-namestring orig))
         (st (%rt-call 43 ns)))
    (unless st
      (error 'file-error :pathname orig))
    nil))

(defun ensure-directories-exist (pathspec &key verbose)
  (let* ((orig (%check-non-wild-pathname pathspec))
         (p (let ((mp (merge-pathnames orig)))
              (if (stringp (pathname-host mp)) (translate-logical-pathname mp) mp)))
         (dir (pathname-directory p))
         (created nil))
    (when dir
      (let ((prefix (if (eq (car dir) :absolute) "/" "")))
        (dolist (comp (cdr dir))
          (when (stringp comp)
            (setq prefix (%concatenate-two-strings prefix comp))
            (unless (%rt-call 43 prefix)
              (when (= (%rt-call 46 prefix #o755) 0)
                (setq created t)
                (when verbose
                  (format t "~&; Creating directory: ~A~%" prefix))))
            (setq prefix (%concatenate-two-strings prefix "/"))))))
    (values pathspec created)))

(defun %readdir-entries (dir-str)
  (let ((dh (%rt-call 48 dir-str)) ; RT_OS_OPENDIR
        (entries nil))
    (when dh
      (unwind-protect
           (tagbody
            lp
              (let ((ent (%rt-call 49 dh))) ; RT_OS_READDIR
                (when (null ent) (go dn))
                (unless (or (string= ent ".") (string= ent ".."))
                  (push ent entries))
                (go lp))
            dn)
        (%rt-call 50 dh))) ; RT_OS_CLOSEDIR
    (nreverse entries)))

(defun %directory-match-leaf (dir-ns want-name want-type acc)
  (let* ((dir-str (if (= (length dir-ns) 0) "." dir-ns))
         (entries (%readdir-entries dir-str)))
    (dolist (ent entries acc)
      (let* ((full (%concatenate-two-strings dir-ns ent))
             (st (%rt-call 43 full))
             (is-dir (and st (svref st 1))))
        (cond
          ;; Directory-only search (name=nil and type=nil)
          ((and (null want-name) (null want-type))
           (when is-dir
             (let ((dp (probe-file full)))
               (when dp (push dp acc)))))
          (t
           (let* ((ep (pathname full))
                  (ename (pathname-name ep))
                  (etype (pathname-type ep))
                  (name-ok (or (null want-name)
                               (eq want-name :wild)
                               (values (%wild-comp-match ename want-name))))
                  (type-ok (or (eq want-type :wild)
                               (and (null want-type) (null etype))
                               (and (eq want-type :unspecific) (null etype))
                               (values (%wild-comp-match etype want-type)))))
             (when (and name-ok type-ok)
               (let ((tp (probe-file full)))
                 (when tp (push tp acc)))))))))))

(defun %directory-walk (prefix-str rem-dir want-name want-type acc)
  (cond
    ((null rem-dir)
     (if (and (null want-name) (null want-type))
         (let ((p (probe-file (if (= (length prefix-str) 0) "." prefix-str))))
           (if p (cons p acc) acc))
         (%directory-match-leaf prefix-str want-name want-type acc)))
    ((eq (car rem-dir) :wild-inferiors)
     ;; Match 0 levels here, then recurse into every subdirectory
     (setq acc (%directory-walk prefix-str (cdr rem-dir) want-name want-type acc))
     (let* ((dir-str (if (= (length prefix-str) 0) "." prefix-str))
            (entries (%readdir-entries dir-str)))
       (dolist (ent entries acc)
         (let* ((full (%concatenate-two-strings prefix-str ent))
                (st (%rt-call 43 full)))
           (when (and st (svref st 1))
             (setq acc (%directory-walk (%concatenate-two-strings full "/")
                                        rem-dir want-name want-type acc)))))))
    ((or (eq (car rem-dir) :wild) (%wild-string-p (car rem-dir)))
     (let* ((pat (car rem-dir))
            (dir-str (if (= (length prefix-str) 0) "." prefix-str))
            (entries (%readdir-entries dir-str)))
       (dolist (ent entries acc)
         (when (values (%wild-comp-match ent pat))
           (let* ((full (%concatenate-two-strings prefix-str ent))
                  (st (%rt-call 43 full)))
             (when (and st (svref st 1))
               (setq acc (%directory-walk (%concatenate-two-strings full "/")
                                          (cdr rem-dir) want-name want-type acc))))))))
    (t
     (let ((comp (car rem-dir)))
       (let ((next-prefix
               (cond
                 ((stringp comp) (%concatenate-two-strings prefix-str (%concatenate-two-strings comp "/")))
                 ((or (eq comp :up) (eq comp :back)) (%concatenate-two-strings prefix-str "../"))
                 (t prefix-str))))
         (%directory-walk next-prefix (cdr rem-dir) want-name want-type acc))))))

(defun %validate-pathname-directory-for-fs (p)
  (let ((dir (pathname-directory p)))
    (when (consp dir)
      (let ((head (car dir))
            (comps (cdr dir)))
        (when (and (eq head :absolute)
                   (consp comps)
                   (or (eq (car comps) :up) (eq (car comps) :back)))
          (error 'file-error :pathname p))
        (let ((cur comps))
          (tagbody
           lp
             (when (null cur) (go dn))
             (when (and (eq (car cur) :wild-inferiors)
                        (consp (cdr cur))
                        (or (eq (car (cdr cur)) :up) (eq (car (cdr cur)) :back)))
               (error 'file-error :pathname p))
             (setq cur (cdr cur))
             (go lp)
           dn))))))

(defun directory (pathspec &key)
  (let ((p (merge-pathnames pathspec)))
    (when (stringp (pathname-host p))
      (setq p (translate-logical-pathname p)))
    (%validate-pathname-directory-for-fs p)
    (let* ((dir (pathname-directory p))
           (prefix (if (and dir (eq (car dir) :absolute)) "/" ""))
           (rem (when dir (cdr dir)))
           (want-name (pathname-name p))
           (want-type (pathname-type p)))
      (nreverse (%directory-walk prefix rem want-name want-type nil)))))

(defun user-homedir-pathname (&optional host)
  (declare (ignore host))
  (let ((h (%rt-call 52 "HOME"))) ; RT_OS_GETENV
    (if h
        (pathname (%concatenate-two-strings h "/"))
        (pathname "/"))))

(defun %getcwd-pathname ()
  (let ((cwd (%rt-call 47))) ; RT_OS_GETCWD
    (if cwd
        (pathname (%concatenate-two-strings cwd "/"))
        (pathname "/"))))
