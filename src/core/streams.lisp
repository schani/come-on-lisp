;;;; Come On Lisp — Complete ANSI Streams & I/O
;;;; Buffered POSIX fd streams, string streams, composite streams, binary & char I/O

(in-package #:cl-user)

;;; ============================================================================
;;; Stream Object Layout (WT_STREAM = 23, 12 Lisp slots)
;;;   0: kind          (:fd :string-in :string-out :synonym :broadcast :concatenated :echo :two-way)
;;;   1: direction     (:input :output :io)
;;;   2: element-type  (character or (unsigned-byte 8))
;;;   3: open-p        (t or nil)
;;;   4: fd            (fixnum fd or nil)
;;;   5: buf           (u8 vector for fd, string for string-in, adjustable string for string-out)
;;;   6: pos           (fixnum read/write cursor in buf)
;;;   7: end           (fixnum valid end in buf)
;;;   8: unread        (character or nil)
;;;   9: col           (fixnum current output column)
;;;  10: pathname      (pathname/string or nil)
;;;  11: extra         (aux data for composite streams)
;;; ============================================================================

(defconstant +stream-buf-size+ 16384)

(defun %alloc-stream (kind direction element-type fd buf pos end pathname extra)
  (let ((s (%alloc-vec 23 12 8)))
    (%obj-set s 0 kind)
    (%obj-set s 1 direction)
    (%obj-set s 2 element-type)
    (%obj-set s 3 t)
    (%obj-set s 4 fd)
    (%obj-set s 5 buf)
    (%obj-set s 6 pos)
    (%obj-set s 7 end)
    (%obj-set s 8 nil)
    (%obj-set s 9 0)
    (%obj-set s 10 pathname)
    (%obj-set s 11 extra)
    s))

(defun %stream-kind (s)         (%obj-ref s 0))
(defun %stream-dir (s)          (%obj-ref s 1))
(defun %stream-elem-type (s)    (%obj-ref s 2))
(defun %stream-open-p (s)       (%obj-ref s 3))
(defun %stream-fd (s)           (%obj-ref s 4))
(defun %stream-buf (s)          (%obj-ref s 5))
(defun %stream-pos (s)          (%obj-ref s 6))
(defun %stream-end (s)          (%obj-ref s 7))
(defun %stream-unread (s)       (%obj-ref s 8))
(defun %stream-col (s)          (%obj-ref s 9))
(defun %stream-pathname (s)     (%obj-ref s 10))
(defun %stream-extra (s)        (%obj-ref s 11))

(defun %set-stream-open-p (s v) (%obj-set s 3 v))
(defun %set-stream-buf (s v)    (%obj-set s 5 v))
(defun %set-stream-pos (s v)    (%obj-set s 6 v))
(defun %set-stream-end (s v)    (%obj-set s 7 v))
(defun %set-stream-unread (s v) (%obj-set s 8 v))
(defun %set-stream-col (s v)    (%obj-set s 9 v))
(defun %set-stream-extra (s v)  (%obj-set s 11 v))

;;; ============================================================================
;;; Standard Stream Variables & Constructors
;;; ============================================================================

(defun %make-fd-stream (fd direction &key (element-type 'character) pathname)
  (let ((buf (%alloc-vec 19 +stream-buf-size+ 1)))
    (%alloc-stream :fd direction element-type fd buf 0 0 pathname nil)))

(defun make-synonym-stream (symbol)
  (%alloc-stream :synonym :io 't nil nil 0 0 nil symbol))

(defun synonym-stream-symbol (s) (%stream-extra s))

(defun make-broadcast-stream (&rest streams)
  (dolist (s streams)
    (unless (and (streamp s) (output-stream-p s))
      (%type-error s 'stream)))
  (%alloc-stream :broadcast :output 't nil nil 0 0 nil (copy-list streams)))

(defun broadcast-stream-streams (s)
  (unless (and (%otherp-wt s 23) (eq (%stream-kind s) :broadcast))
    (%type-error s 'broadcast-stream))
  (%stream-extra s))

(defun make-concatenated-stream (&rest streams)
  (dolist (s streams)
    (unless (and (streamp s) (input-stream-p s))
      (%type-error s 'stream)))
  (%alloc-stream :concatenated :input 't nil nil 0 0 nil (copy-list streams)))

(defun concatenated-stream-streams (s)
  (unless (and (%otherp-wt s 23) (eq (%stream-kind s) :concatenated))
    (%type-error s 'concatenated-stream))
  (%stream-extra s))

(defun make-echo-stream (input-stream output-stream)
  (unless (and (streamp input-stream) (input-stream-p input-stream))
    (%type-error input-stream 'stream))
  (unless (and (streamp output-stream) (output-stream-p output-stream))
    (%type-error output-stream 'stream))
  (%alloc-stream :echo :io 't nil nil 0 0 nil (cons input-stream output-stream)))

(defun echo-stream-input-stream (s)
  (unless (and (%otherp-wt s 23) (eq (%stream-kind s) :echo))
    (%type-error s 'echo-stream))
  (car (%stream-extra s)))

(defun echo-stream-output-stream (s)
  (unless (and (%otherp-wt s 23) (eq (%stream-kind s) :echo))
    (%type-error s 'echo-stream))
  (cdr (%stream-extra s)))

(defun make-two-way-stream (input-stream output-stream)
  (unless (and (streamp input-stream) (input-stream-p input-stream))
    (%type-error input-stream 'stream))
  (unless (and (streamp output-stream) (output-stream-p output-stream))
    (%type-error output-stream 'stream))
  (%alloc-stream :two-way :io 't nil nil 0 0 nil (cons input-stream output-stream)))

(defun two-way-stream-input-stream (s)
  (unless (and (%otherp-wt s 23) (eq (%stream-kind s) :two-way))
    (%type-error s 'two-way-stream))
  (car (%stream-extra s)))

(defun two-way-stream-output-stream (s)
  (unless (and (%otherp-wt s 23) (eq (%stream-kind s) :two-way))
    (%type-error s 'two-way-stream))
  (cdr (%stream-extra s)))

(defvar *standard-input*  (%make-fd-stream 0 :input))
(defvar *standard-output* (%make-fd-stream 1 :output))
(defvar *error-output*    (%make-fd-stream 2 :output))
(defvar *trace-output*    (make-synonym-stream '*error-output*))
(defvar *terminal-io*     (make-two-way-stream *standard-input* *standard-output*))
(defvar *query-io*        (make-synonym-stream '*terminal-io*))
(defvar *debug-io*        (make-synonym-stream '*terminal-io*))

(defvar *gray-stream-op-hook* nil) ; Installed by gray-streams.lisp

(defun %gray-call (op stream &optional a1 a2 a3)
  (if *gray-stream-op-hook*
      (funcall *gray-stream-op-hook* op stream a1 a2 a3)
      (error "Unsupported stream ~S for ~S" stream op)))

(defun %resolve-in-stream (s)
  (declare (optimize (speed 3) (safety 0)))
  (cond
    ((null s) *standard-input*)
    ((eq s t) *terminal-io*)
    ((%otherp-wt s 23)
     (let ((k (%obj-ref s 0)))
       (cond
         ((eq k :fd) s)
         ((eq k :string-in) s)
         ((eq k :synonym) (%resolve-in-stream (symbol-value (%obj-ref s 11))))
         ((eq k :two-way) (%resolve-in-stream (car (%obj-ref s 11))))
         (t s))))
    ((streamp s) s)
    (t (error "Not an input stream designator: ~S" s))))

(defun %resolve-out-stream (s)
  (cond
    ((null s) *standard-output*)
    ((eq s t) *terminal-io*)
    ((%otherp-wt s 23)
     (let ((k (%stream-kind s)))
       (cond
         ((eq k :synonym) (%resolve-out-stream (symbol-value (%stream-extra s))))
         ((eq k :two-way) (%resolve-out-stream (cdr (%stream-extra s))))
         ((eq k :echo) (%resolve-out-stream (cdr (%stream-extra s))))
         (t s))))
    ((streamp s) s)
    (t (error "Not an output stream designator: ~S" s))))

;;; ============================================================================
;;; Stream Predicates
;;; ============================================================================

(defun open-stream-p (stream)
  (unless (streamp stream) (%type-error stream 'stream))
  (if (%otherp-wt stream 23)
      (%stream-open-p stream)
      (%gray-call :open-stream-p stream)))

(defun input-stream-p (stream)
  (unless (streamp stream) (%type-error stream 'stream))
  (if (%otherp-wt stream 23)
      (let ((k (%stream-kind stream)))
        (cond
          ((eq k :synonym) (input-stream-p (symbol-value (%stream-extra stream))))
          ((or (eq k :two-way) (eq k :echo)) t)
          (t (let ((d (%stream-dir stream)))
               (or (eq d :input) (eq d :io))))))
      (%gray-call :input-stream-p stream)))

(defun output-stream-p (stream)
  (unless (streamp stream) (%type-error stream 'stream))
  (if (%otherp-wt stream 23)
      (let ((k (%stream-kind stream)))
        (cond
          ((eq k :synonym) (output-stream-p (symbol-value (%stream-extra stream))))
          ((or (eq k :two-way) (eq k :echo) (eq k :broadcast)) t)
          (t (let ((d (%stream-dir stream)))
               (or (eq d :output) (eq d :io))))))
      (%gray-call :output-stream-p stream)))

(defun interactive-stream-p (stream)
  (unless (streamp stream) (%type-error stream 'stream))
  (if (%otherp-wt stream 23)
      (and (eq (%stream-kind stream) :fd)
           (let ((fd (%stream-fd stream)))
             (and (fixnump fd) (>= fd 0) (not (null (%rt-call 74 fd))))))
      (%gray-call :interactive-stream-p stream)))

(defun stream-element-type (stream)
  (unless (streamp stream) (error "Not a stream: ~S" stream))
  (if (%otherp-wt stream 23)
      (if (eq (%stream-kind stream) :synonym)
          (stream-element-type (symbol-value (%stream-extra stream)))
          (%stream-elem-type stream))
      (%gray-call :stream-element-type stream)))

(defun stream-external-format (stream)
  (declare (ignore stream))
  :utf-8)

;;; ============================================================================
;;; String Streams
;;; ============================================================================

(defun make-string-input-stream (string &optional (start 0) end)
  (let* ((wt (%widetag-of string))
         (s (if (or (= wt 9) (= wt 10))
                string
                (let* ((n (length string))
                       (u (make-string n :element-type 'character)))
                  (dotimes (i n u) (setf (char u i) (char string i))))))
         (len (length s))
         (e (if end end len)))
    (%alloc-stream :string-in :input 'character nil s start e nil nil)))

(defun make-string-output-stream (&key (element-type 'character))
  (let* ((et (if (or (eq element-type 'base-char) (eq element-type 'standard-char))
                 'base-char 'character))
         (buf (make-array 64 :element-type et :fill-pointer 0 :adjustable t)))
    (%alloc-stream :string-out :output et nil buf 0 0 nil nil)))

(defun get-output-stream-string (stream)
  (unless (and (%otherp-wt stream 23) (eq (%stream-kind stream) :string-out))
    (error "GET-OUTPUT-STREAM-STRING: expected string output stream, got ~S" stream))
  (let* ((buf (%stream-buf stream))
         (len (fill-pointer buf))
         (all-base t))
    (dotimes (i len)
      (when (>= (%unbox-char (char buf i)) 256)
        (setq all-base nil)
        (return)))
    (let ((res (if all-base
                   (%alloc-vec 9 len 1)
                   (%alloc-vec 10 len 4))))
      (if all-base
          (dotimes (i len) (%raw-u8-set res i (%unbox-char (char buf i))))
          (dotimes (i len) (%raw-u32-set res i (%unbox-char (char buf i)))))
      (setf (fill-pointer buf) 0)
      (%set-stream-col stream 0)
      res)))

(defmacro with-input-from-string ((var string &key index (start 0) end) &body body)
  (multiple-value-bind (decls doc forms) (%split-decls body)
    (declare (ignore doc))
    (if index
        `(let ((,var (make-string-input-stream ,string ,start ,end)))
           ,@decls
           (unwind-protect
                (multiple-value-prog1 (progn ,@forms)
                  (setf ,index (%stream-pos ,var)))
             (close ,var)))
        `(let ((,var (make-string-input-stream ,string ,start ,end)))
           ,@decls
           (unwind-protect (progn ,@forms)
             (close ,var))))))

(defmacro with-output-to-string ((var &optional string-form &key (element-type ''character)) &body body)
  (multiple-value-bind (decls doc forms) (%split-decls body)
    (declare (ignore doc))
    (if string-form
        `(let ((,var (%alloc-stream :string-out :output ,element-type nil ,string-form 0 0 nil nil)))
           ,@decls
           (unwind-protect (progn ,@forms)
             (close ,var)))
        `(let ((,var (make-string-output-stream :element-type ,element-type)))
           ,@decls
           (unwind-protect
                (progn ,@forms
                       (get-output-stream-string ,var))
             (close ,var))))))

;;; ============================================================================
;;; Low-Level Buffered FD Flush & Refill
;;; ============================================================================

(defun %fd-flush (s)
  (when (and (eq (%stream-kind s) :fd)
             (or (eq (%stream-dir s) :output) (eq (%stream-dir s) :io)))
    (let ((pos (%stream-pos s)))
      (when (> pos 0)
        (let ((fd (%stream-fd s))
              (buf (%stream-buf s))
              (written 0))
          (tagbody
           lp
             (when (>= written pos) (go dn))
             (let ((n (%rt-call 40 fd buf written (- pos written))))
               (when (<= n 0) (go dn))
               (setq written (+ written n)))
             (go lp)
           dn)
          (%set-stream-pos s 0))))))

(defun %fd-refill (s)
  (let* ((fd (%stream-fd s))
         (buf (%stream-buf s))
         (n (%rt-call 39 fd buf 0 +stream-buf-size+)))
    (%set-stream-pos s 0)
    (if (> n 0)
        (progn (%set-stream-end s n) t)
        (progn (%set-stream-end s 0) nil))))

(defun %fd-write-byte (s b)
  (let ((pos (%stream-pos s))
        (buf (%stream-buf s)))
    (%raw-u8-set buf pos (logand b #xFF))
    (setq pos (+ pos 1))
    (%set-stream-pos s pos)
    (when (or (>= pos +stream-buf-size+)
              (and (= b 10) (let ((fd (%stream-fd s))) (or (= fd 1) (= fd 2)))))
      (%fd-flush s))))

(defun %fd-read-byte (s)
  (let ((pos (%stream-pos s))
        (end (%stream-end s)))
    (when (>= pos end)
      (unless (%fd-refill s)
        (return-from %fd-read-byte nil))
      (setq pos 0))
    (let ((b (%raw-u8-ref (%stream-buf s) pos)))
      (%set-stream-pos s (+ pos 1))
      b)))

(defun %fd-write-char-utf8 (s code)
  (declare (optimize (speed 3) (safety 0))
           (type fixnum code))
  (cond
    ((< code #x80)
     (%fd-write-byte s code))
    ((< code #x800)
     (%fd-write-byte s (logior #xC0 (ash code -6)))
     (%fd-write-byte s (logior #x80 (logand code #x3F))))
    ((< code #x10000)
     (%fd-write-byte s (logior #xE0 (ash code -12)))
     (%fd-write-byte s (logior #x80 (logand (ash code -6) #x3F)))
     (%fd-write-byte s (logior #x80 (logand code #x3F))))
    (t
     (%fd-write-byte s (logior #xF0 (ash code -18)))
     (%fd-write-byte s (logior #x80 (logand (ash code -12) #x3F)))
     (%fd-write-byte s (logior #x80 (logand (ash code -6) #x3F)))
     (%fd-write-byte s (logior #x80 (logand code #x3F))))))

(defun %fd-decode-utf8-cont (s b0)
  (declare (type fixnum b0))
  (cond
    ((= (logand b0 #xE0) #xC0)
     (let ((b1 (%fd-read-byte s)))
       (if (and b1 (= (logand b1 #xC0) #x80))
           (%box-char (logior (ash (logand b0 #x1F) 6) (logand b1 #x3F)))
           (%box-char b0))))
    ((= (logand b0 #xF0) #xE0)
     (let ((b1 (%fd-read-byte s))
           (b2 (%fd-read-byte s)))
       (if (and b1 b2 (= (logand b1 #xC0) #x80) (= (logand b2 #xC0) #x80))
           (%box-char (logior (ash (logand b0 #x0F) 12)
                              (ash (logand b1 #x3F) 6)
                              (logand b2 #x3F)))
           (%box-char b0))))
    ((= (logand b0 #xF8) #xF0)
     (let ((b1 (%fd-read-byte s))
           (b2 (%fd-read-byte s))
           (b3 (%fd-read-byte s)))
       (if (and b1 b2 b3 (= (logand b1 #xC0) #x80) (= (logand b2 #xC0) #x80) (= (logand b3 #xC0) #x80))
           (%box-char (logior (ash (logand b0 #x07) 18)
                              (ash (logand b1 #x3F) 12)
                              (ash (logand b2 #x3F) 6)
                              (logand b3 #x3F)))
           (%box-char b0))))
    (t (%box-char b0))))

;;; ============================================================================
;;; OPEN, CLOSE, WITH-OPEN-FILE, WITH-OPEN-STREAM
;;; ============================================================================

(defun %pathname-to-cstr (p)
  (cond
    ((or (stringp p) (pathnamep p) (streamp p))
     (%physical-namestring p))
    (t (error "Invalid pathname designator: ~S" p))))

(defun open (filespec &key (direction :input) (element-type 'character)
                           (if-exists :error if-exists-p)
                           (if-does-not-exist :default if-dne-p)
                           (external-format :default))
  (declare (ignore external-format))
  (let* ((orig-pn (if (fboundp 'pathname)
                      (let ((p (pathname filespec)))
                        (if (and (pathnamep p) (stringp (pathname-host p)))
                            p
                            (if (fboundp 'merge-pathnames) (merge-pathnames p) p)))
                      filespec))
         (path (%pathname-to-cstr orig-pn)))
    (when (and (fboundp 'wild-pathname-p) (pathnamep orig-pn) (wild-pathname-p orig-pn))
      (error 'file-error :pathname orig-pn))
    (let ((exists (not (null (%rt-call 43 path))))
          (flags 0))
      (when (eq direction :probe)
        (return-from open
          (if exists
              (let ((s (%make-fd-stream -1 :input :element-type element-type :pathname orig-pn)))
                (%set-stream-open-p s nil)
                s)
              nil)))
      ;; Default if-does-not-exist per ANSI CL
      (unless if-dne-p
        (setq if-does-not-exist
              (cond
                ((eq direction :input) :error)
                ((or (eq if-exists :overwrite) (eq if-exists :append)) :error)
                (t :create))))
      ;; Default if-exists per ANSI CL
      (unless if-exists-p
        (setq if-exists :new-version))
      ;; Handle existence checks
      (when (and (not exists) (or (eq direction :input) (not (eq if-does-not-exist :create))))
        (cond
          ((null if-does-not-exist) (return-from open nil))
          ((eq if-does-not-exist :error) (error 'file-error :pathname orig-pn))))
      (when (and exists (or (eq direction :output) (eq direction :io)))
        (cond
          ((null if-exists) (return-from open nil))
          ((eq if-exists :error) (error 'file-error :pathname orig-pn))))
      ;; Build POSIX flag bitmask: 1=READ 2=WRITE 4=CREAT 8=TRUNC 16=APPEND 32=EXCL
      (cond
        ((eq direction :input)  (setq flags 1))
        ((eq direction :output) (setq flags 2))
        ((eq direction :io)     (setq flags 3))
        (t (error "OPEN: invalid direction ~S" direction)))
      (when (or (eq direction :output) (eq direction :io))
        (when (eq if-does-not-exist :create)
          (setq flags (logior flags 4)))
        (cond
          ((or (eq if-exists :supersede) (eq if-exists :new-version) (eq if-exists :rename)
               (eq if-exists :rename-and-delete))
           (setq flags (logior flags 8)))
          ((eq if-exists :append)
           (setq flags (logior flags 16)))
          ((eq if-exists :overwrite)
           nil)))
      (let ((fd (%rt-call 37 path flags #o644)))
        (when (< fd 0)
          (if (null if-does-not-exist)
              (return-from open nil)
              (error 'file-error :pathname orig-pn)))
        (%make-fd-stream fd direction :element-type element-type :pathname orig-pn)))))

(defun close (stream &key abort)
  (unless (streamp stream) (%type-error stream 'stream))
  (unless (%otherp-wt stream 23)
    (return-from close (%gray-call :close stream abort)))
  (let ((was-open (%stream-open-p stream)))
    (when was-open
      (when (eq (%stream-kind stream) :fd)
        (unless abort (%fd-flush stream))
        (let ((fd (%stream-fd stream)))
          (when (and (fixnump fd) (> fd 2))
            (%rt-call 38 fd))))
      (%set-stream-open-p stream nil))
    was-open))

(defmacro with-open-stream ((var stream) &body body)
  (multiple-value-bind (decls doc forms) (%split-decls body)
    (declare (ignore doc))
    `(let ((,var ,stream))
       ,@decls
       (unwind-protect (progn ,@forms)
         (when ,var (close ,var))))))

(defmacro with-open-file ((stream filespec &rest options) &body body)
  (multiple-value-bind (decls doc forms) (%split-decls body)
    (declare (ignore doc))
    (let ((abort-p (gensym "ABORT-")))
      `(let ((,stream (open ,filespec ,@options))
             (,abort-p t))
         ,@decls
         (unwind-protect
              (multiple-value-prog1 (progn ,@forms)
                (setq ,abort-p nil))
           (when ,stream
             (close ,stream :abort ,abort-p)))))))

;;; ============================================================================
;;; Character & Line Output
;;; ============================================================================

(defun write-char (char &optional output-stream)
  (let ((s (%resolve-out-stream output-stream)))
    (unless (%otherp-wt s 23)
      (return-from write-char (%gray-call :write-char s char)))
    (let ((k (%stream-kind s))
          (code (char-code char)))
      (cond
        ((eq k :fd)
         (%fd-write-char-utf8 s code)
         (%set-stream-col s (if (= code 10) 0 (+ (%stream-col s) 1))))
        ((eq k :string-out)
         (vector-push-extend char (%stream-buf s))
         (%set-stream-col s (if (= code 10) 0 (+ (%stream-col s) 1))))
        ((eq k :broadcast)
         (dolist (sub (%stream-extra s))
           (write-char char sub)))
        (t (error "WRITE-CHAR: unsupported stream ~S" s))))
    char))

(defun write-string (string &optional output-stream &key (start 0) end)
  (let* ((s (%resolve-out-stream output-stream))
         (e (if end end (length string))))
    (unless (%otherp-wt s 23)
      (%gray-call :write-string s string start e)
      (return-from write-string string))
    (let ((k (%stream-kind s)))
      (cond
        ((eq k :fd)
         (do ((i start (+ i 1)))
             ((>= i e))
           (let ((c (char-code (char string i))))
             (%fd-write-char-utf8 s c)
             (%set-stream-col s (if (= c 10) 0 (+ (%stream-col s) 1))))))
        ((eq k :string-out)
         (let ((buf (%stream-buf s)))
           (do ((i start (+ i 1)))
               ((>= i e))
             (let ((ch (char string i)))
               (vector-push-extend ch buf)
               (%set-stream-col s (if (char= ch #\Newline) 0 (+ (%stream-col s) 1)))))))
        ((eq k :broadcast)
         (dolist (sub (%stream-extra s))
           (write-string string sub :start start :end e)))
        (t
         (do ((i start (+ i 1)))
             ((>= i e))
           (write-char (char string i) s)))))
    string))

(defun write-line (string &optional output-stream &key (start 0) end)
  (write-string string output-stream :start start :end end)
  (write-char #\Newline output-stream)
  string)

(defun terpri (&optional output-stream)
  (let ((s (%resolve-out-stream output-stream)))
    (if (%otherp-wt s 23)
        (write-char #\Newline s)
        (%gray-call :terpri s)))
  nil)

(defun fresh-line (&optional output-stream)
  (let ((s (%resolve-out-stream output-stream)))
    (unless (%otherp-wt s 23)
      (return-from fresh-line (%gray-call :fresh-line s)))
    (if (> (%stream-col s) 0)
        (progn (write-char #\Newline s) t)
        nil)))

(defun finish-output (&optional output-stream)
  (let ((s (%resolve-out-stream output-stream)))
    (unless (%otherp-wt s 23)
      (%gray-call :finish-output s)
      (return-from finish-output nil))
    (cond
      ((eq (%stream-kind s) :fd) (%fd-flush s))
      ((eq (%stream-kind s) :broadcast)
       (dolist (sub (%stream-extra s)) (finish-output sub))))
    nil))

(defun force-output (&optional output-stream)
  (let ((s (%resolve-out-stream output-stream)))
    (unless (%otherp-wt s 23)
      (%gray-call :force-output s)
      (return-from force-output nil))
    (finish-output s)))

(defun clear-output (&optional output-stream)
  (let ((s (%resolve-out-stream output-stream)))
    (unless (%otherp-wt s 23)
      (%gray-call :clear-output s)
      (return-from clear-output nil))
    (when (eq (%stream-kind s) :fd)
      (%set-stream-pos s 0))
    nil))

;;; ============================================================================
;;; Character & Line Input
;;; ============================================================================

(defun %read-char-raw (s)
  ;; Returns character or NIL on EOF.
  (declare (optimize (speed 3) (safety 0)))
  (unless (%otherp-wt s 23)
    (let ((ch (%gray-call :read-char s)))
      (return-from %read-char-raw (if (eq ch :eof) nil ch))))
  (let ((u (%obj-ref s 8)))
    (when u
      (%obj-set s 8 nil)
      (return-from %read-char-raw u)))
  (let ((k (%obj-ref s 0)))
    (cond
      ((eq k :fd)
       (let ((pos (%obj-ref s 6))
             (end (%obj-ref s 7)))
         (declare (type fixnum pos end))
         (when (>= pos end)
           (unless (%fd-refill s)
             (return-from %read-char-raw nil))
           (setq pos 0))
         (let ((b (%raw-u8-ref (%obj-ref s 5) pos)))
           (declare (type fixnum b))
           (%obj-set s 6 (+ pos 1))
           (if (< b 128)
               (%box-char b)
               (%fd-decode-utf8-cont s b)))))
      ((eq k :string-in)
       (let ((pos (%obj-ref s 6))
             (end (%obj-ref s 7)))
         (declare (type fixnum pos end))
         (if (>= pos end)
             nil
             (let* ((sbuf (%obj-ref s 5))
                    (ch (if (= (%widetag-of sbuf) 9)
                            (%box-char (%raw-u8-ref sbuf pos))
                            (%box-char (%raw-u32-ref sbuf pos)))))
               (%obj-set s 6 (+ pos 1))
               ch))))
      ((eq k :concatenated)
       (tagbody
        lp
          (let ((subs (%obj-ref s 11)))
            (when (null subs) (return-from %read-char-raw nil))
            (let ((ch (%read-char-raw (%resolve-in-stream (car subs)))))
              (when ch (return-from %read-char-raw ch))
              (%obj-set s 11 (cdr subs))
              (go lp)))))
      ((eq k :echo)
       (let ((ch (%read-char-raw (%resolve-in-stream (car (%obj-ref s 11))))))
         (when ch (write-char ch (cdr (%obj-ref s 11))))
         ch))
      (t (error "READ-CHAR: unsupported stream ~S" s)))))

(defun read-char (&optional input-stream (eof-error-p t) eof-value recursive-p)
  (declare (ignore recursive-p))
  (let* ((s (%resolve-in-stream input-stream))
         (ch (%read-char-raw s)))
    (if ch
        ch
        (if eof-error-p
            (error 'end-of-file :stream s)
            eof-value))))

(defun read-char-no-hang (&optional input-stream (eof-error-p t) eof-value recursive-p)
  (declare (ignore recursive-p))
  (let ((s (%resolve-in-stream input-stream)))
    (unless (%otherp-wt s 23)
      (let ((ch (%gray-call :read-char-no-hang s)))
        (return-from read-char-no-hang
          (cond ((eq ch :eof) (if eof-error-p (error 'end-of-file :stream s) eof-value))
                (t ch)))))
    (if (and (eq (%stream-kind s) :fd)
             (null (%stream-unread s))
             (>= (%stream-pos s) (%stream-end s))
             (<= (%rt-call 75 (%stream-fd s) 0) 0))
        nil
        (read-char s eof-error-p eof-value))))

(defun unread-char (character &optional input-stream)
  (let ((s (%resolve-in-stream input-stream)))
    (unless (%otherp-wt s 23)
      (%gray-call :unread-char s character)
      (return-from unread-char nil))
    (%set-stream-unread s character)
    nil))

(defun peek-char (&optional peek-type input-stream (eof-error-p t) eof-value recursive-p)
  (declare (ignore recursive-p))
  (let ((s (%resolve-in-stream input-stream)))
    (when (and (null peek-type) (not (%otherp-wt s 23)))
      (let ((ch (%gray-call :peek-char s)))
        (return-from peek-char
          (if (eq ch :eof)
              (if eof-error-p (error 'end-of-file :stream s) eof-value)
              ch))))
    (tagbody
     lp
       (let ((ch (%read-char-raw s)))
         (when (null ch)
           (if eof-error-p
               (error 'end-of-file :stream s)
               (return-from peek-char eof-value)))
         (cond
           ((null peek-type)
            (unread-char ch s)
            (return-from peek-char ch))
           ((eq peek-type t)
            (if (or (char= ch #\Space) (char= ch #\Tab) (char= ch #\Newline)
                    (char= ch #\Return) (char= ch #\Page))
                (go lp)
                (progn (unread-char ch s)
                       (return-from peek-char ch))))
           ((characterp peek-type)
            (if (char= ch peek-type)
                (progn (unread-char ch s)
                       (return-from peek-char ch))
                (go lp)))
           (t (error "PEEK-CHAR: invalid peek-type ~S" peek-type)))))))

(defun read-line (&optional input-stream (eof-error-p t) eof-value recursive-p)
  (declare (ignore recursive-p))
  (let ((s (%resolve-in-stream input-stream)))
    (unless (%otherp-wt s 23)
      (multiple-value-bind (line eof-p) (%gray-call :read-line s)
        (when (and eof-p (string= line ""))
          (if eof-error-p
              (error 'end-of-file :stream s)
              (return-from read-line (values eof-value t))))
        (return-from read-line (values line eof-p))))
    (let ((ch (%read-char-raw s)))
      (when (null ch)
        (if eof-error-p
            (error 'end-of-file :stream s)
            (return-from read-line (values eof-value t))))
      (let ((buf (make-array 64 :element-type 'character :fill-pointer 0 :adjustable t))
            (missing-nl nil)
            (all-base t))
        (tagbody
         lp
           (when (null ch)
             (setq missing-nl t)
             (go dn))
           (when (char= ch #\Newline)
             (go dn))
           (unless (char= ch #\Return)
             (when (>= (%unbox-char ch) 256) (setq all-base nil))
             (vector-push-extend ch buf))
           (setq ch (%read-char-raw s))
           (go lp)
         dn)
        (let* ((len (fill-pointer buf))
               (res (if all-base (%alloc-vec 9 len 1) (%alloc-vec 10 len 4))))
          (if all-base
              (dotimes (i len) (%raw-u8-set res i (%unbox-char (char buf i))))
              (dotimes (i len) (%raw-u32-set res i (%unbox-char (char buf i)))))
          (values res missing-nl))))))

(defun listen (&optional input-stream)
  (let ((s (%resolve-in-stream input-stream)))
    (unless (%otherp-wt s 23)
      (return-from listen (%gray-call :listen s)))
    (or (not (null (%stream-unread s)))
        (< (%stream-pos s) (%stream-end s))
        (and (eq (%stream-kind s) :fd)
             (> (%rt-call 75 (%stream-fd s) 0) 0)))))

(defun clear-input (&optional input-stream)
  (let ((s (%resolve-in-stream input-stream)))
    (unless (%otherp-wt s 23)
      (%gray-call :clear-input s)
      (return-from clear-input nil))
    (%set-stream-unread s nil)
    (when (eq (%stream-kind s) :fd)
      (%set-stream-pos s 0)
      (%set-stream-end s 0))
    nil))

;;; ============================================================================
;;; Binary I/O, Sequences & File Position / Length
;;; ============================================================================

(defun read-byte (stream &optional (eof-error-p t) eof-value)
  (unless (streamp stream) (%type-error stream 'stream))
  (let ((s stream))
    (unless (%otherp-wt s 23)
      (let ((b (%gray-call :read-byte s)))
        (return-from read-byte
          (if (eq b :eof)
              (if eof-error-p (error 'end-of-file :stream s) eof-value)
              b))))
    (let ((b (if (eq (%stream-kind s) :fd)
                 (%fd-read-byte s)
                 (let ((ch (%read-char-raw s))) (and ch (char-code ch))))))
      (if b
          b
          (if eof-error-p
              (error 'end-of-file :stream s)
              eof-value)))))

(defun write-byte (byte stream)
  (unless (streamp stream) (%type-error stream 'stream))
  (let ((s stream))
    (unless (%otherp-wt s 23)
      (return-from write-byte (%gray-call :write-byte s byte)))
    (if (eq (%stream-kind s) :fd)
        (%fd-write-byte s byte)
        (write-char (code-char (logand byte #xFF)) s))
    byte))

(defun read-sequence (sequence stream &key (start 0) end)
  (let* ((s (%resolve-in-stream stream))
         (len (length sequence))
         (e (if end end len)))
    (unless (%otherp-wt s 23)
      (return-from read-sequence (%gray-call :read-sequence s sequence start e)))
    (let ((is-char (or (stringp sequence) (eq (stream-element-type s) 'character))))
      (do ((i start (+ i 1)))
          ((>= i e) i)
        (let ((v (if is-char
                     (%read-char-raw s)
                     (if (eq (%stream-kind s) :fd) (%fd-read-byte s) nil))))
          (when (null v) (return i))
          (setf (elt sequence i) v))))))

(defun write-sequence (sequence stream &key (start 0) end)
  (unless (or (listp sequence) (vectorp sequence))
    (%type-error sequence 'sequence))
  (unless (and (streamp stream) (output-stream-p stream))
    (%type-error stream 'stream))
  (let* ((s (%resolve-out-stream stream))
         (len (length sequence))
         (e (if end end len)))
    (unless (and (integerp start) (>= start 0) (<= start len))
      (%type-error start `(integer 0 ,len)))
    (unless (and (integerp e) (>= e start) (<= e len))
      (%type-error e `(integer ,start ,len)))
    (unless (%otherp-wt s 23)
      (%gray-call :write-sequence s sequence start e)
      (return-from write-sequence sequence))
    (let ((u8-buf (cond
                    ((%otherp-wt sequence 19) sequence)
                    ((and (%otherp-wt sequence 20)
                          (null (%obj-ref sequence 3))
                          (%otherp-wt (%obj-ref sequence 0) 19))
                     (%obj-ref sequence 0))
                    (t nil))))
      (cond
        ((and (stringp sequence) (eq (stream-element-type s) 'character))
         (write-string sequence s :start start :end e))
        ((and (eq (%stream-kind s) :fd) u8-buf)
         (%fd-flush s)
         (let ((fd (%stream-fd s))
               (off start))
           (tagbody
            lp
              (when (>= off e) (go dn))
              (let ((n (%rt-call 40 fd u8-buf off (- e off))))
                (when (<= n 0) (go dn))
                (setq off (+ off n)))
              (go lp)
            dn)))
        (t
         (let ((is-char (eq (stream-element-type s) 'character)))
           (do ((i start (+ i 1)))
               ((>= i e))
             (let ((el (elt sequence i)))
               (if (and is-char (characterp el))
                   (write-char el s)
                   (write-byte (if (characterp el) (char-code el) el) s))))))))
    sequence))

(defun file-length (stream)
  (unless (streamp stream)
    (%type-error stream 'stream))
  (let ((s (%resolve-in-stream stream)))
    (when (and (%otherp-wt s 23) (eq (%stream-kind s) :broadcast))
      (let ((subs (%stream-extra s)))
        (return-from file-length (if (null subs) 0 (file-length (car (last subs)))))))
    (unless (and (%otherp-wt s 23) (eq (%stream-kind s) :fd))
      (%type-error stream 'file-stream))
    (%fd-flush s)
    (let ((len (%rt-call 42 (%stream-fd s))))
      (if (< len 0) nil len))))

(defun file-position (stream &optional (pos-spec nil pos-p))
  (let ((s (%resolve-in-stream stream)))
    (unless (%otherp-wt s 23)
      (return-from file-position
        (if pos-p (%gray-call :file-position s pos-spec) (%gray-call :file-position s :query))))
    (cond
      ((eq (%stream-kind s) :string-in)
       (if (not pos-p)
           (%stream-pos s)
           (let ((np (cond ((eq pos-spec :start) 0)
                           ((eq pos-spec :end) (%stream-end s))
                           (t pos-spec))))
             (%set-stream-pos s np)
             (%set-stream-unread s nil)
             t)))
      ((eq (%stream-kind s) :fd)
       (%fd-flush s)
       (if (not pos-p)
           (let ((cur (%rt-call 41 (%stream-fd s) 0 1)))
             (if (< cur 0)
                 nil
                 (- cur (- (%stream-end s) (%stream-pos s))
                    (if (%stream-unread s) 1 0))))
           (let ((res (cond
                        ((eq pos-spec :start) (%rt-call 41 (%stream-fd s) 0 0))
                        ((eq pos-spec :end)   (%rt-call 41 (%stream-fd s) 0 2))
                        (t                    (%rt-call 41 (%stream-fd s) pos-spec 0)))))
             (%set-stream-pos s 0)
             (%set-stream-end s 0)
             (%set-stream-unread s nil)
             (>= res 0))))
      (t nil))))

(defun file-string-length (stream obj)
  (declare (ignore stream))
  (if (characterp obj)
      (let ((c (char-code obj)))
        (cond ((< c #x80) 1) ((< c #x800) 2) ((< c #x10000) 3) (t 4)))
      (let ((tot 0) (n (length obj)))
        (dotimes (i n tot)
          (let ((c (char-code (char obj i))))
            (setq tot (+ tot (cond ((< c #x80) 1) ((< c #x800) 2) ((< c #x10000) 3) (t 4)))))))))
