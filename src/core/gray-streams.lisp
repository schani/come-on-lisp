;;;; Come On Lisp — Native Gray Streams (COL-GRAY / GRAY)
;;;; Implements the full David N. Gray (1992) stream proposal plus
;;;; trivial-gray-streams extensions (stream-read-sequence, stream-write-sequence,
;;;; stream-file-position) and upgrades CL stream predicates & CLOSE to generic functions.

(in-package #:cl-user)

;;; ============================================================================
;;; Fundamental Gray Stream Classes (COL-GRAY)
;;; ============================================================================

(defclass col-gray::fundamental-stream (standard-object stream)
  ((%open-p :initform t :accessor %gray-stream-open-p)))

(defclass col-gray::fundamental-input-stream (col-gray::fundamental-stream) ())
(defclass col-gray::fundamental-output-stream (col-gray::fundamental-stream) ())
(defclass col-gray::fundamental-character-stream (col-gray::fundamental-stream) ())
(defclass col-gray::fundamental-binary-stream (col-gray::fundamental-stream) ())

(defclass col-gray::fundamental-character-input-stream
    (col-gray::fundamental-input-stream col-gray::fundamental-character-stream)
  ())

(defclass col-gray::fundamental-character-output-stream
    (col-gray::fundamental-output-stream col-gray::fundamental-character-stream)
  ())

(defclass col-gray::fundamental-binary-input-stream
    (col-gray::fundamental-input-stream col-gray::fundamental-binary-stream)
  ())

(defclass col-gray::fundamental-binary-output-stream
    (col-gray::fundamental-output-stream col-gray::fundamental-binary-stream)
  ())

(defvar *class-fundamental-stream* (find-class 'col-gray::fundamental-stream))

;;; ============================================================================
;;; Upgrade CL Stream Predicates & CLOSE to Generic Functions
;;; (Required by trivial-gray-streams, McCLIM, flexi-streams, etc.)
;;; ============================================================================

(defvar *%builtin-open-stream-p*        (symbol-function 'open-stream-p))
(defvar *%builtin-input-stream-p*       (symbol-function 'input-stream-p))
(defvar *%builtin-output-stream-p*      (symbol-function 'output-stream-p))
(defvar *%builtin-interactive-stream-p* (symbol-function 'interactive-stream-p))
(defvar *%builtin-stream-element-type*  (symbol-function 'stream-element-type))
(defvar *%builtin-close*                (symbol-function 'close))

(defgeneric open-stream-p (stream))
(defmethod open-stream-p ((stream stream))
  (funcall *%builtin-open-stream-p* stream))
(defmethod open-stream-p ((stream col-gray::fundamental-stream))
  (not (null (slot-value stream '%open-p))))
(defmethod open-stream-p ((stream t))
  (error "OPEN-STREAM-P: ~S is not a stream" stream))

(defgeneric input-stream-p (stream))
(defmethod input-stream-p ((stream stream))
  (funcall *%builtin-input-stream-p* stream))
(defmethod input-stream-p ((stream col-gray::fundamental-stream))
  nil)
(defmethod input-stream-p ((stream col-gray::fundamental-input-stream))
  t)
(defmethod input-stream-p ((stream t))
  (error "INPUT-STREAM-P: ~S is not a stream" stream))

(defgeneric output-stream-p (stream))
(defmethod output-stream-p ((stream stream))
  (funcall *%builtin-output-stream-p* stream))
(defmethod output-stream-p ((stream col-gray::fundamental-stream))
  nil)
(defmethod output-stream-p ((stream col-gray::fundamental-output-stream))
  t)
(defmethod output-stream-p ((stream t))
  (error "OUTPUT-STREAM-P: ~S is not a stream" stream))

(defgeneric interactive-stream-p (stream))
(defmethod interactive-stream-p ((stream stream))
  (funcall *%builtin-interactive-stream-p* stream))
(defmethod interactive-stream-p ((stream col-gray::fundamental-stream))
  nil)
(defmethod interactive-stream-p ((stream t))
  (error "INTERACTIVE-STREAM-P: ~S is not a stream" stream))

(defgeneric stream-element-type (stream))
(defmethod stream-element-type ((stream stream))
  (funcall *%builtin-stream-element-type* stream))
(defmethod stream-element-type ((stream col-gray::fundamental-stream))
  t)
(defmethod stream-element-type ((stream col-gray::fundamental-character-stream))
  'character)
(defmethod stream-element-type ((stream col-gray::fundamental-binary-stream))
  '(unsigned-byte 8))
(defmethod stream-element-type ((stream t))
  (error "STREAM-ELEMENT-TYPE: ~S is not a stream" stream))

(defgeneric close (stream &key abort))
(defmethod close ((stream stream) &key abort)
  (funcall *%builtin-close* stream :abort abort))
(defmethod close ((stream col-gray::fundamental-stream) &key abort)
  (declare (ignore abort))
  (let ((was-open (slot-value stream '%open-p)))
    (setf (slot-value stream '%open-p) nil)
    (not (null was-open))))
(defmethod close ((stream t) &key abort)
  (declare (ignore abort))
  (error "CLOSE: ~S is not a stream" stream))

;;; ============================================================================
;;; Character Input Generic Functions
;;; ============================================================================

(defgeneric col-gray::stream-read-char (stream))
(defmethod col-gray::stream-read-char ((stream col-gray::fundamental-stream))
  (error "STREAM-READ-CHAR not implemented for ~S" stream))

(defgeneric col-gray::stream-unread-char (stream character))
(defmethod col-gray::stream-unread-char ((stream col-gray::fundamental-stream) character)
  (declare (ignore character))
  (error "STREAM-UNREAD-CHAR not implemented for ~S" stream))

(defgeneric col-gray::stream-read-char-no-hang (stream))
(defmethod col-gray::stream-read-char-no-hang ((stream col-gray::fundamental-character-input-stream))
  (col-gray::stream-read-char stream))
(defmethod col-gray::stream-read-char-no-hang ((stream col-gray::fundamental-stream))
  (col-gray::stream-read-char stream))

(defgeneric col-gray::stream-peek-char (stream))
(defmethod col-gray::stream-peek-char ((stream col-gray::fundamental-character-input-stream))
  (let ((ch (col-gray::stream-read-char stream)))
    (unless (eq ch :eof)
      (col-gray::stream-unread-char stream ch))
    ch))
(defmethod col-gray::stream-peek-char ((stream col-gray::fundamental-stream))
  (let ((ch (col-gray::stream-read-char stream)))
    (unless (eq ch :eof)
      (col-gray::stream-unread-char stream ch))
    ch))

(defgeneric col-gray::stream-listen (stream))
(defmethod col-gray::stream-listen ((stream col-gray::fundamental-character-input-stream))
  (let ((ch (col-gray::stream-read-char-no-hang stream)))
    (when (characterp ch)
      (col-gray::stream-unread-char stream ch)
      t)))
(defmethod col-gray::stream-listen ((stream col-gray::fundamental-stream))
  nil)

(defgeneric col-gray::stream-read-line (stream))
(defmethod col-gray::stream-read-line ((stream col-gray::fundamental-character-input-stream))
  (let ((buf (make-array 64 :element-type 'character :fill-pointer 0 :adjustable t)))
    (tagbody
     lp
       (let ((ch (col-gray::stream-read-char stream)))
         (cond
           ((eq ch :eof)
            (return-from col-gray::stream-read-line (values (copy-seq buf) t)))
           ((char= ch #\Newline)
            (return-from col-gray::stream-read-line (values (copy-seq buf) nil)))
           (t
            (vector-push-extend ch buf)
            (go lp)))))))
(defmethod col-gray::stream-read-line ((stream col-gray::fundamental-stream))
  (let ((buf (make-array 64 :element-type 'character :fill-pointer 0 :adjustable t)))
    (tagbody
     lp
       (let ((ch (col-gray::stream-read-char stream)))
         (cond
           ((eq ch :eof)
            (return-from col-gray::stream-read-line (values (copy-seq buf) t)))
           ((char= ch #\Newline)
            (return-from col-gray::stream-read-line (values (copy-seq buf) nil)))
           (t
            (vector-push-extend ch buf)
            (go lp)))))))

(defgeneric col-gray::stream-clear-input (stream))
(defmethod col-gray::stream-clear-input ((stream col-gray::fundamental-stream))
  nil)

;;; ============================================================================
;;; Character Output Generic Functions
;;; ============================================================================

(defgeneric col-gray::stream-write-char (stream character))
(defmethod col-gray::stream-write-char ((stream col-gray::fundamental-stream) character)
  (declare (ignore character))
  (error "STREAM-WRITE-CHAR not implemented for ~S" stream))

(defgeneric col-gray::stream-line-column (stream))
(defmethod col-gray::stream-line-column ((stream col-gray::fundamental-stream))
  nil)

(defgeneric col-gray::stream-start-line-p (stream))
(defmethod col-gray::stream-start-line-p ((stream col-gray::fundamental-character-output-stream))
  (eql (col-gray::stream-line-column stream) 0))
(defmethod col-gray::stream-start-line-p ((stream col-gray::fundamental-stream))
  (eql (col-gray::stream-line-column stream) 0))

(defgeneric col-gray::stream-write-string (stream string &optional start end))
(defmethod col-gray::stream-write-string ((stream col-gray::fundamental-character-output-stream)
                                          string &optional (start 0) end)
  (let ((e (or end (length string))))
    (do ((i start (+ i 1)))
        ((>= i e) string)
      (col-gray::stream-write-char stream (char string i)))))
(defmethod col-gray::stream-write-string ((stream col-gray::fundamental-stream)
                                          string &optional (start 0) end)
  (let ((e (or end (length string))))
    (do ((i start (+ i 1)))
        ((>= i e) string)
      (col-gray::stream-write-char stream (char string i)))))

(defgeneric col-gray::stream-terpri (stream))
(defmethod col-gray::stream-terpri ((stream col-gray::fundamental-character-output-stream))
  (col-gray::stream-write-char stream #\Newline)
  nil)
(defmethod col-gray::stream-terpri ((stream col-gray::fundamental-stream))
  (col-gray::stream-write-char stream #\Newline)
  nil)

(defgeneric col-gray::stream-fresh-line (stream))
(defmethod col-gray::stream-fresh-line ((stream col-gray::fundamental-character-output-stream))
  (unless (col-gray::stream-start-line-p stream)
    (col-gray::stream-terpri stream)
    t))
(defmethod col-gray::stream-fresh-line ((stream col-gray::fundamental-stream))
  (unless (col-gray::stream-start-line-p stream)
    (col-gray::stream-terpri stream)
    t))

(defgeneric col-gray::stream-finish-output (stream))
(defmethod col-gray::stream-finish-output ((stream col-gray::fundamental-stream))
  nil)

(defgeneric col-gray::stream-force-output (stream))
(defmethod col-gray::stream-force-output ((stream col-gray::fundamental-stream))
  nil)

(defgeneric col-gray::stream-clear-output (stream))
(defmethod col-gray::stream-clear-output ((stream col-gray::fundamental-stream))
  nil)

(defgeneric col-gray::stream-advance-to-column (stream column))
(defmethod col-gray::stream-advance-to-column ((stream col-gray::fundamental-character-output-stream) column)
  (let ((col (col-gray::stream-line-column stream)))
    (when col
      (dotimes (i (max 0 (- column col)))
        (col-gray::stream-write-char stream #\Space))
      t)))
(defmethod col-gray::stream-advance-to-column ((stream col-gray::fundamental-stream) column)
  (let ((col (col-gray::stream-line-column stream)))
    (when col
      (dotimes (i (max 0 (- column col)))
        (col-gray::stream-write-char stream #\Space))
      t)))

;;; ============================================================================
;;; Binary Input & Output Generic Functions
;;; ============================================================================

(defgeneric col-gray::stream-read-byte (stream))
(defmethod col-gray::stream-read-byte ((stream col-gray::fundamental-stream))
  (error "STREAM-READ-BYTE not implemented for ~S" stream))

(defgeneric col-gray::stream-write-byte (stream integer))
(defmethod col-gray::stream-write-byte ((stream col-gray::fundamental-stream) integer)
  (declare (ignore integer))
  (error "STREAM-WRITE-BYTE not implemented for ~S" stream))

;;; ============================================================================
;;; Sequence & File-Position Extensions (trivial-gray-streams)
;;; ============================================================================

(defgeneric col-gray::stream-read-sequence (stream sequence start end &key &allow-other-keys))
(defmethod col-gray::stream-read-sequence ((stream col-gray::fundamental-character-input-stream)
                                           sequence start end &key)
  (let ((e (or end (length sequence))))
    (do ((i (or start 0) (+ i 1)))
        ((>= i e) i)
      (let ((ch (col-gray::stream-read-char stream)))
        (when (eq ch :eof) (return i))
        (setf (elt sequence i) ch)))))
(defmethod col-gray::stream-read-sequence ((stream col-gray::fundamental-binary-input-stream)
                                           sequence start end &key)
  (let ((e (or end (length sequence))))
    (do ((i (or start 0) (+ i 1)))
        ((>= i e) i)
      (let ((b (col-gray::stream-read-byte stream)))
        (when (eq b :eof) (return i))
        (setf (elt sequence i) b)))))
(defmethod col-gray::stream-read-sequence ((stream col-gray::fundamental-stream)
                                           sequence start end &key)
  (let ((e (or end (length sequence)))
        (is-char (or (stringp sequence) (eq (stream-element-type stream) 'character))))
    (do ((i (or start 0) (+ i 1)))
        ((>= i e) i)
      (let ((v (if is-char
                   (col-gray::stream-read-char stream)
                   (col-gray::stream-read-byte stream))))
        (when (eq v :eof) (return i))
        (setf (elt sequence i) v)))))

(defgeneric col-gray::stream-write-sequence (stream sequence start end &key &allow-other-keys))
(defmethod col-gray::stream-write-sequence ((stream col-gray::fundamental-character-output-stream)
                                            sequence start end &key)
  (let ((s (or start 0))
        (e (or end (length sequence))))
    (if (stringp sequence)
        (col-gray::stream-write-string stream sequence s e)
        (do ((i s (+ i 1)))
            ((>= i e) sequence)
          (col-gray::stream-write-char stream (elt sequence i))))))
(defmethod col-gray::stream-write-sequence ((stream col-gray::fundamental-binary-output-stream)
                                            sequence start end &key)
  (let ((e (or end (length sequence))))
    (do ((i (or start 0) (+ i 1)))
        ((>= i e) sequence)
      (col-gray::stream-write-byte stream (elt sequence i)))))
(defmethod col-gray::stream-write-sequence ((stream col-gray::fundamental-stream)
                                            sequence start end &key)
  (let ((e (or end (length sequence)))
        (is-char (or (stringp sequence) (eq (stream-element-type stream) 'character))))
    (do ((i (or start 0) (+ i 1)))
        ((>= i e) sequence)
      (let ((v (elt sequence i)))
        (if is-char
            (col-gray::stream-write-char stream v)
            (col-gray::stream-write-byte stream v))))))

(defgeneric col-gray::stream-file-position (stream &optional position-spec))
(defmethod col-gray::stream-file-position ((stream col-gray::fundamental-stream)
                                           &optional (position-spec nil pos-p))
  (declare (ignore position-spec pos-p))
  nil)

;;; ============================================================================
;;; Install Hooks into boot.lisp & streams.lisp
;;; ============================================================================

(setq *gray-streamp-hook*
      (lambda (x)
        (let ((lay (%inst-layout x)))
          (and (%clos-class-p lay)
               (%clos-subclassp lay *class-fundamental-stream*)))))

(setq *gray-stream-op-hook*
      (lambda (op stream a1 a2 a3)
        (case op
          (:open-stream-p        (open-stream-p stream))
          (:input-stream-p       (input-stream-p stream))
          (:output-stream-p      (output-stream-p stream))
          (:interactive-stream-p (interactive-stream-p stream))
          (:stream-element-type  (stream-element-type stream))
          (:close                (close stream :abort a1))
          (:write-char           (col-gray::stream-write-char stream a1))
          (:write-string         (col-gray::stream-write-string stream a1 a2 a3))
          (:terpri               (col-gray::stream-terpri stream))
          (:fresh-line           (col-gray::stream-fresh-line stream))
          (:finish-output        (col-gray::stream-finish-output stream))
          (:force-output         (col-gray::stream-force-output stream))
          (:clear-output         (col-gray::stream-clear-output stream))
          (:read-char            (col-gray::stream-read-char stream))
          (:read-char-no-hang    (col-gray::stream-read-char-no-hang stream))
          (:unread-char          (col-gray::stream-unread-char stream a1))
          (:peek-char            (col-gray::stream-peek-char stream))
          (:read-line            (col-gray::stream-read-line stream))
          (:listen               (col-gray::stream-listen stream))
          (:clear-input          (col-gray::stream-clear-input stream))
          (:read-byte            (col-gray::stream-read-byte stream))
          (:write-byte           (col-gray::stream-write-byte stream a1))
          (:read-sequence        (col-gray::stream-read-sequence stream a1 a2 a3))
          (:write-sequence       (col-gray::stream-write-sequence stream a1 a2 a3))
          (:file-position        (if (eq a1 :query)
                                     (col-gray::stream-file-position stream)
                                     (col-gray::stream-file-position stream a1)))
          (otherwise (error "Unknown Gray stream operation ~S on ~S" op stream)))))

;;; ============================================================================
;;; Export All Gray Streams Symbols from COL-GRAY
;;; ============================================================================

(let ((gpkg (find-package "COL-GRAY")))
  (dolist (sym '(col-gray::fundamental-stream
                 col-gray::fundamental-input-stream
                 col-gray::fundamental-output-stream
                 col-gray::fundamental-character-stream
                 col-gray::fundamental-binary-stream
                 col-gray::fundamental-character-input-stream
                 col-gray::fundamental-character-output-stream
                 col-gray::fundamental-binary-input-stream
                 col-gray::fundamental-binary-output-stream
                 col-gray::stream-read-char
                 col-gray::stream-unread-char
                 col-gray::stream-read-char-no-hang
                 col-gray::stream-peek-char
                 col-gray::stream-listen
                 col-gray::stream-read-line
                 col-gray::stream-clear-input
                 col-gray::stream-write-char
                 col-gray::stream-line-column
                 col-gray::stream-start-line-p
                 col-gray::stream-write-string
                 col-gray::stream-terpri
                 col-gray::stream-fresh-line
                 col-gray::stream-finish-output
                 col-gray::stream-force-output
                 col-gray::stream-clear-output
                 col-gray::stream-advance-to-column
                 col-gray::stream-read-byte
                 col-gray::stream-write-byte
                 col-gray::stream-read-sequence
                 col-gray::stream-write-sequence
                 col-gray::stream-file-position))
    (export sym gpkg)))

(setq *%clos-strict-gf* t)
