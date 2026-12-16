;;;; Come On Lisp — Public COL System, POSIX, Process, ARM64 FFI & Pthread APIs
;;;; Exported from package COL for ASDF/UIOP, CFFI, Bordeaux-Threads, Usocket, CLX, etc.

(in-package #:cl-user)

;;; ============================================================================
;;; Extended POSIX & OS Primitives
;;; ============================================================================

(defun col::getenv (name)
  (%rt-call 52 (string name)))

(defun (setf col::getenv) (val name)
  (%rt-call 67 (string name) (when val (string val)))
  val)

(defun col::setenv (name value)
  (= (%rt-call 67 (string name) (when value (string value))) 0))

(defun col::unsetenv (name)
  (= (%rt-call 67 (string name) nil) 0))

(defun col::getcwd ()
  (%rt-call 47))

(defun col::chdir (path)
  (= (%rt-call 68 (namestring path)) 0))

(defun col::rmdir (path)
  (= (%rt-call 69 (namestring path)) 0))

(defun col::chmod (path mode)
  (= (%rt-call 70 (namestring path) mode) 0))

(defun col::getpid ()
  (%rt-call 71))

(defun col::gethostname ()
  (%rt-call 72))

(defun col::isatty (fd)
  (%rt-call 73 fd))

(defun col::poll-fd (fd events &optional (timeout-ms -1))
  (%rt-call 74 fd events timeout-ms))

(defun col::pipe ()
  "Create an OS pipe. Returns (values read-fd write-fd) or NIL on failure."
  (let ((p (%rt-call 75)))
    (when p (values (car p) (cdr p)))))

(defun col::spawn-process (argv &key (stdin-fd -1) (stdout-fd -1) (stderr-fd -1) close-fds)
  "Spawn a subprocess via posix_spawnp. ARGV is a list or vector of strings.
   Returns child PID (> 0) or -1 on error."
  (let* ((arg-list (if (listp argv) argv (coerce argv 'list)))
         (argc (length arg-list))
         (avec (%alloc-vec 8 argc 8))
         (i 0))
    (dolist (a arg-list)
      (%svset avec i (string a))
      (setq i (+ i 1)))
    (let* ((nclose (length close-fds))
           (fvec (if (and (< stdin-fd 0) (< stdout-fd 0) (< stderr-fd 0) (= nclose 0))
                     nil
                     (let ((v (%alloc-vec 8 (+ 3 nclose) 8))
                           (k 3))
                       (%svset v 0 stdin-fd)
                       (%svset v 1 stdout-fd)
                       (%svset v 2 stderr-fd)
                       (dolist (cfd close-fds)
                         (%svset v k cfd)
                         (setq k (+ k 1)))
                       v))))
      (%rt-call 76 avec fvec))))

(defun col::waitpid (pid &optional nohang)
  "Wait for child PID. Returns (values waited-pid raw-status exit-code term-sig)."
  (let* ((p (%rt-call 77 pid nohang))
         (wpid (car p))
         (st (cdr p))
         (sig (logand st #x7F))
         (exited (= sig 0))
         (code (if exited (ash (logand st #xFF00) -8) nil))
         (tsig (if exited nil sig)))
    (values wpid st code tsig)))

(defun col::kill (pid signal)
  (%rt-call 78 pid signal))

(defun col::lstat (path)
  (%rt-call 79 (namestring path)))

(defun col::stat (path)
  (%rt-call 43 (namestring path)))

(defun col::readlink (path)
  (%rt-call 80 (namestring path)))

(defun col::errno ()
  (%rt-call 94))

(defun col::fd-open (path flags mode)
  (%rt-call 37 (namestring path) flags mode))

(defun col::fd-close (fd)
  (%rt-call 38 fd))

(defun col::fd-read (fd buf start count)
  (%rt-call 39 fd buf start count))

(defun %array-byte-storage (array &optional copy-bits)
  (let ((size (array-total-size array)))
    (multiple-value-bind (data start) (%array-span-storage array 0 size)
      (let ((width (%simple-vector-element-width data)))
        (cond (width (values data (* start width) (* size width)))
              ((%otherp-wt data +wt-vec-u2+)
               (when (and copy-bits (logtest 3 (logior start size)))
                 (let ((copy (%alloc-vec +wt-vec-u2+ size 1)))
                   (dotimes (i size) (%packed-pair-set copy i (%packed-pair-ref data (+ start i))))
                   (return-from %array-byte-storage (values copy 0 (ceiling size 4)))))
               (unless (zerop (mod start 4)) (error "Unaligned two-bit array displacement."))
               (values data (floor start 4) (ceiling size 4)))
              ((simple-bit-vector-p data)
               (when (and copy-bits (logtest 7 (logior start size)))
                 (return-from %array-byte-storage
                   (values (%rt-call 392 data start size) 0 (ceiling size 8))))
               (unless (zerop (mod start 8))
                 (error "A bit-array SAP requires a byte-aligned displacement."))
               (values data (floor start 8) (ceiling size 8)))
              (t (error "Unsupported foreign array storage: ~S" array)))))))

(defun %array-byte-range (array offset length)
  (multiple-value-bind (data start size) (%array-byte-storage array t)
    (unless (and (typep offset 'unsigned-byte) (typep length 'unsigned-byte)
                 (<= (+ offset length) size))
      (error "Byte range exceeds the array's storage."))
    (values data (+ start offset))))

(defun col::fd-write (fd buf start count)
  (multiple-value-bind (data offset) (%array-byte-range buf start count)
    (%rt-call 40 fd data offset count)))

(defun col::fd-lseek (fd offset whence)
  (%rt-call 41 fd offset whence))

(defun col::make-fd-stream (fd direction &key (element-type 'character) pathname)
  (%make-fd-stream fd direction :element-type element-type :pathname pathname))

(defun col::command-line-arguments ()
  (command-line-arguments))

(defun col::exit (&optional (code 0))
  (quit code))

(defun col::quit (&optional (code 0))
  (quit code))

(defun col::gc (&key full)
  (gc :full full)
  (col::run-finalizers)
  nil)

;;; ============================================================================
;;; Pure-Lisp ARM64 Foreign Function Interface (SAPs, dlopen, mem-ref, ffi-call, callbacks)
;;; ============================================================================

(defun col::sap-p (x) (%sap-p x))
(defun col::make-sap (addr) (%rt-call 87 addr))
(defun col::null-sap () (%rt-call 87 0))
(defun col::sap-addr (sap) (%rt-call 88 sap))
(defun col::null-sap-p (sap) (and (%sap-p sap) (= (%rt-call 88 sap) 0)))
(defun col::sap+ (sap offset) (%rt-call 87 (+ (%rt-call 88 sap) offset)))
(defun col::sap= (a b) (and (%sap-p a) (%sap-p b) (= (%rt-call 88 a) (%rt-call 88 b))))
(defun col::vector-sap (vec)
  (multiple-value-bind (data offset) (%array-byte-storage vec)
    (%rt-call 108 data offset)))

(defun col::copy-array-to-sap (dst-sap array byte-offset byte-length)
  (multiple-value-bind (data offset) (%array-byte-range array byte-offset byte-length)
    (%rt-call 109 dst-sap data offset byte-length)))

(defun col::dlopen (path &optional (flags 2)) ; RTLD_NOW = 2 on macOS
  (%rt-call 81 (when path (namestring path)) flags))

(defun col::dlsym (handle name)
  (%rt-call 82 handle (string name)))

(defun col::dlclose (handle)
  (%rt-call 83 handle))

(defun col::dlerror ()
  (%rt-call 84))

(defun col::foreign-alloc (bytes)
  (%rt-call 85 bytes))

(defun col::foreign-free (sap)
  (%rt-call 86 sap))

(defun col::%ffi-mem-type-code (type)
  (if (integerp type)
      type
      (case type
        ((:unsigned-char :uchar :uint8) 0)
        ((:char :signed-char :int8) 1)
        ((:unsigned-short :ushort :uint16) 2)
        ((:short :int16) 3)
        ((:unsigned-int :uint :uint32) 4)
        ((:int :int32) 5)
        ((:unsigned-long :ulong :unsigned-long-long :ullong :uint64 :size) 6)
        ((:long :long-long :llong :int64 :ssize :ptrdiff) 7)
        ((:float) 8)
        ((:double) 9)
        ((:pointer :string) 10)
        (otherwise (error "Unknown FFI memory type: ~S" type)))))

(defun col::%ffi-ret-type-code (type)
  (if (integerp type)
      type
      (case type
        ((:void) 0)
        ((:unsigned-char :uchar :uint8) 1)
        ((:char :signed-char :int8) 2)
        ((:unsigned-short :ushort :uint16) 3)
        ((:short :int16) 4)
        ((:unsigned-int :uint :uint32) 5)
        ((:int :int32) 6)
        ((:unsigned-long :ulong :unsigned-long-long :ullong :uint64 :size) 7)
        ((:long :long-long :llong :int64 :ssize :ptrdiff) 8)
        ((:float) 9)
        ((:double) 10)
        ((:pointer :string) 11)
        ((:f64x2 :cgpoint :cgsize) 12)
        ((:f64x4 :cgrect) 13)
        (otherwise (error "Unknown FFI return type: ~S" type)))))

(defun col::mem-ref (sap type &optional (offset 0))
  (%rt-call 89 sap offset (col::%ffi-mem-type-code type)))

(defun (setf col::mem-ref) (val sap type &optional (offset 0))
  (%rt-call 90 sap offset (col::%ffi-mem-type-code type) val))

(defun col::%ffi-set-u64 (vec idx val)
  "Store full 64-bit two's-complement integer VAL (fixnum or bignum) at slot IDX of VEC."
  (let ((lo (logand val #xFFFFFFFF))
        (hi (logand (ash val -32) #xFFFFFFFF))
        (w (* idx 2)))
    (%raw-u32-set vec w lo)
    (%raw-u32-set vec (+ w 1) hi)))

(defun col::%ffi-encode-arg-u64 (type val)
  "Encode Lisp VAL as raw 64-bit integer/bit-pattern for ARM64 AAPCS64 register/stack slot."
  (case type
    ((:pointer)
     (cond
       ((%sap-p val) (%rt-call 88 val))
       ((null val) 0)
       ((integerp val) (logand val #xFFFFFFFFFFFFFFFF))
       (t (error "FFI-CALL: expected pointer/SAP, got ~S" val))))
    ((:float)
     (logand (%sfloat-bits (%to-single val)) #xFFFFFFFF))
    ((:unsigned-char :uchar :uint8) (logand val #xFF))
    ((:char :signed-char :int8) (logand val #xFFFFFFFFFFFFFFFF))
    ((:unsigned-short :ushort :uint16) (logand val #xFFFF))
    ((:short :int16) (logand val #xFFFFFFFFFFFFFFFF))
    ((:unsigned-int :uint :uint32) (logand val #xFFFFFFFF))
    ((:int :int32) (logand val #xFFFFFFFFFFFFFFFF))
    (otherwise
     (cond
       ((%sap-p val) (%rt-call 88 val))
       ((null val) 0)
       ((integerp val) (logand val #xFFFFFFFFFFFFFFFF))
       (t (error "FFI-CALL: cannot marshal ~S as ~S" val type))))))

(defun col::%ffi-stack-width (type)
  (case type
    ((:unsigned-char :uchar :uint8 :char :signed-char :int8) 1)
    ((:unsigned-short :ushort :uint16 :short :int16) 2)
    ((:unsigned-int :uint :uint32 :int :int32 :float) 4)
    (otherwise 8)))

(defun col::%ffi-arguments (types fixed-args function)
  ;; Apple arm64 packs fixed spills at natural alignment. Variadic slots are words.
  (let ((ngp 0) (nfp 0) (bytes 0) (index 0))
    (dolist (type types bytes)
      (let* ((vararg (and fixed-args (>= index fixed-args)))
             (type (if (and vararg (eq type :float)) :double type))
             (fp (member type '(:float :double))))
        (cond ((and (not vararg) fp (< nfp 8))
               (when function (funcall function type :fp nfp 8))
               (incf nfp))
              ((and (not vararg) (not fp) (< ngp 8))
               (when function (funcall function type :gp ngp 8))
               (incf ngp))
              (t
               (let* ((width (if vararg 8 (col::%ffi-stack-width type)))
                      (offset (logand (+ bytes (1- width)) (- width))))
                 (when function (funcall function type :stack offset width))
                 (setq bytes (+ offset width))))))
      (incf index))))

(defun col::ffi-call (fn-sap ret-type arg-types arg-values &key fixed-args)
  "Call a foreign function using the Darwin arm64 ABI. FIXED-ARGS counts named
   arguments of a variadic function."
  (unless (= (length arg-types) (length arg-values))
    (error "FFI-CALL requires a value for each argument type."))
  (let* ((gp (%alloc-vec 15 8 8))
         (fp (%alloc-vec 15 8 8))
         (bytes (col::%ffi-arguments arg-types fixed-args nil))
         (stk (when (plusp bytes) (%alloc-vec 15 (ceiling bytes 8) 8))))
    (col::%ffi-arguments
     arg-types fixed-args
     (lambda (type location offset width)
       (let* ((val (pop arg-values))
              (dst (case location (:gp gp) (:fp fp) (:stack stk)))
              (slot (if (eq location :stack) (floor offset width) offset)))
         (if (eq type :double)
             (%raw-f64-set dst slot (%to-double val))
             (let ((raw (col::%ffi-encode-arg-u64 type val)))
               (case width
                 (1 (%raw-u8-set dst slot (logand raw #xFF)))
                 (2 (%raw-u16-set dst slot (logand raw #xFFFF)))
                 (4 (%raw-u32-set dst slot (logand raw #xFFFFFFFF)))
                 (8 (col::%ffi-set-u64 dst slot raw))))))))
    (%rt-call 91 fn-sap gp fp stk (col::%ffi-ret-type-code ret-type))))

;;; Callback Registry & Universal Dispatcher
(defvar col::*ffi-callbacks* (make-hash-table :test 'eql))
(defvar col::*ffi-callback-next-id* 1)
(defvar col::*ffi-cb-installed* nil)

(defun col::%ffi-global-cb-dispatch ()
  (let* ((info (%rt-call 93 nil)) ; #(id gp-sap fp-sap ret-sap)
         (id (svref info 0))
         (gp-sap (svref info 1))
         (fp-sap (svref info 2))
         (ret-sap (svref info 3))
         (entry (gethash id col::*ffi-callbacks*)))
    (when entry
      (let* ((fn (first entry))
             (ret-type (second entry))
             (arg-types (third entry))
             (ngp 0)
             (nfp 0)
             (args nil))
        (dolist (ty arg-types)
          (let ((is-fp (or (eq ty :float) (eq ty :double))))
            (if is-fp
                (progn
                  (push (col::mem-ref fp-sap ty (* nfp 8)) args)
                  (setq nfp (+ nfp 1)))
                (progn
                  (push (col::mem-ref gp-sap ty (* ngp 8)) args)
                  (setq ngp (+ ngp 1))))))
        (let ((res (apply fn (nreverse args))))
          (unless (eq ret-type :void)
            (cond
              ((eq ret-type :float)
               (setf (col::mem-ref ret-sap :float 8) (%to-single res)))
              ((eq ret-type :double)
               (setf (col::mem-ref ret-sap :double 8) (%to-double res)))
              (t
               (setf (col::mem-ref ret-sap :uint64 0)
                     (col::%ffi-encode-arg-u64 ret-type res)))))))))
  nil)

(defun col::make-callback (fn ret-type arg-types)
  "Create a native ARM64 C-callable function pointer (SAP) invoking Lisp FN."
  (unless col::*ffi-cb-installed*
    (%rt-call 93 #'col::%ffi-global-cb-dispatch)
    (setq col::*ffi-cb-installed* t))
  (let* ((id col::*ffi-callback-next-id*)
         (sap (%rt-call 92 id)))
    (setq col::*ffi-callback-next-id* (+ id 1))
    (setf (gethash id col::*ffi-callbacks*) (list fn ret-type arg-types sap))
    sap))

;;; ============================================================================
;;; Real OS Pthreads, Mutexes & Condition Variables (for Bordeaux-Threads & Lem)
;;; ============================================================================

(defstruct (col::thread (:constructor col::%make-thread-obj)
                        (:predicate col::thread-p)
                        (:conc-name %col-thr-))
  sap
  (name "anonymous")
  (alive-p t)
  result)

(defun col::thread-sap (th) (%col-thr-sap th))
(defun (setf col::thread-sap) (v th) (setf (%col-thr-sap th) v))
(defun col::thread-name (th) (%col-thr-name th))
(defun col::thread-alive-p (th) (%col-thr-alive-p th))
(defun (setf col::thread-alive-p) (v th) (setf (%col-thr-alive-p th) v))
(defun col::thread-result (th) (%col-thr-result th))
(defun (setf col::thread-result) (v th) (setf (%col-thr-result th) v))

(defstruct (col::mutex (:constructor col::%make-mutex-obj)
                       (:predicate col::mutex-p)
                       (:conc-name %col-mtx-))
  sap
  (name nil)
  (recursive-p nil))

(defun col::mutex-sap (m) (%col-mtx-sap m))
(defun col::mutex-name (m) (%col-mtx-name m))
(defun col::mutex-recursive-p (m) (%col-mtx-recursive-p m))

(defstruct (col::condition-variable (:constructor col::%make-condvar-obj)
                                    (:predicate col::condition-variable-p)
                                    (:conc-name %col-cv-))
  sap
  (name nil))

(defun col::condition-variable-sap (cv) (%col-cv-sap cv))
(defun col::condition-variable-name (cv) (%col-cv-name cv))

(defvar col::*all-threads* nil)
(defvar col::*thread-sap-map* (make-hash-table :test 'eql))
(defvar col::*main-thread-obj* nil)

(defun col::%ensure-main-thread ()
  (unless col::*main-thread-obj*
    (let* ((sap (%rt-call 96))
           (addr (%rt-call 88 sap))
           (th (col::%make-thread-obj :sap sap :name "main-thread" :alive-p t)))
      (setq col::*main-thread-obj* th)
      (setf (gethash addr col::*thread-sap-map*) th)
      (push th col::*all-threads*)))
  col::*main-thread-obj*)

(defun col::current-thread ()
  (col::%ensure-main-thread)
  (let* ((sap (%rt-call 96))
         (addr (%rt-call 88 sap)))
    (or (gethash addr col::*thread-sap-map*)
        col::*main-thread-obj*)))

(defun col::all-threads ()
  (col::%ensure-main-thread)
  (remove-if-not #'col::thread-alive-p col::*all-threads*))

(defun col::make-thread (function &key (name "anonymous"))
  (col::%ensure-main-thread)
  (let* ((th-obj (col::%make-thread-obj :name (or name "anonymous") :alive-p t))
         (wrapper
           (lambda ()
             (unwind-protect
                  (let ((res (catch th-obj (funcall function))))
                    (setf (col::thread-result th-obj) res)
                    res)
               (setf (col::thread-alive-p th-obj) nil)))))
    ;; Register the thread before it can run.
    (%without-preemption ()
      (let ((sap (%rt-call 95 wrapper)))
        (setf (col::thread-sap th-obj) sap)
        (setf (gethash (%rt-call 88 sap) col::*thread-sap-map*) th-obj)
        (push th-obj col::*all-threads*)))
    th-obj))

(defun col::join-thread (thread)
  (let ((sap (col::thread-sap thread)))
    (when sap
      (let ((res (%rt-call 97 sap))
            (addr (%rt-call 88 sap)))
        (setf (col::thread-alive-p thread) nil)
        (setf (col::thread-sap thread) nil)
        (%without-preemption ()
          (remhash addr col::*thread-sap-map*)
          (setq col::*all-threads* (delete thread col::*all-threads* :test #'eq)))
        res))))

(defun col::thread-yield ()
  (%rt-call 98)
  (col::check-pending-interrupt)
  nil)

(defun col::interrupt-thread (thread function)
  (let* ((current (col::current-thread))
         (sap (col::thread-sap thread)))
    (when sap
      (if (eq thread current)
          (funcall function)
          (let ((fn (if (functionp function) function (lambda () (funcall function)))))
            (%rt-call 99 sap fn)))))
  t)

(defun col::destroy-thread (thread)
  (let ((sap (col::thread-sap thread)))
    (when sap
      (col::interrupt-thread thread (lambda () (throw thread nil)))))
  t)

(defun col::check-pending-interrupt ()
  (let ((fn (%rt-call 101)))
    (when fn
      (multiple-value-prog1 (funcall fn)
        (loop for next = (%rt-call 101) while next do (funcall next))))))

(defun sleep (seconds)
  (unless (and (realp seconds) (>= seconds 0)) (%type-error seconds '(real 0)))
  (col::check-pending-interrupt)
  (when (> seconds 0)
    (%rt-call 56 (truncate (* (%to-double seconds) 1000000000.0d0)))
    (col::check-pending-interrupt))
  nil)

(defun col::make-mutex (&key name recursive)
  (col::%make-mutex-obj :sap (%rt-call 102 recursive)
                        :name name
                        :recursive-p (not (null recursive))))

(defun col::acquire-mutex (mutex &key (wait-p t))
  (%rt-call 103 (col::mutex-sap mutex) wait-p))

(defun col::release-mutex (mutex)
  (%rt-call 104 (col::mutex-sap mutex))
  nil)

(defmacro col::with-mutex ((mutex) &body body)
  (let ((m (gensym "MTX-")))
    `(let ((,m ,mutex))
       (col::acquire-mutex ,m)
       (unwind-protect (progn ,@body)
         (col::release-mutex ,m)))))

(defun col::make-condition-variable (&key name)
  (col::%make-condvar-obj :sap (%rt-call 105) :name name))

(defun col::condition-wait (cv mutex &key timeout)
  (let ((tmo-ns (when timeout
                  (max 0 (truncate (* (%to-double timeout) 1000000000.0d0))))))
    (col::check-pending-interrupt)
    (prog1 (%rt-call 106 (col::condition-variable-sap cv) (col::mutex-sap mutex) tmo-ns)
      (col::check-pending-interrupt))))

(defun col::condition-notify (cv)
  (%rt-call 107 (col::condition-variable-sap cv) nil)
  nil)

(defun col::condition-broadcast (cv)
  (%rt-call 107 (col::condition-variable-sap cv) t)
  nil)

;;; ============================================================================
;;; Weak Pointers & Finalizers (for trivial-garbage)
;;; ============================================================================

(defstruct (col::weak-pointer (:constructor col::%make-wp)
                              (:predicate col::weak-pointer-p)
                              (:conc-name %col-wp-))
  value)

(defun col::make-weak-pointer (object)
  ;; A zero layout identifies the collector's private two-slot weak cell.
  (let ((cell (%alloc-instance 0 2)))
    (%inst-set cell 0 object)
    (%inst-set cell 1 t)
    (col::%make-wp :value cell)))

(defun col::weak-pointer-value (wp)
  (let ((cell (%col-wp-value wp)))
    (values (%inst-ref cell 0) (%inst-ref cell 1))))

(defvar col::*finalizers* nil)

(defun col::finalize (object function)
  (push (cons (col::make-weak-pointer object) function) col::*finalizers*)
  object)

(defun col::cancel-finalization (object)
  (setq col::*finalizers*
        (delete-if (lambda (entry)
                     (multiple-value-bind (value live) (col::weak-pointer-value (car entry))
                       (and live (eq value object))))
                   col::*finalizers*))
  object)

(defun col::run-finalizers ()
  (dolist (entry col::*finalizers*)
    (unless (nth-value 1 (col::weak-pointer-value (car entry)))
      (when (member entry col::*finalizers*)
        (setq col::*finalizers* (delete entry col::*finalizers*))
        (funcall (cdr entry))))))

;;; ============================================================================
;;; Export all public COL system API symbols
;;; ============================================================================

(export '(col::getenv col::setenv col::unsetenv
          col::getcwd col::chdir col::rmdir col::chmod
          col::getpid col::gethostname col::isatty
          col::poll-fd col::pipe col::spawn-process col::waitpid col::kill
          col::lstat col::stat col::readlink col::errno
          col::fd-open col::fd-close col::fd-read col::fd-write col::fd-lseek
          col::make-fd-stream col::command-line-arguments
          col::exit col::quit col::gc col::with-underflow-traps
          col::sap-p col::make-sap col::null-sap col::null-sap-p
          col::sap-addr col::sap+ col::sap= col::vector-sap
          col::dlopen col::dlsym col::dlclose col::dlerror
          col::foreign-alloc col::foreign-free
          col::mem-ref col::ffi-call col::make-callback
          col::thread col::thread-p col::thread-name col::thread-alive-p
          col::make-thread col::current-thread col::all-threads
          col::join-thread col::thread-yield col::interrupt-thread
          col::destroy-thread col::check-pending-interrupt
          col::mutex col::mutex-p col::mutex-name
          col::make-mutex col::acquire-mutex col::release-mutex col::with-mutex
          col::condition-variable col::condition-variable-p
          col::condition-variable-name
          col::make-condition-variable col::condition-wait
          col::condition-notify col::condition-broadcast
          col::hash-table-weakness
          col::weak-pointer col::weak-pointer-p
          col::make-weak-pointer col::weak-pointer-value
          col::finalize col::cancel-finalization
          col::package-local-nicknames col::add-package-local-nickname
          col::remove-package-local-nickname col::package-locally-nicknamed-by-list)
        "COL")
