;;;; Come On Lisp — Cold Core Image Builder (build/cold.core)
;;;; Compiles all 20 ANSI CL core library files in src/core/ into a standalone
;;;; native ARM64 core image with full runtime macros and interactive REPL.
;;;; Works under BOTH SBCL (initial bootstrap) AND Come On Lisp (self-hosting)!

(in-package #:cl-user)

(defparameter *col-core-files*
  '("src/core/boot.lisp"
    "src/core/control.lisp"
    "src/core/lists.lisp"
    "src/core/unicode-data.lisp"
    "src/core/characters.lisp"
    "src/core/numbers.lisp"
    "src/core/arrays.lisp"
    "src/core/sequences.lisp"
    "src/core/hashtables.lisp"
    "src/core/packages.lisp"
    "src/core/structs.lisp"
    "src/core/types-rt.lisp"
    "src/core/streams.lisp"
    "src/core/pathnames.lisp"
    "src/core/reader.lisp"
    "src/core/printer.lisp"
    "src/core/format.lisp"
    "src/core/loop.lisp"
    "src/core/clos.lisp"
    "src/core/conditions.lisp"
    "src/core/gray-streams.lisp"
    "src/core/repl.lisp"
    "src/core/sys-ffi.lisp"))

(defun build-cold-core (&optional (out-path "build/cold.core"))
  (format t "~&=== Building Come On Lisp cold core: ~A ===~%" out-path)
  (finish-output)
  (let ((t0 (get-internal-real-time)))
    (col-comp:compile-files-to-core
     *col-core-files*
     out-path
     :speed 2 :safety 1 :debug 1
     :install-runtime-macros t
     :entry-form '(progn
                    (setq *default-pathname-defaults* (%getcwd-pathname))
                    (%col-main)))
    (let ((elapsed (/ (- (get-internal-real-time) t0)
                      (float internal-time-units-per-second 1.0d0))))
      (format t "~&=== Built ~A cleanly in ~,2F s ===~%" out-path elapsed)
      (finish-output))))
