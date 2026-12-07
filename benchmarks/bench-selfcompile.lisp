;;;; Come On Lisp — Compiler Self-Compilation Speed Benchmark (COL vs SBCL)
;;;; Runs the EXACT SAME COL compiler workload on both Come On Lisp (build/col2.core)
;;;; and SBCL 2.6.9, producing identical native ARM64 machine code:
;;;;   1. Compile all 20 ANSI CL core library files -> relocatable .core image
;;;;   2. Compile all 18 compiler + arch + Mach-O + pure-Lisp runtime files -> ARM64 units
;;;;   3. Emit standalone SHA-256 signed macOS ARM64 Mach-O executable

(in-package #:cl-user)

(defparameter *bench-core-files*
  '("src/core/boot.lisp"
    "src/core/control.lisp"
    "src/core/lists.lisp"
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
    "src/core/repl.lisp"))

(defparameter *bench-compiler-files*
  '("src/arch/arm64-abi.lisp"
    "src/arch/arm64-asm.lisp"
    "src/arch/macho-arm64.lisp"
    "src/compiler/types.lisp"
    "src/compiler/ir.lisp"
    "src/compiler/frontend.lisp"
    "src/compiler/optimize.lisp"
    "src/compiler/regalloc.lisp"
    "src/compiler/codegen-arm64.lisp"
    "src/compiler/genesis.lisp"
    "src/compiler/driver.lisp"
    "src/compiler/jit.lisp"
    "src/runtime/sys-compiler.lisp"))

(defun sc-now-ms ()
  (/ (float (floor (* (get-internal-real-time) 1000000000)
                   internal-time-units-per-second)
            1.0d0)
     1000000.0d0))

(defun run-selfcompile-bench ()
  (format t "~&========================================================================~%")
  (format t " Compiler Self-Compilation Speed (~A ~A)~%"
          (lisp-implementation-type) (lisp-implementation-version))
  (format t "========================================================================~%")
  (finish-output)
  ;; Warmup Mach-O emitter once
  (col-rt:build-col-executable "/tmp/col-bench-warmup")
  (let ((col-comp::*jit-runtime-mode* nil)
        (col-comp::*compile-speed* 2)
        (col-comp::*compile-safety* 1)
        (col-comp::*compile-debug* 1)
        (col-comp::*compile-macros* (make-hash-table :test 'eq))
        (col-comp::*compile-specials* (make-hash-table :test 'eq))
        (col-comp::*compile-constants* (make-hash-table :test 'eq))
        (col-comp::*compile-ftypes* (make-hash-table :test 'eq))
        (col-comp::*compile-inline-fns* (make-hash-table :test 'eq)))
    (col-comp::install-bootstrap-macros)
    ;; 1. Compile all 20 ANSI CL core files -> /tmp/col-bench-cold.core
    (let* ((t0 (sc-now-ms))
           (state (col-comp::make-cold-build-state)))
      (dolist (path *bench-core-files*)
        (let ((*package* (find-package "CL-USER"))
              (eof (cons nil nil)))
          (with-open-file (in path :direction :input)
            (loop
              (let ((form (read in nil eof)))
                (when (eq form eof) (return))
                (col-comp::cold-compile-toplevel-form state form))))))
      (col-comp::finalize-cold-core
       state "/tmp/col-bench-cold.core"
       :entry-form '(progn (setq *default-pathname-defaults* (%getcwd-pathname)) (%col-main))
       :install-runtime-macros t)
      (let* ((dt1 (- (sc-now-ms) t0))
             ;; 2. Compile all 13 compiler + arch + Mach-O + sys-compiler files
             (t1 (sc-now-ms))
             (cstate (col-comp::make-cold-build-state)))
        (dolist (path *bench-compiler-files*)
          (let ((*package* (find-package "CL-USER"))
                (eof (cons nil nil)))
            (with-open-file (in path :direction :input)
              (loop
                (let ((form (read in nil eof)))
                  (when (eq form eof) (return))
                  (if (and (consp form) (eq (car form) 'in-package))
                      (let ((pkg (find-package (second form))))
                        (when pkg (setq *package* pkg)))
                      (col-comp::cold-compile-toplevel-form cstate form)))))))
        (let* ((dt2 (- (sc-now-ms) t1))
               (n-defuns (col-comp::cold-build-state-defuns-count cstate))
               ;; 3. Compile pure-Lisp runtime (trampolines/gc/bignum/os) & emit signed ARM64 Mach-O
               (t2 (sc-now-ms)))
          (col-rt:build-col-executable "/tmp/col-bench-bin")
          (let* ((dt3 (- (sc-now-ms) t2))
                 (total (+ dt1 dt2 dt3)))
            (format t "  ~36A ~8,2F ms~%" "Compile 20 core files -> .core" dt1)
            (format t "  ~36A ~8,2F ms   (~D compiled fns)~%"
                    "Compile 13 compiler+arch files" dt2 n-defuns)
            (format t "  ~36A ~8,2F ms~%" "Compile runtime + emit Mach-O bin" dt3)
            (format t "------------------------------------------------------------------------~%")
            (format t "  ~36A ~8,2F ms~%" "TOTAL SELF-COMPILATION" total)
            (format t "========================================================================~%")
            (finish-output)))))))

(run-selfcompile-bench)
