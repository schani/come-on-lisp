;;;; Come On Lisp — Self-Hosting Full Core Builder (build/col.core)
;;;; Runs INSIDE Come On Lisp (cold.core or cold2.core) with ZERO SBCL and ZERO C:
;;;;   1. Loads the entire ARM64 optimizing compiler, Mach-O emitter & pure-Lisp runtime compiler
;;;;   2. Activates the native ARM64 JIT compiler (*jit-compile-hook*, *jit-eval-hook*, *jit-disassemble-hook*)
;;;;   3. Re-compiles EVERY compiler, assembler, Mach-O, and runtime builder file to native ARM64!
;;;;   4. Saves the self-hosted native image via SAVE-LISP-AND-DIE.

(in-package #:cl-user)

(defparameter *col-compiler-files*
  '("src/arch/arm64-abi.lisp"
    "src/arch/arm64-asm.lisp"
    "src/arch/macho-arm64.lisp"
    "src/compiler/jit.lisp"
    "src/compiler/fasl.lisp"
    "src/compiler/types.lisp"
    "src/compiler/ir.lisp"
    "src/compiler/regalloc.lisp"
    "src/compiler/optimize.lisp"
    "src/compiler/driver.lisp"
    "src/compiler/codegen-arm64.lisp"
    "src/compiler/frontend.lisp"
    "src/compiler/genesis.lisp"
    "src/runtime/sys-compiler.lisp"
    "src/runtime/trampolines.lisp"
    "src/runtime/gc.lisp"
    "src/runtime/bignum.lisp"
    "src/runtime/float.lisp"
    "src/runtime/hashtables.lisp"
    "src/runtime/os.lisp"
    "src/runtime/ffi-threads.lisp"
    "src/build-executable.lisp"))

(defun build-col-core (&optional (out-path "build/col.core"))
  (let ((t0 (get-internal-real-time)))
    (format t "~&=== Stage 1: Loading compiler & pure-Lisp runtime builder into COL ===~%")
    (finish-output)
    (load "src/load-compiler.lisp")
    (format t "~&=== Stage 2: Activating native ARM64 JIT & self-compiling all subsystems ===~%")
    (finish-output)
    (col-comp::install-jit-hooks)
    (dolist (f *col-compiler-files*)
      (format t "  [JIT] Compiling ~A...~%" f)
      (finish-output)
      (load f))
    (col-comp::bind-jit-hooks)
    ;; Only now: an interpreted compiler must not compile its own hot functions.
    (setq *jit-lexical-hook* #'col-comp::jit-compile-in-env)
    (let ((elapsed (/ (- (get-internal-real-time) t0)
                      (float internal-time-units-per-second 1.0d0))))
      (format t "~&=== Self-compiled to native ARM64 in ~,2F s; saving ~A ===~%"
              elapsed out-path)
      (finish-output))
    (save-lisp-and-die out-path)))
