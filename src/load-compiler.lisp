;;;; Come On Lisp — Portable Compiler & Pure-Lisp Runtime Loader

(let ((root (make-pathname :name nil :type nil
                           :defaults (or *load-truename* *default-pathname-defaults*))))
  (dolist (rel '("packages.lisp"
                 "arch/arm64-abi.lisp"
                 "arch/arm64-asm.lisp"
                 "arch/macho-arm64.lisp"
                 "compiler/types.lisp"
                 "compiler/ir.lisp"
                 "compiler/frontend.lisp"
                 "compiler/optimize.lisp"
                 "compiler/regalloc.lisp"
                 "compiler/codegen-arm64.lisp"
                 "compiler/genesis.lisp"
                 "compiler/driver.lisp"
                 "compiler/jit.lisp"
                 "compiler/fasl.lisp"
                 "runtime/sys-compiler.lisp"
                 "runtime/trampolines.lisp"
                 "runtime/gc.lisp"
                 "runtime/bignum.lisp"
                 "runtime/float.lisp"
                 "runtime/hashtables.lisp"
                 "runtime/os.lisp"
                 "runtime/ffi-threads.lisp"
                 "build-executable.lisp"))
    (load (merge-pathnames rel root))))
