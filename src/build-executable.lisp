;;;; Come On Lisp — Pure-Lisp Standalone Executable Builder
;;;; Compiles the 100% pure-Lisp runtime (zero C, zero clang, zero ld, zero codesign)
;;;; into a standalone, SHA-256 signed macOS ARM64 Mach-O executable.

(in-package #:col-rt)

(defun build-col-executable (output-path)
  "Emit a standalone signed macOS ARM64 Mach-O COL executable to OUTPUT-PATH."
  (multiple-value-bind (lay text-sz data-sz n-imports)
      (sys-link-and-write-macho output-path 'col-main :ident "col")
    (declare (ignore lay))
    (format t "~&; Emitted pure-Lisp Mach-O executable ~A (~D B __TEXT, ~D B __DATA, ~D GOT imports)~%"
            output-path text-sz data-sz n-imports)
    output-path))
