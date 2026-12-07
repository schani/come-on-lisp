(asdf:defsystem #:mcclim-cocoa
  :description "Native macOS Cocoa/CoreGraphics McCLIM backend using Come On Lisp ARM64 FFI"
  :depends-on (#:mcclim-render)
  :serial t
  :components ((:file "package")
               (:file "objc-ffi")
               (:file "keys")
               (:file "port")
               (:file "render-fast")
               (:file "theme")))
