(in-package #:mcclim-cocoa)

;;; ============================================================================
;;; Pure-Lisp macOS ARM64 FFI Bindings for Objective-C, AppKit, CoreGraphics,
;;; CoreFoundation, and QuartzCore (zero C shims, zero third-party libraries)
;;; ============================================================================

(defvar *objc-initialized* nil)
(defvar *fn-objc-get-class* nil)
(defvar *fn-sel-register-name* nil)
(defvar *fn-objc-msg-send* nil)

(defvar *fn-cf-release* nil)
(defvar *fn-cf-data-create* nil)

(defvar *fn-cg-color-space-create-rgb* nil)
(defvar *fn-cg-color-space-release* nil)
(defvar *fn-cg-data-provider-create-with-cfdata* nil)
(defvar *fn-cg-data-provider-release* nil)
(defvar *fn-cg-image-create* nil)
(defvar *fn-cg-image-release* nil)

(defvar *cg-device-rgb* nil)
(defvar *ns-default-run-loop-mode* nil)
(defvar *ns-app* nil)

(defvar *selector-cache* (make-hash-table :test #'equal))
(defvar *class-cache* (make-hash-table :test #'equal))

;;; ----------------------------------------------------------------------------
;;; UTF-8 Foreign String Utilities
;;; ----------------------------------------------------------------------------

(defun string-to-utf8-bytes (str)
  (let ((bytes (make-array 0 :element-type '(unsigned-byte 8)
                             :adjustable t :fill-pointer 0)))
    (loop for i below (length str)
          for ch = (char str i)
          for code = (char-code ch) do
            (cond
              ((< code #x80)
               (vector-push-extend code bytes))
              ((< code #x800)
               (vector-push-extend (logior #xC0 (ash code -6)) bytes)
               (vector-push-extend (logior #x80 (logand code #x3F)) bytes))
              ((< code #x10000)
               (vector-push-extend (logior #xE0 (ash code -12)) bytes)
               (vector-push-extend (logior #x80 (logand (ash code -6) #x3F)) bytes)
               (vector-push-extend (logior #x80 (logand code #x3F)) bytes))
              (t
               (vector-push-extend (logior #xF0 (ash code -18)) bytes)
               (vector-push-extend (logior #x80 (logand (ash code -12) #x3F)) bytes)
               (vector-push-extend (logior #x80 (logand (ash code -6) #x3F)) bytes)
               (vector-push-extend (logior #x80 (logand code #x3F)) bytes))))
    (vector-push-extend 0 bytes)
    bytes))

(defun alloc-c-string (str)
  (let* ((bytes (string-to-utf8-bytes str))
         (len (length bytes))
         (sap (col::foreign-alloc len)))
    (loop for i below len do
      (setf (col::mem-ref sap :uint8 i) (aref bytes i)))
    sap))

(defmacro with-c-string ((var str) &body body)
  `(let ((,var (alloc-c-string ,str)))
     (unwind-protect
          (progn ,@body)
       (col::foreign-free ,var))))

(defun c-string-to-lisp (sap)
  (if (or (null sap) (col::null-sap-p sap))
      ""
      (let ((chars (make-array 0 :element-type 'character
                                 :adjustable t :fill-pointer 0))
            (i 0))
        (loop
          (let ((b0 (col::mem-ref sap :uint8 i)))
            (when (= b0 0) (return))
            (incf i)
            (cond
              ((< b0 #x80)
               (vector-push-extend (code-char b0) chars))
              ((= (logand b0 #xE0) #xC0)
               (let ((b1 (col::mem-ref sap :uint8 i)))
                 (when (= b1 0) (return))
                 (incf i)
                 (vector-push-extend
                  (code-char (logior (ash (logand b0 #x1F) 6)
                                     (logand b1 #x3F)))
                  chars)))
              ((= (logand b0 #xF0) #xE0)
               (let ((b1 (col::mem-ref sap :uint8 i))
                     (b2 (col::mem-ref sap :uint8 (+ i 1))))
                 (when (or (= b1 0) (= b2 0)) (return))
                 (incf i 2)
                 (vector-push-extend
                  (code-char (logior (ash (logand b0 #x0F) 12)
                                     (ash (logand b1 #x3F) 6)
                                     (logand b2 #x3F)))
                  chars)))
              ((= (logand b0 #xF8) #xF0)
               (let ((b1 (col::mem-ref sap :uint8 i))
                     (b2 (col::mem-ref sap :uint8 (+ i 1)))
                     (b3 (col::mem-ref sap :uint8 (+ i 2))))
                 (when (or (= b1 0) (= b2 0) (= b3 0)) (return))
                 (incf i 3)
                 (vector-push-extend
                  (code-char (logior (ash (logand b0 #x07) 18)
                                     (ash (logand b1 #x3F) 12)
                                     (ash (logand b2 #x3F) 6)
                                     (logand b3 #x3F)))
                  chars)))
              (t
               (vector-push-extend #\? chars)))))
        (coerce chars 'simple-string))))

(defun sap-null-p (sap)
  (or (null sap) (col::null-sap-p sap)))

;;; ----------------------------------------------------------------------------
;;; Framework Loading & Core Objective-C Primitives
;;; ----------------------------------------------------------------------------

(defun ensure-objc-frameworks ()
  (unless *objc-initialized*
    (let ((libobjc (col::dlopen "/usr/lib/libobjc.A.dylib"))
          (cf (col::dlopen "/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation"))
          (cg (col::dlopen "/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics"))
          (appkit (col::dlopen "/System/Library/Frameworks/AppKit.framework/AppKit"))
          (quartz (col::dlopen "/System/Library/Frameworks/QuartzCore.framework/QuartzCore")))
      (declare (ignore quartz))
      (unless (and libobjc cf cg appkit)
        (error "mcclim-cocoa: failed to dlopen macOS system frameworks"))
      (setf *fn-objc-get-class* (col::dlsym libobjc "objc_getClass")
            *fn-sel-register-name* (col::dlsym libobjc "sel_registerName")
            *fn-objc-msg-send* (col::dlsym libobjc "objc_msgSend")
            *fn-cf-release* (col::dlsym cf "CFRelease")
            *fn-cf-data-create* (col::dlsym cf "CFDataCreate")
            *fn-cg-color-space-create-rgb* (col::dlsym cg "CGColorSpaceCreateDeviceRGB")
            *fn-cg-color-space-release* (col::dlsym cg "CGColorSpaceRelease")
            *fn-cg-data-provider-create-with-cfdata*
            (col::dlsym cg "CGDataProviderCreateWithCFData")
            *fn-cg-data-provider-release* (col::dlsym cg "CGDataProviderRelease")
            *fn-cg-image-create* (col::dlsym cg "CGImageCreate")
            *fn-cg-image-release* (col::dlsym cg "CGImageRelease"))
      (setf *cg-device-rgb*
            (col::ffi-call *fn-cg-color-space-create-rgb* :pointer nil nil))
      (let ((mode-sym (col::dlsym appkit "NSDefaultRunLoopMode")))
        (setf *ns-default-run-loop-mode*
              (if (and mode-sym (not (col::null-sap-p mode-sym)))
                  (col::mem-ref mode-sym :pointer 0)
                  nil)))
      (clrhash *selector-cache*)
      (clrhash *class-cache*)
      (setf *objc-initialized* t))))

(defun objc-class (name)
  (or (gethash name *class-cache*)
      (let ((cls (with-c-string (cs name)
                   (col::ffi-call *fn-objc-get-class* :pointer '(:pointer) (list cs)))))
        (when (sap-null-p cls)
          (error "mcclim-cocoa: Objective-C class ~S not found" name))
        (setf (gethash name *class-cache*) cls)
        cls)))

(defun objc-sel (name)
  (or (gethash name *selector-cache*)
      (let ((sel (with-c-string (cs name)
                   (col::ffi-call *fn-sel-register-name* :pointer '(:pointer) (list cs)))))
        (setf (gethash name *selector-cache*) sel)
        sel)))

(defun objc-send (target sel-name ret-type &optional arg-types arg-values)
  (col::ffi-call *fn-objc-msg-send*
                 ret-type
                 (list* :pointer :pointer arg-types)
                 (list* target (objc-sel sel-name) arg-values)))

(defun objc-send-ptr (target sel-name &optional arg-types arg-values)
  (objc-send target sel-name :pointer arg-types arg-values))

(defun objc-send-void (target sel-name &optional arg-types arg-values)
  (objc-send target sel-name :void arg-types arg-values))

(defun objc-send-u64 (target sel-name &optional arg-types arg-values)
  (objc-send target sel-name :uint64 arg-types arg-values))

(defun objc-send-i64 (target sel-name &optional arg-types arg-values)
  (objc-send target sel-name :int64 arg-types arg-values))

(defun objc-send-u16 (target sel-name &optional arg-types arg-values)
  (objc-send target sel-name :uint16 arg-types arg-values))

(defun objc-send-u8 (target sel-name &optional arg-types arg-values)
  (objc-send target sel-name :uint8 arg-types arg-values))

(defun objc-send-f64 (target sel-name &optional arg-types arg-values)
  (objc-send target sel-name :double arg-types arg-values))

(defun objc-send-point (target sel-name &optional arg-types arg-values)
  (objc-send target sel-name :cgpoint arg-types arg-values))

(defun objc-send-rect (target sel-name &optional arg-types arg-values)
  (objc-send target sel-name :cgrect arg-types arg-values))

;;; ----------------------------------------------------------------------------
;;; Autorelease Pool & NSString Helpers
;;; ----------------------------------------------------------------------------

(defmacro with-autorelease-pool (&body body)
  (let ((pool (gensym "POOL")))
    `(let ((,pool (objc-send-ptr (objc-send-ptr (objc-class "NSAutoreleasePool") "alloc")
                                 "init")))
       (unwind-protect
            (progn ,@body)
         (objc-send-void ,pool "drain")))))

(defun make-nsstring (str)
  (with-c-string (cs str)
    (objc-send-ptr (objc-class "NSString")
                   "stringWithUTF8String:"
                   '(:pointer) (list cs))))

(defun nsstring-to-lisp (nsstr)
  (if (sap-null-p nsstr)
      ""
      (let ((cstr (objc-send-ptr nsstr "UTF8String")))
        (c-string-to-lisp cstr))))

(defun default-run-loop-mode ()
  (or *ns-default-run-loop-mode*
      (setf *ns-default-run-loop-mode*
            (let ((s (make-nsstring "kCFRunLoopDefaultMode")))
              (objc-send-ptr s "retain")
              s))))

;;; ----------------------------------------------------------------------------
;;; NSApplication Initialization
;;; ----------------------------------------------------------------------------

(defconstant +ns-app-activation-policy-regular+ 0)

(defconstant +ns-window-style-borderless+     0)
(defconstant +ns-window-style-titled+         1)
(defconstant +ns-window-style-closable+       2)
(defconstant +ns-window-style-miniaturizable+ 4)
(defconstant +ns-window-style-resizable+      8)

(defconstant +ns-window-style-standard+
  (logior +ns-window-style-titled+
          +ns-window-style-closable+
          +ns-window-style-miniaturizable+
          +ns-window-style-resizable+))

(defconstant +ns-backing-store-buffered+ 2)

(defconstant +ns-event-type-left-mouse-down+      1)
(defconstant +ns-event-type-left-mouse-up+        2)
(defconstant +ns-event-type-right-mouse-down+     3)
(defconstant +ns-event-type-right-mouse-up+       4)
(defconstant +ns-event-type-mouse-moved+          5)
(defconstant +ns-event-type-left-mouse-dragged+   6)
(defconstant +ns-event-type-right-mouse-dragged+  7)
(defconstant +ns-event-type-key-down+             10)
(defconstant +ns-event-type-key-up+               11)
(defconstant +ns-event-type-flags-changed+        12)
(defconstant +ns-event-type-scroll-wheel+         22)
(defconstant +ns-event-type-other-mouse-down+     25)
(defconstant +ns-event-type-other-mouse-up+       26)
(defconstant +ns-event-type-other-mouse-dragged+  27)

(defconstant +ns-event-mask-any+ #xFFFFFFFFFFFFFFFF)

(defconstant +ns-mod-shift+   (ash 1 17))
(defconstant +ns-mod-control+ (ash 1 18))
(defconstant +ns-mod-option+  (ash 1 19))
(defconstant +ns-mod-command+ (ash 1 20))

;;; kCGBitmapByteOrder32Little (2 << 12) | kCGImageAlphaNoneSkipFirst (6)
;;; Matches McCLIM 32-bit 0xAARRGGBB on little-endian ARM64 with zero byte-swapping!
(defconstant +cg-bitmap-info-argb32-host+ #x2006)

(defun setup-basic-menu-bar (app)
  (let* ((menubar (objc-send-ptr (objc-send-ptr (objc-class "NSMenu") "alloc") "init"))
         (app-item (objc-send-ptr (objc-send-ptr (objc-class "NSMenuItem") "alloc") "init"))
         (app-menu (objc-send-ptr (objc-send-ptr (objc-class "NSMenu") "alloc") "init"))
         (quit-title (make-nsstring "Quit Climacs"))
         (quit-key (make-nsstring "q"))
         (quit-item (objc-send-ptr
                     (objc-send-ptr (objc-class "NSMenuItem") "alloc")
                     "initWithTitle:action:keyEquivalent:"
                     '(:pointer :pointer :pointer)
                     (list quit-title (objc-sel "terminate:") quit-key))))
    (objc-send-void menubar "addItem:" '(:pointer) (list app-item))
    (objc-send-void app-menu "addItem:" '(:pointer) (list quit-item))
    (objc-send-void app-item "setSubmenu:" '(:pointer) (list app-menu))
    (objc-send-void app "setMainMenu:" '(:pointer) (list menubar))))

(defvar *cocoa-headless* nil
  "When non-NIL (or env MCCLIM_COCOA_HEADLESS=1), keep NSWindows off-screen without activating AppKit.")

(defun cocoa-headless-p ()
  (or *cocoa-headless*
      (let ((v (uiop:getenv "MCCLIM_COCOA_HEADLESS")))
        (and v (plusp (length v)) (not (string= v "0"))))))

(defun ensure-ns-application ()
  (ensure-objc-frameworks)
  (unless *ns-app*
    (with-autorelease-pool
      (let ((app (objc-send-ptr (objc-class "NSApplication") "sharedApplication"))
            (headless (cocoa-headless-p)))
        (objc-send-u8 app "setActivationPolicy:"
                      '(:int64) (list (if headless
                                          2 ; NSApplicationActivationPolicyProhibited
                                          +ns-app-activation-policy-regular+)))
        (unless headless
          (setup-basic-menu-bar app))
        (objc-send-void app "finishLaunching")
        (unless headless
          (objc-send-void app "activateIgnoringOtherApps:" '(:uint8) (list 1)))
        (setf *ns-app* app))))
  *ns-app*)

(defun main-screen-frame ()
  "Return (values x y width height) of the main macOS screen in points."
  (with-autorelease-pool
    (let* ((screen (objc-send-ptr (objc-class "NSScreen") "mainScreen")))
      (if (sap-null-p screen)
          (values 0.0d0 0.0d0 1440.0d0 900.0d0)
          (let ((r (objc-send-rect screen "frame")))
            (values (aref r 0) (aref r 1) (aref r 2) (aref r 3)))))))

(defun ns-window-content-size (window)
  (let* ((view (objc-send-ptr window "contentView"))
         (r (objc-send-rect view "bounds")))
    (values (aref r 2) (aref r 3))))

(defun ns-window-clim-origin (window screen-height)
  "Return CLIM top-left (values x y) of WINDOW's content rectangle."
  (let* ((frame (objc-send-rect window "frame"))
         (crect (objc-send-rect window "contentRectForFrameRect:"
                                '(:double :double :double :double)
                                (list (aref frame 0) (aref frame 1)
                                      (aref frame 2) (aref frame 3))))
         (cx (aref crect 0))
         (cy (aref crect 1))
         (ch (aref crect 3)))
    (values (round cx) (round (- screen-height (+ cy ch))))))

(defun ns-next-event (app timeout)
  "Dequeue the next NSEvent from APP with TIMEOUT (NIL=wait, 0=poll, real=seconds)."
  (let ((date (cond
                ((null timeout)
                 (objc-send-ptr (objc-class "NSDate") "distantFuture"))
                ((<= timeout 0)
                 (col::null-sap))
                (t
                 (objc-send-ptr (objc-class "NSDate")
                                "dateWithTimeIntervalSinceNow:"
                                '(:double) (list (float timeout 1.0d0)))))))
    (objc-send-ptr app
                   "nextEventMatchingMask:untilDate:inMode:dequeue:"
                   '(:uint64 :pointer :pointer :uint8)
                   (list +ns-event-mask-any+
                         date
                         (default-run-loop-mode)
                         1))))

;;; ----------------------------------------------------------------------------
;;; CoreGraphics / CALayer Pixel Buffer Presentation
;;; ----------------------------------------------------------------------------

(defun present-argb-buffer-to-layer (layer pixel-sap width height)
  "Create a CGImage from PIXEL-SAP (WIDTH x HEIGHT 32-bit 0xAARRGGBB pixels)
   and present it to LAYER with implicit CoreAnimation actions disabled."
  (when (and (not (sap-null-p layer))
             (not (sap-null-p pixel-sap))
             (> width 0)
             (> height 0))
    (let* ((bytes-per-row (* width 4))
           (nbytes (* bytes-per-row height))
           (cfdata (col::ffi-call *fn-cf-data-create*
                                  :pointer
                                  '(:pointer :pointer :int64)
                                  (list (col::null-sap) pixel-sap nbytes))))
      (unless (sap-null-p cfdata)
        (let ((provider (col::ffi-call *fn-cg-data-provider-create-with-cfdata*
                                       :pointer '(:pointer) (list cfdata))))
          (col::ffi-call *fn-cf-release* :void '(:pointer) (list cfdata))
          (unless (sap-null-p provider)
            (let ((cgimg (col::ffi-call
                          *fn-cg-image-create*
                          :pointer
                          '(:uint64 :uint64 :uint64 :uint64 :uint64
                            :pointer :uint32 :pointer
                            :pointer :uint64 :uint64)
                          (list width height 8 32 bytes-per-row
                                *cg-device-rgb*
                                +cg-bitmap-info-argb32-host+
                                provider
                                (col::null-sap) 0 0))))
              (col::ffi-call *fn-cg-data-provider-release*
                             :void '(:pointer) (list provider))
              (unless (sap-null-p cgimg)
                (let ((catx (objc-class "CATransaction")))
                  (objc-send-void catx "begin")
                  (objc-send-void catx "setDisableActions:" '(:uint8) (list 1))
                  (objc-send-void layer "setContents:" '(:pointer) (list cgimg))
                  (objc-send-void catx "commit")
                  (objc-send-void catx "flush"))
                (col::ffi-call *fn-cg-image-release*
                               :void '(:pointer) (list cgimg))))))))))
