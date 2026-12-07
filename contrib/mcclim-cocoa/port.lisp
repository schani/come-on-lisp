(in-package #:mcclim-cocoa)

;;; ============================================================================
;;; Native macOS Cocoa / CoreGraphics McCLIM Backend
;;; ============================================================================

;;; ----------------------------------------------------------------------------
;;; Classes: Port, Graft, Mirror, Medium, Pointer, Frame Manager
;;; ----------------------------------------------------------------------------

(defclass cocoa-port (mcclim-render:render-port-mixin)
  ((app :initform nil :accessor cocoa-port-app)
   (windows :initform (make-hash-table :test #'eql) :accessor cocoa-port-windows)
   (all-mirrors :initform nil :accessor cocoa-port-mirrors)
   (screen-width :initform 1440 :accessor cocoa-port-screen-width)
   (screen-height :initform 900 :accessor cocoa-port-screen-height)
   (modifier-state :initform 0 :accessor cocoa-port-modifier-state)
   (button-state :initform 0 :accessor cocoa-port-button-state)
   (pointer-x :initform 0 :accessor cocoa-port-pointer-x)
   (pointer-y :initform 0 :accessor cocoa-port-pointer-y)
   (current-cursor :initform :default :accessor cocoa-port-current-cursor))
  (:default-initargs :dpi 96))

(defclass cocoa-graft (graft)
  ((dpi :initform 96 :initarg :dpi :accessor cocoa-graft-dpi)))

(defclass cocoa-mirror (mcclim-render:image-mirror-mixin)
  ((port :initarg :port :reader cocoa-mirror-port)
   (sheet :initarg :sheet :reader cocoa-mirror-sheet)
   (window :initarg :window :accessor cocoa-mirror-window)
   (view :initarg :view :accessor cocoa-mirror-view)
   (layer :initarg :layer :accessor cocoa-mirror-layer)
   (width :initform 0 :initarg :width :accessor cocoa-mirror-width)
   (height :initform 0 :initarg :height :accessor cocoa-mirror-height)
   (origin-x :initform 0 :initarg :origin-x :accessor cocoa-mirror-origin-x)
   (origin-y :initform 0 :initarg :origin-y :accessor cocoa-mirror-origin-y)
   (mapped-p :initform nil :accessor cocoa-mirror-mapped-p)
   (close-sent-p :initform nil :accessor cocoa-mirror-close-sent-p)
   (pixel-buf :initform nil :accessor cocoa-mirror-pixel-buf)
   (pixel-buf-size :initform 0 :accessor cocoa-mirror-pixel-buf-size)))

(defclass cocoa-medium (mcclim-render:render-medium-mixin basic-medium)
  ())

(defclass cocoa-pointer (standard-pointer)
  ())

(defclass cocoa-frame-manager (standard-frame-manager)
  ())

;;; ----------------------------------------------------------------------------
;;; Port Registration & Lifecycle
;;; ----------------------------------------------------------------------------

(defun parse-cocoa-server-path (server-path)
  (destructuring-bind (type &rest args) server-path
    (declare (ignore args))
    (list type)))

(defmethod find-port-type ((port (eql :cocoa)))
  (values 'cocoa-port 'parse-cocoa-server-path))

(defmethod find-port-type ((port (eql :macos)))
  (values 'cocoa-port 'parse-cocoa-server-path))

;;; Keep AppKit strictly on the main thread: do NOT spawn a background I/O thread.
(defmethod restart-port ((port cocoa-port))
  t)

(defmethod initialize-instance :after ((port cocoa-port) &key server-path)
  (declare (ignore server-path))
  (let ((app (ensure-ns-application)))
    (setf (cocoa-port-app port) app)
    (multiple-value-bind (sx sy sw sh) (main-screen-frame)
      (declare (ignore sx sy))
      (setf (cocoa-port-screen-width port) (round sw)
            (cocoa-port-screen-height port) (round sh)))
    (unless (port-pointer port)
      (setf (port-pointer port) (make-instance 'cocoa-pointer :port port)))))

(defmethod make-frame-manager ((port cocoa-port))
  (make-instance 'cocoa-frame-manager :port port))

(defmethod destroy-port ((port cocoa-port))
  (dolist (mirror (copy-list (cocoa-port-mirrors port)))
    (%destroy-cocoa-mirror port mirror))
  (call-next-method))

(defmethod make-medium ((port cocoa-port) sheet)
  (make-instance 'cocoa-medium :port port :sheet sheet))

(defmethod make-graft ((port cocoa-port) &key (orientation :default) (units :device))
  (let* ((w (cocoa-port-screen-width port))
         (h (cocoa-port-screen-height port))
         (region (make-rectangle* 0 0 w h)))
    (make-instance 'cocoa-graft
                   :port port
                   :region region
                   :orientation orientation
                   :units units
                   :dpi 96)))

(defmethod graft-width ((graft cocoa-graft) &key (units :device))
  (let ((w (bounding-rectangle-width (sheet-region graft)))
        (dpi (cocoa-graft-dpi graft)))
    (case units
      (:screen-sized 1)
      (:device w)
      (:inches (/ w dpi))
      (:millimeters (* 25.4 (/ w dpi)))
      (otherwise w))))

(defmethod graft-height ((graft cocoa-graft) &key (units :device))
  (let ((h (bounding-rectangle-height (sheet-region graft)))
        (dpi (cocoa-graft-dpi graft)))
    (case units
      (:screen-sized 1)
      (:device h)
      (:inches (/ h dpi))
      (:millimeters (* 25.4 (/ h dpi)))
      (otherwise h))))

;;; ----------------------------------------------------------------------------
;;; Pointer & Cursor Protocol
;;; ----------------------------------------------------------------------------

(defmethod port-pointer ((port cocoa-port))
  (or (call-next-method)
      (setf (port-pointer port) (make-instance 'cocoa-pointer :port port))))

(defmethod pointer-position ((pointer cocoa-pointer))
  (let ((port (port pointer)))
    (values (cocoa-port-pointer-x port)
            (cocoa-port-pointer-y port))))

(clim-sys:defmethod* (setf pointer-position) (x y (pointer cocoa-pointer))
  (let ((port (port pointer)))
    (setf (cocoa-port-pointer-x port) x
          (cocoa-port-pointer-y port) y)))

(defmethod pointer-button-state ((pointer cocoa-pointer))
  (cocoa-port-button-state (port pointer)))

(defmethod port-modifier-state ((port cocoa-port))
  (cocoa-port-modifier-state port))

(defun set-macos-cursor (port cursor-name)
  (unless (eql cursor-name (cocoa-port-current-cursor port))
    (setf (cocoa-port-current-cursor port) cursor-name)
    (with-autorelease-pool
      (let* ((sel (case cursor-name
                    ((nil :default :arrow) "arrowCursor")
                    ((:prompt :i-beam)     "IBeamCursor")
                    ((:button :hand :grab) "pointingHandCursor")
                    ((:position)           "crosshairCursor")
                    ((:arrow-we)           "resizeLeftRightCursor")
                    ((:arrow-ns)           "resizeUpDownCursor")
                    ((:not-allowed)        "operationNotAllowedCursor")
                    (otherwise             "arrowCursor")))
             (cur (objc-send-ptr (objc-class "NSCursor") sel)))
        (unless (sap-null-p cur)
          (objc-send-void cur "set"))))))

(defmethod set-sheet-pointer-cursor ((port cocoa-port) sheet cursor)
  (declare (ignore sheet))
  (set-macos-cursor port cursor))

(defmethod (setf pointer-cursor) (cursor (pointer cocoa-pointer))
  (set-macos-cursor (port pointer) cursor)
  cursor)

(defmethod port-grab-pointer ((port cocoa-port) (pointer cocoa-pointer) sheet &key multiple-window)
  (declare (ignore port pointer sheet multiple-window))
  t)

(defmethod port-ungrab-pointer ((port cocoa-port) (pointer cocoa-pointer) sheet)
  (declare (ignore port pointer sheet))
  nil)

;;; ----------------------------------------------------------------------------
;;; Mirror Realization, Geometry & Blitting
;;; ----------------------------------------------------------------------------

(defun %ensure-mirror-pixel-buf (mirror nbytes)
  (let ((buf (cocoa-mirror-pixel-buf mirror))
        (sz (cocoa-mirror-pixel-buf-size mirror)))
    (when (or (null buf) (sap-null-p buf) (< sz nbytes))
      (when (and buf (not (sap-null-p buf)))
        (col::foreign-free buf))
      (setf buf (col::foreign-alloc nbytes)
            (cocoa-mirror-pixel-buf mirror) buf
            (cocoa-mirror-pixel-buf-size mirror) nbytes))
    buf))

(defun %free-mirror-pixel-buf (mirror)
  (let ((buf (cocoa-mirror-pixel-buf mirror)))
    (when (and buf (not (sap-null-p buf)))
      (col::foreign-free buf)
      (setf (cocoa-mirror-pixel-buf mirror) nil
            (cocoa-mirror-pixel-buf-size mirror) 0))))

(defun %blit-mirror (mirror &optional force)
  (let ((layer (cocoa-mirror-layer mirror)))
    (when (and layer (not (sap-null-p layer)))
      (when (or force
                (not (region-equal (mcclim-render:image-dirty-region mirror) +nowhere+)))
        (mcclim-render:with-image-locked (mirror)
          (let* ((dirty (mcclim-render:image-dirty-region mirror))
                 (image (mcclim-render:image-mirror-image mirror)))
            (when (and image (or force (not (region-equal dirty +nowhere+))))
              (setf (mcclim-render:image-dirty-region mirror) +nowhere+)
              (let* ((arr (clime:pattern-array image))
                     (h (array-dimension arr 0))
                     (w (array-dimension arr 1))
                     (nbytes (* w h 4)))
                (when (> nbytes 0)
                  (let ((pbuf (%ensure-mirror-pixel-buf mirror nbytes)))
                    (col::copy-array-to-sap pbuf arr 0 nbytes)
                    (with-autorelease-pool
                      (present-argb-buffer-to-layer layer pbuf w h))))))))))))

(defun %create-cocoa-mirror (port sheet title x y w h &key borderless)
  (with-autorelease-pool
    (let* ((w (max 1 (ceiling w)))
           (h (max 1 (ceiling h)))
           (sh (cocoa-port-screen-height port))
           (sw (cocoa-port-screen-width port))
           (cx (if (and (not borderless) (= x 0) (= y 0))
                   (float (max 40 (floor (- sw w) 2)) 1.0d0)
                   (float x 1.0d0)))
           (cy (if (and (not borderless) (= x 0) (= y 0))
                   (float (max 40 (floor (- sh h) 2)) 1.0d0)
                   (float (- sh (+ y h)) 1.0d0)))
           (style (if borderless
                      +ns-window-style-borderless+
                      +ns-window-style-standard+))
           (win (objc-send-ptr
                 (objc-send-ptr (objc-class "NSWindow") "alloc")
                 "initWithContentRect:styleMask:backing:defer:"
                 '(:double :double :double :double :uint64 :uint64 :uint8)
                 (list cx cy (float w 1.0d0) (float h 1.0d0)
                       style +ns-backing-store-buffered+ 0))))
      (when (sap-null-p win)
        (error "mcclim-cocoa: failed to create NSWindow"))
      (objc-send-void win "setReleasedWhenClosed:" '(:uint8) (list 0))
      (objc-send-void win "setAcceptsMouseMovedEvents:" '(:uint8) (list 1))
      (when (and title (not borderless))
        (objc-send-void win "setTitle:" '(:pointer) (list (make-nsstring title))))
      (when borderless
        ;; NSPopUpMenuWindowLevel = 101 so menus/tooltips float above main windows
        (objc-send-void win "setLevel:" '(:int64) (list 101)))
      (let ((view (objc-send-ptr win "contentView")))
        (objc-send-void view "setWantsLayer:" '(:uint8) (list 1))
        (let ((layer (objc-send-ptr view "layer")))
          (objc-send-void layer "setContentsGravity:" '(:pointer)
                          (list (make-nsstring "resize")))
          (objc-send-void layer "setContentsScale:" '(:double) (list 1.0d0))
          (multiple-value-bind (ox oy) (ns-window-clim-origin win sh)
            (let ((mirror (make-instance 'cocoa-mirror
                                         :port port
                                         :sheet sheet
                                         :window win
                                         :view view
                                         :layer layer
                                         :width w
                                         :height h
                                         :origin-x ox
                                         :origin-y oy)))
              (setf (gethash (col::sap-addr win) (cocoa-port-windows port)) mirror)
              (push mirror (cocoa-port-mirrors port))
              (setf (sheet-direct-mirror sheet) mirror)
              (climi::update-mirror-geometry sheet)
              (mcclim-render::%set-image-region mirror (make-rectangle* 0 0 w h))
              mirror)))))))

(defun %destroy-cocoa-mirror (port mirror)
  (let ((win (cocoa-mirror-window mirror)))
    (setf (cocoa-port-mirrors port) (delete mirror (cocoa-port-mirrors port)))
    (when (and win (not (sap-null-p win)))
      (remhash (col::sap-addr win) (cocoa-port-windows port))
      (with-autorelease-pool
        (objc-send-void win "orderOut:" '(:pointer) (list (col::null-sap)))
        (objc-send-void win "close")
        (objc-send-void win "release"))
      (setf (cocoa-mirror-window mirror) nil
            (cocoa-mirror-view mirror) nil
            (cocoa-mirror-layer mirror) nil))
    (%free-mirror-pixel-buf mirror)
    (setf (mcclim-render:image-mirror-image mirror) nil)))

(defmethod realize-mirror ((port cocoa-port) (sheet top-level-sheet-mixin))
  (with-bounding-rectangle* (x y :width w :height h) sheet
    (let ((title (or (sheet-pretty-name sheet) "McCLIM")))
      (%create-cocoa-mirror port sheet title x y w h :borderless nil))))

(defmethod realize-mirror ((port cocoa-port) (sheet unmanaged-sheet-mixin))
  (with-bounding-rectangle* (x y :width w :height h) sheet
    (%create-cocoa-mirror port sheet nil x y w h :borderless t)))

(defmethod destroy-mirror ((port cocoa-port) (sheet mirrored-sheet-mixin))
  (when-let ((mirror (sheet-direct-mirror sheet)))
    (%destroy-cocoa-mirror port mirror)))

(defun %managed-top-level-sheet-p (sheet)
  "Return T for regular managed top-level windows, NIL for unmanaged popups/menus."
  (and (typep sheet 'top-level-sheet-mixin)
       (not (typep sheet 'unmanaged-sheet-mixin))))

(defmethod enable-mirror ((port cocoa-port) (sheet mirrored-sheet-mixin))
  (when-let ((mirror (sheet-direct-mirror sheet)))
    (let ((win (cocoa-mirror-window mirror)))
      (when (and win (not (sap-null-p win)))
        (with-autorelease-pool
          (setf (cocoa-mirror-mapped-p mirror) t
                (cocoa-mirror-close-sent-p mirror) nil)
          (unless (cocoa-headless-p)
            (if (typep sheet 'unmanaged-sheet-mixin)
                (objc-send-void win "orderFront:" '(:pointer) (list (col::null-sap)))
                (progn
                  (objc-send-void win "makeKeyAndOrderFront:" '(:pointer) (list (col::null-sap)))
                  (objc-send-void (cocoa-port-app port) "activateIgnoringOtherApps:"
                                  '(:uint8) (list 1))))))
        (multiple-value-bind (ox oy)
            (ns-window-clim-origin win (cocoa-port-screen-height port))
          (setf (cocoa-mirror-origin-x mirror) ox
                (cocoa-mirror-origin-y mirror) oy)
          (when (%managed-top-level-sheet-p sheet)
            (let* ((w (cocoa-mirror-width mirror))
                   (h (cocoa-mirror-height mirror))
                   (reg (make-bounding-rectangle ox oy (+ ox w) (+ oy h))))
              (distribute-event port (make-instance 'window-configuration-event
                                                    :sheet sheet :region reg)))
            (distribute-event port (make-instance 'window-manager-focus-event :sheet sheet))))
        (when (sheet-grafted-p sheet)
          (repaint-sheet sheet +everywhere+))
        (%blit-mirror mirror t)))))

(defmethod disable-mirror ((port cocoa-port) (sheet mirrored-sheet-mixin))
  (when-let ((mirror (sheet-direct-mirror sheet)))
    (let ((win (cocoa-mirror-window mirror)))
      (when (and win (not (sap-null-p win)))
        (setf (cocoa-mirror-mapped-p mirror) nil)
        (with-autorelease-pool
          (objc-send-void win "orderOut:" '(:pointer) (list (col::null-sap))))))))

(defmethod raise-mirror ((port cocoa-port) (sheet mirrored-sheet-mixin))
  (when-let ((mirror (sheet-direct-mirror sheet)))
    (let ((win (cocoa-mirror-window mirror)))
      (when (and win (not (sap-null-p win)) (not (cocoa-headless-p)))
        (with-autorelease-pool
          (if (typep sheet 'unmanaged-sheet-mixin)
              (objc-send-void win "orderFront:" '(:pointer) (list (col::null-sap)))
              (objc-send-void win "makeKeyAndOrderFront:" '(:pointer) (list (col::null-sap)))))))))

(defmethod bury-mirror ((port cocoa-port) (sheet mirrored-sheet-mixin))
  (when-let ((mirror (sheet-direct-mirror sheet)))
    (let ((win (cocoa-mirror-window mirror)))
      (when (and win (not (sap-null-p win)))
        (with-autorelease-pool
          (objc-send-void win "orderBack:" '(:pointer) (list (col::null-sap))))))))

(defmethod shrink-mirror ((port cocoa-port) (sheet top-level-sheet-mixin))
  (when-let ((mirror (sheet-direct-mirror sheet)))
    (let ((win (cocoa-mirror-window mirror)))
      (when (and win (not (sap-null-p win)))
        (with-autorelease-pool
          (objc-send-void win "miniaturize:" '(:pointer) (list (col::null-sap))))))))

(defmethod unshrink-mirror ((port cocoa-port) (sheet top-level-sheet-mixin))
  (when-let ((mirror (sheet-direct-mirror sheet)))
    (let ((win (cocoa-mirror-window mirror)))
      (when (and win (not (sap-null-p win)))
        (with-autorelease-pool
          (objc-send-void win "deminiaturize:" '(:pointer) (list (col::null-sap))))))))

(defmethod set-mirror-name ((port cocoa-port) (sheet top-level-sheet-mixin) name)
  (when-let ((mirror (sheet-direct-mirror sheet)))
    (let ((win (cocoa-mirror-window mirror)))
      (when (and win (not (sap-null-p win)))
        (with-autorelease-pool
          (objc-send-void win "setTitle:" '(:pointer) (list (make-nsstring (or name "")))))))))

(defmethod set-mirror-icon ((port cocoa-port) (sheet top-level-sheet-mixin) icon)
  (declare (ignore port sheet icon))
  nil)

(defmethod set-mirror-geometry ((port cocoa-port) (sheet mirrored-sheet-mixin) region)
  (with-bounding-rectangle* (x1 y1 x2 y2 :width w :height h) region
    (let ((iw (max 1 (ceiling w)))
          (ih (max 1 (ceiling h))))
      (when-let ((mirror (sheet-direct-mirror sheet)))
        (let ((win (cocoa-mirror-window mirror)))
          (when (and win (not (sap-null-p win)))
            (with-autorelease-pool
              (let* ((sh (cocoa-port-screen-height port))
                     (cocoa-y (float (- sh (+ y1 ih)) 1.0d0))
                     (frame (objc-send-rect win "frameRectForContentRect:"
                                            '(:double :double :double :double)
                                            (list (float x1 1.0d0) cocoa-y
                                                  (float iw 1.0d0) (float ih 1.0d0)))))
                (objc-send-void win "setFrame:display:"
                                '(:double :double :double :double :uint8)
                                (list (aref frame 0) (aref frame 1)
                                      (aref frame 2) (aref frame 3) 1)))
              (multiple-value-bind (ox oy)
                  (ns-window-clim-origin win (cocoa-port-screen-height port))
                (setf (cocoa-mirror-origin-x mirror) ox
                      (cocoa-mirror-origin-y mirror) oy
                      (cocoa-mirror-width mirror) iw
                      (cocoa-mirror-height mirror) ih))))))
      (values x1 y1 x2 y2))))

(defmethod port-force-output ((port cocoa-port))
  (dolist (mirror (cocoa-port-mirrors port))
    (%blit-mirror mirror)))

(defmethod medium-finish-output :before ((medium cocoa-medium))
  (when-let ((mirror (medium-drawable medium)))
    (%blit-mirror mirror)))

(defmethod medium-force-output :before ((medium cocoa-medium))
  (when-let ((mirror (medium-drawable medium)))
    (%blit-mirror mirror)))

;;; ----------------------------------------------------------------------------
;;; Event Loop: Native macOS NSEvent Dispatch + Resize/Close Polling
;;; ----------------------------------------------------------------------------

(defun %find-mirror-for-ns-window (port win)
  (when (and win (not (sap-null-p win)))
    (gethash (col::sap-addr win) (cocoa-port-windows port))))

(defun %find-key-mirror (port)
  (or (let ((kw (objc-send-ptr (cocoa-port-app port) "keyWindow")))
        (%find-mirror-for-ns-window port kw))
      (first (cocoa-port-mirrors port))))

(defun %check-window-state-changes (port)
  "Check all mapped NSWindows for user-driven moves, resizes, or close-button clicks."
  (let ((dispatched nil)
        (sh (cocoa-port-screen-height port)))
    (dolist (mirror (copy-list (cocoa-port-mirrors port)))
      (let ((win (cocoa-mirror-window mirror))
            (sheet (cocoa-mirror-sheet mirror)))
        (when (and win (not (sap-null-p win)) (cocoa-mirror-mapped-p mirror))
          ;; Check if user clicked the red Close button (managed top-level windows only)
          (when (and (not (cocoa-headless-p)) (%managed-top-level-sheet-p sheet))
            (let ((visible (objc-send-u8 win "isVisible"))
                  (mini (objc-send-u8 win "isMiniaturized")))
              (when (and (= visible 0) (= mini 0)
                         (not (cocoa-mirror-close-sent-p mirror)))
                (setf (cocoa-mirror-close-sent-p mirror) t)
                (distribute-event port
                                  (make-instance 'window-manager-delete-event
                                                 :sheet sheet))
                (setf dispatched t))))
          ;; Check if user moved or resized the window
          (multiple-value-bind (cw ch) (ns-window-content-size win)
            (multiple-value-bind (ox oy) (ns-window-clim-origin win sh)
              (let* ((nw (max 1 (round cw)))
                     (nh (max 1 (round ch)))
                     (resized (or (/= nw (cocoa-mirror-width mirror))
                                  (/= nh (cocoa-mirror-height mirror))))
                     (moved (or (/= ox (cocoa-mirror-origin-x mirror))
                                (/= oy (cocoa-mirror-origin-y mirror)))))
                (when (or resized moved)
                  (setf (cocoa-mirror-width mirror) nw
                        (cocoa-mirror-height mirror) nh
                        (cocoa-mirror-origin-x mirror) ox
                        (cocoa-mirror-origin-y mirror) oy)
                  (when resized
                    (mcclim-render:with-image-locked (mirror)
                      (mcclim-render::%set-image-region mirror (make-rectangle* 0 0 nw nh))))
                  (when (%managed-top-level-sheet-p sheet)
                    (let ((reg (make-bounding-rectangle ox oy (+ ox nw) (+ oy nh))))
                      (distribute-event port
                                        (make-instance 'window-configuration-event
                                                       :sheet sheet
                                                       :region reg)))
                    (when resized
                      (distribute-event port
                                        (make-instance 'window-repaint-event
                                                       :sheet sheet
                                                       :region +everywhere+)))
                    (setf dispatched t)))))))))
    dispatched))

(defun %event-content-coords (mirror event)
  "Return (values clim-x clim-y inside-p) for NSEvent relative to MIRROR's content view."
  (let* ((view (cocoa-mirror-view mirror))
         (loc (objc-send-point event "locationInWindow"))
         (pt (objc-send-point view "convertPoint:fromView:"
                              '(:double :double :pointer)
                              (list (aref loc 0) (aref loc 1) (col::null-sap))))
         (bounds (objc-send-rect view "bounds"))
         (vx (aref pt 0))
         (vy (aref pt 1))
         (bw (aref bounds 2))
         (bh (aref bounds 3))
         (inside (and (>= vx 0.0d0) (< vx bw)
                      (>= vy 0.0d0) (< vy bh))))
    (values (round vx) (round (- bh vy)) inside)))

(defun %resolve-mouse-target (port event fallback-mirror)
  "Resolve target mirror and coordinates for a mouse NSEvent.
   Returns (values target-mirror local-x local-y inside-p screen-x screen-y).
   Mapped unmanaged popup mirrors (menus, tooltips) are hit-tested in screen
   coordinates first so press-drag-release and hover across popup menus work
   even when AppKit anchors drag/release events to the originating NSWindow."
  (let ((sh (cocoa-port-screen-height port))
        (gx 0)
        (gy 0)
        (fcx 0)
        (fcy 0)
        (finside nil))
    (cond
      ((and fallback-mirror
            (cocoa-mirror-window fallback-mirror)
            (not (sap-null-p (cocoa-mirror-window fallback-mirror))))
       (multiple-value-bind (cx cy inside-p) (%event-content-coords fallback-mirror event)
         (multiple-value-bind (ox oy)
             (ns-window-clim-origin (cocoa-mirror-window fallback-mirror) sh)
           (setf fcx cx fcy cy finside inside-p
                 gx (+ ox cx) gy (+ oy cy)))))
      (t
       (let ((loc (objc-send-point event "locationInWindow")))
         (setf gx (round (aref loc 0))
               gy (round (- sh (aref loc 1)))))))
    ;; Hit-test mapped unmanaged popup mirrors first (newest/topmost first).
    (dolist (m (cocoa-port-mirrors port))
      (when (and (cocoa-mirror-mapped-p m)
                 (typep (cocoa-mirror-sheet m) 'unmanaged-sheet-mixin)
                 (cocoa-mirror-window m)
                 (not (sap-null-p (cocoa-mirror-window m))))
        (multiple-value-bind (pox poy)
            (ns-window-clim-origin (cocoa-mirror-window m) sh)
          (let ((lx (- gx pox))
                (ly (- gy poy))
                (pw (cocoa-mirror-width m))
                (ph (cocoa-mirror-height m)))
            (when (and (>= lx 0) (< lx pw) (>= ly 0) (< ly ph))
              (return-from %resolve-mouse-target
                (values m lx ly t gx gy)))))))
    (values fallback-mirror fcx fcy finside gx gy)))

(defun %update-button-state (port button pressed-p)
  (if pressed-p
      (setf (cocoa-port-button-state port)
            (logior (cocoa-port-button-state port) button))
      (setf (cocoa-port-button-state port)
            (logandc2 (cocoa-port-button-state port) button))))

(defun %dispatch-mouse-button (port fallback-mirror event button class pressed-p)
  (multiple-value-bind (mirror cx cy inside-p gx gy)
      (%resolve-mouse-target port event fallback-mirror)
    (when (null mirror)
      (objc-send-void (cocoa-port-app port) "sendEvent:" '(:pointer) (list event))
      (return-from %dispatch-mouse-button nil))
    (let* ((flags (objc-send-u64 event "modifierFlags"))
           (mods (ns-modifiers-to-clim flags))
           (win (cocoa-mirror-window mirror))
           (sheet (cocoa-mirror-sheet mirror)))
      (setf (cocoa-port-modifier-state port) mods)
      (cond
        ((or inside-p (not pressed-p))
         (when (and pressed-p
                    (not (cocoa-headless-p))
                    (not (typep sheet 'unmanaged-sheet-mixin)))
           (unless (= 1 (objc-send-u8 win "isKeyWindow"))
             (objc-send-void win "makeKeyAndOrderFront:" '(:pointer) (list (col::null-sap)))))
         (setf (cocoa-port-pointer-x port) gx
               (cocoa-port-pointer-y port) gy)
         (%update-button-state port button pressed-p)
         (distribute-event port
                           (make-instance class
                                          :sheet sheet
                                          :pointer (port-pointer port)
                                          :x cx :y cy
                                          :button button
                                          :modifier-state mods))
         t)
        (t
         ;; Click on titlebar / traffic-light buttons / window frame: let AppKit handle it!
         (objc-send-void (cocoa-port-app port) "sendEvent:" '(:pointer) (list event))
         nil)))))

(defun %mouse-event-type-p (etype)
  (or (= etype +ns-event-type-left-mouse-down+)
      (= etype +ns-event-type-left-mouse-up+)
      (= etype +ns-event-type-right-mouse-down+)
      (= etype +ns-event-type-right-mouse-up+)
      (= etype +ns-event-type-other-mouse-down+)
      (= etype +ns-event-type-other-mouse-up+)
      (= etype +ns-event-type-mouse-moved+)
      (= etype +ns-event-type-left-mouse-dragged+)
      (= etype +ns-event-type-right-mouse-dragged+)
      (= etype +ns-event-type-other-mouse-dragged+)
      (= etype +ns-event-type-scroll-wheel+)))

(defun %handle-ns-event (port event)
  "Translate one macOS NSEvent into a McCLIM event and distribute it.
   Returns T if a CLIM event was distributed."
  (let* ((app (cocoa-port-app port))
         (etype (objc-send-u64 event "type"))
         (win (objc-send-ptr event "window"))
         (mirror (or (%find-mirror-for-ns-window port win)
                     (and (member etype (list +ns-event-type-key-down+
                                              +ns-event-type-key-up+
                                              +ns-event-type-flags-changed+))
                          (%find-key-mirror port)))))
    (cond
      ((and (null mirror) (not (%mouse-event-type-p etype)))
       (objc-send-void app "sendEvent:" '(:pointer) (list event))
       nil)

      ;; Keyboard press / release
      ((or (= etype +ns-event-type-key-down+)
           (= etype +ns-event-type-key-up+))
       (multiple-value-bind (mods key-name char key-code)
           (decode-ns-key-event event)
         (setf (cocoa-port-modifier-state port) mods)
         ;; Handle Cmd+Q / Cmd+W gracefully via CLIM window-manager-delete-event
         (when (and (= etype +ns-event-type-key-down+)
                    (logtest mods +super-key+)
                    (member key-name '(:q :w)))
           (distribute-event port
                             (make-instance 'window-manager-delete-event
                                            :sheet (cocoa-mirror-sheet mirror)))
           (return-from %handle-ns-event t))
         ;; Let AppKit handle Cmd+H (hide) and Cmd+M (minimize)
         (when (and (= etype +ns-event-type-key-down+)
                    (logtest mods +super-key+)
                    (member key-name '(:h :m)))
           (objc-send-void app "sendEvent:" '(:pointer) (list event))
           (return-from %handle-ns-event nil))
         (let ((sheet (cocoa-mirror-sheet mirror))
               (lx (- (cocoa-port-pointer-x port) (cocoa-mirror-origin-x mirror)))
               (ly (- (cocoa-port-pointer-y port) (cocoa-mirror-origin-y mirror))))
           (distribute-event port
                             (make-instance (if (= etype +ns-event-type-key-down+)
                                                'key-press-event
                                                'key-release-event)
                                            :sheet sheet
                                            :x lx :y ly
                                            :modifier-state mods
                                            :key-code key-code
                                            :key-name key-name
                                            :key-character char))
           t)))

      ;; Modifier flag changes
      ((= etype +ns-event-type-flags-changed+)
       (setf (cocoa-port-modifier-state port)
             (ns-modifiers-to-clim (objc-send-u64 event "modifierFlags")))
       nil)

      ;; Mouse buttons
      ((= etype +ns-event-type-left-mouse-down+)
       (%dispatch-mouse-button port mirror event +pointer-left-button+
                               'pointer-button-press-event t))
      ((= etype +ns-event-type-left-mouse-up+)
       (%dispatch-mouse-button port mirror event +pointer-left-button+
                               'pointer-button-release-event nil))
      ((= etype +ns-event-type-right-mouse-down+)
       (%dispatch-mouse-button port mirror event +pointer-right-button+
                               'pointer-button-press-event t))
      ((= etype +ns-event-type-right-mouse-up+)
       (%dispatch-mouse-button port mirror event +pointer-right-button+
                               'pointer-button-release-event nil))
      ((= etype +ns-event-type-other-mouse-down+)
       (%dispatch-mouse-button port mirror event +pointer-middle-button+
                               'pointer-button-press-event t))
      ((= etype +ns-event-type-other-mouse-up+)
       (%dispatch-mouse-button port mirror event +pointer-middle-button+
                               'pointer-button-release-event nil))

      ;; Mouse motion & dragging
      ((or (= etype +ns-event-type-mouse-moved+)
           (= etype +ns-event-type-left-mouse-dragged+)
           (= etype +ns-event-type-right-mouse-dragged+)
           (= etype +ns-event-type-other-mouse-dragged+))
       (multiple-value-bind (target cx cy inside-p gx gy)
           (%resolve-mouse-target port event mirror)
         (cond
           ((and target (or inside-p (/= etype +ns-event-type-mouse-moved+)))
            (let ((mods (ns-modifiers-to-clim (objc-send-u64 event "modifierFlags"))))
              (setf (cocoa-port-modifier-state port) mods
                    (cocoa-port-pointer-x port) gx
                    (cocoa-port-pointer-y port) gy)
              (distribute-event port
                                (make-instance 'pointer-motion-event
                                               :sheet (cocoa-mirror-sheet target)
                                               :pointer (port-pointer port)
                                               :x cx :y cy
                                               :modifier-state mods))
              t))
           (t
            (objc-send-void app "sendEvent:" '(:pointer) (list event))
            nil))))

      ;; Scroll wheel / trackpad two-finger scroll
      ((= etype +ns-event-type-scroll-wheel+)
       (multiple-value-bind (target cx cy inside-p gx gy)
           (%resolve-mouse-target port event mirror)
         (declare (ignore inside-p))
         (if (null target)
             (progn
               (objc-send-void app "sendEvent:" '(:pointer) (list event))
               nil)
             (let* ((dx (objc-send-f64 event "scrollingDeltaX"))
                    (dy (objc-send-f64 event "scrollingDeltaY"))
                    (precise (= 1 (objc-send-u8 event "hasPreciseScrollingDeltas")))
                    (scale (if precise 0.1d0 1.0d0))
                    (sdx (* dx scale))
                    (sdy (- (* dy scale)))
                    (mods (ns-modifiers-to-clim (objc-send-u64 event "modifierFlags")))
                    (btn (cond ((< sdy 0) +pointer-wheel-up+)
                               ((> sdy 0) +pointer-wheel-down+)
                               (t climi::+pointer-no-button+))))
               (setf (cocoa-port-modifier-state port) mods
                     (cocoa-port-pointer-x port) gx
                     (cocoa-port-pointer-y port) gy)
               (distribute-event port
                                 (make-instance 'pointer-scroll-event
                                                :sheet (cocoa-mirror-sheet target)
                                                :pointer (port-pointer port)
                                                :x cx :y cy
                                                :button btn
                                                :delta-x sdx
                                                :delta-y sdy
                                                :modifier-state mods))
               t))))

      ;; All other AppKit events (window activation, drag/resize, Expose, menu, etc.)
      (t
       (objc-send-void app "sendEvent:" '(:pointer) (list event))
       (%check-window-state-changes port)))))

(defmethod process-next-event ((port cocoa-port) &key wait-function timeout)
  (when (and wait-function (funcall wait-function))
    (return-from process-next-event (values nil :wait-function)))
  (port-force-output port)
  (let ((app (cocoa-port-app port))
        (deadline (when (and timeout (> timeout 0))
                    (+ (get-internal-real-time)
                       (round (* timeout internal-time-units-per-second))))))
    (loop
      (when (and wait-function (funcall wait-function))
        (return-from process-next-event (values nil :wait-function)))
      (let ((dispatched nil)
            (got-ns-event nil))
        (with-autorelease-pool
          (let* ((step-timeout
                   (cond
                     ((and timeout (<= timeout 0)) 0)
                     (deadline
                      (let ((rem (/ (- deadline (get-internal-real-time))
                                    (float internal-time-units-per-second 1.0d0))))
                        (if (<= rem 0.0d0)
                            0
                            (if wait-function (min rem 0.02d0) rem))))
                     (wait-function 0.02d0)
                     (t nil)))
                 (ev (ns-next-event app step-timeout)))
            (when (not (sap-null-p ev))
              (setf got-ns-event t)
              (setf dispatched (%handle-ns-event port ev))
              (when (%check-window-state-changes port)
                (setf dispatched t)))
            (objc-send-void app "updateWindows")))
        (when dispatched
          (return-from process-next-event (values t nil)))
        (when (and wait-function (funcall wait-function))
          (return-from process-next-event (values nil :wait-function)))
        (when (and timeout (<= timeout 0))
          (unless got-ns-event
            (return-from process-next-event (values nil :timeout))))
        (when (and deadline (>= (get-internal-real-time) deadline))
          (return-from process-next-event (values nil :timeout)))))))

;;; ----------------------------------------------------------------------------
;;; Main-Thread Event Queue Integration for Concurrent Queues on Cocoa Port
;;;
;;; Because macOS AppKit requires event polling on thread 0 (the main thread),
;;; any McCLIM sheet grafted to a COCOA-PORT pumps PROCESS-NEXT-EVENT directly
;;; on the main thread instead of blocking on a condition variable waiting for
;;; a background port-io-loop thread.
;;; ----------------------------------------------------------------------------

(defmethod climi::queue-read :around ((queue climi::concurrent-queue))
  (let ((port (climi::queue-port queue)))
    (if (typep port 'cocoa-port)
        (progn
          (port-force-output port)
          (climi::check-schedule queue)
          (process-next-event port :timeout 0)
          (loop
            (let ((result (climi::%queue-read queue)))
              (when result (return result)))
            (let ((decay (climi::compute-decay nil (climi::event-schedule-time queue))))
              (if decay
                  (process-next-event port :timeout decay)
                  (process-next-event port)))
            (climi::check-schedule queue)))
        (call-next-method))))

(defmethod climi::queue-read-no-hang :around ((queue climi::concurrent-queue))
  (let ((port (climi::queue-port queue)))
    (if (typep port 'cocoa-port)
        (progn
          (port-force-output port)
          (climi::check-schedule queue)
          (process-next-event port :timeout 0)
          (climi::%queue-read queue))
        (call-next-method))))

(defmethod climi::queue-read-or-wait :around
    ((queue climi::concurrent-queue) timeout wait-function)
  (let ((port (climi::queue-port queue)))
    (if (typep port 'cocoa-port)
        (progn
          (port-force-output port)
          (climi::check-schedule queue)
          (multiple-value-bind (available reason)
              (process-next-event port :timeout 0 :wait-function wait-function)
            (declare (ignore available))
            (cond ((eq reason :wait-function)
                   (return-from climi::queue-read-or-wait
                     (values nil :wait-function)))
                  ((climi::queue-head queue)
                   (return-from climi::queue-read-or-wait
                     (climi::%queue-read queue)))))
          (loop
            with timeout-time = (and timeout (+ timeout (climi::now)))
            do (cond
                 ((and wait-function (funcall wait-function))
                  (return (values nil :wait-function)))
                 ((climi::queue-head queue)
                  (return (climi::%queue-read queue)))
                 ((and timeout-time (> (climi::now) timeout-time))
                  (return (values nil :timeout)))
                 (t
                  (multiple-value-bind (available reason)
                      (let* ((schedule-time (climi::event-schedule-time queue))
                             (decay (climi::compute-decay timeout-time schedule-time)))
                        (process-next-event port
                                            :timeout decay
                                            :wait-function wait-function))
                    (when (and (null available)
                               (member reason '(:wait-function :timeout)))
                      (return (values nil reason))))
                  (climi::check-schedule queue)))))
        (call-next-method))))

(defmethod climi::queue-peek :around ((queue climi::concurrent-queue))
  (let ((port (climi::queue-port queue)))
    (if (typep port 'cocoa-port)
        (progn
          (port-force-output port)
          (climi::check-schedule queue)
          (process-next-event port :timeout 0)
          (first (climi::queue-head queue)))
        (call-next-method))))

(defmethod climi::queue-peek-if :around (predicate (queue climi::concurrent-queue))
  (let ((port (climi::queue-port queue)))
    (if (typep port 'cocoa-port)
        (progn
          (port-force-output port)
          (climi::check-schedule queue)
          (loop while (process-next-event port :timeout 0))
          (find-if predicate (climi::queue-head queue)))
        (call-next-method))))

(defmethod climi::queue-listen :around ((queue climi::concurrent-queue))
  (let ((port (climi::queue-port queue)))
    (if (typep port 'cocoa-port)
        (progn
          (port-force-output port)
          (climi::check-schedule queue)
          (process-next-event port :timeout 0)
          (not (null (climi::queue-head queue))))
        (call-next-method))))

(defmethod climi::queue-listen-or-wait :around
    ((queue climi::concurrent-queue) timeout wait-function)
  (let ((port (climi::queue-port queue)))
    (if (typep port 'cocoa-port)
        (progn
          (port-force-output port)
          (climi::check-schedule queue)
          (multiple-value-bind (available reason)
              (process-next-event port :timeout 0 :wait-function wait-function)
            (declare (ignore available))
            (cond ((eq reason :wait-function)
                   (return-from climi::queue-listen-or-wait
                     (values nil :wait-function)))
                  ((climi::queue-head queue)
                   (return-from climi::queue-listen-or-wait t))))
          (loop
            with timeout-time = (and timeout (+ timeout (climi::now)))
            do (cond
                 ((and wait-function (funcall wait-function))
                  (return (values nil :wait-function)))
                 ((climi::queue-head queue)
                  (return t))
                 ((and timeout-time (> (climi::now) timeout-time))
                  (return (values nil :timeout)))
                 (t
                  (multiple-value-bind (available reason)
                      (let* ((schedule-time (climi::event-schedule-time queue))
                             (decay (climi::compute-decay timeout-time schedule-time)))
                        (process-next-event port
                                            :timeout decay
                                            :wait-function wait-function))
                    (when (and (null available)
                               (member reason '(:wait-function :timeout)))
                      (return (values nil reason))))
                  (climi::check-schedule queue)))))
        (call-next-method))))
