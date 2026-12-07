(in-package #:mcclim-cocoa)

;;; ============================================================================
;;; Modern macOS Light Look-and-Feel Theme for McCLIM on Cocoa
;;; Replaces McCLIM's default 1993 Motif 3D bevels, gray chrome, arrowed
;;; scrollbars, and dark typeout boxes with clean flat macOS-style widgets.
;;; ============================================================================

(defparameter +cocoa-chrome-bg+        (make-rgb-color 0.953 0.953 0.961)) ; #F3F3F5
(defparameter +cocoa-menu-bg+          (make-rgb-color 0.984 0.984 0.990)) ; #FBFBFC
(defparameter +cocoa-menubar-bg+       +cocoa-chrome-bg+)
(defparameter +cocoa-border-color+     (make-rgb-color 0.808 0.808 0.835)) ; #CECED5
(defparameter +cocoa-hairline-color+   (make-rgb-color 0.875 0.875 0.894)) ; #DFDFE4
(defparameter +cocoa-track-bg+         (make-rgb-color 0.969 0.969 0.976)) ; #F7F7F9
(defparameter +cocoa-thumb-color+      (make-rgb-color 0.765 0.765 0.788)) ; #C3C3C9
(defparameter +cocoa-thumb-drag-color+ (make-rgb-color 0.560 0.560 0.590)) ; #8F8F96
(defparameter +cocoa-accent-blue+      (make-rgb-color 0.000 0.478 1.000)) ; #007AFF
(defparameter +cocoa-text-ink+         (make-rgb-color 0.114 0.114 0.122)) ; #1D1D1F
(defparameter +cocoa-muted-ink+        (make-rgb-color 0.557 0.557 0.576)) ; #8E8E93
(defparameter +cocoa-popover-bg+       (make-rgb-color 0.961 0.965 0.976)) ; #F5F6F9
(defparameter +cocoa-modeline-bg+      (make-rgb-color 0.941 0.941 0.953)) ; #F0F0F3
(defparameter +cocoa-button-bg+        (make-rgb-color 0.988 0.988 0.992)) ; #FCFCFD
(defparameter +cocoa-button-hover-bg+  (make-rgb-color 0.925 0.925 0.941)) ; #ECECF0

(defun apply-cocoa-theme-defaults ()
  "Install clean macOS Light palette defaults into McCLIM (and Climacs if loaded)."
  (setf climi::*3d-normal-color*   +cocoa-chrome-bg+
        climi::*3d-light-color*    +cocoa-hairline-color+
        climi::*3d-dark-color*     +cocoa-border-color+
        climi::*3d-inner-color*    +cocoa-track-bg+
        climi::*3d-border-thickness* 1
        climi::*scrollbar-thickness* 10
        climi::*default-pointer-documentation-background* +cocoa-popover-bg+
        climi::*default-pointer-documentation-foreground* +cocoa-text-ink+)
  (when-let ((pkg (find-package '#:climacs-gui)))
    (let ((sym (find-symbol "*INFO-BG-COLOR*" pkg)))
      (when (and sym (boundp sym))
        (setf (symbol-value sym) +cocoa-modeline-bg+)))))

(apply-cocoa-theme-defaults)

;;; Ensure newly created Cocoa frames always pick up the theme palette.
(defmethod adopt-frame :before ((fm cocoa-frame-manager) frame)
  (declare (ignore frame))
  (apply-cocoa-theme-defaults))

;;; ----------------------------------------------------------------------------
;;; Clean Flat 1px Borders (No 1993 Motif 3D Bevels)
;;; ----------------------------------------------------------------------------

(defun climi::draw-bordered-polygon (medium point-seq
                                     &key (border-width 1)
                                          (style :inset))
  (declare (ignore border-width))
  (when (and point-seq (>= (length point-seq) 3))
    (let ((ink (case style
                 (:solid +cocoa-text-ink+)
                 (:outset +cocoa-border-color+)
                 ((:inset :groove :ridge) +cocoa-hairline-color+)
                 (otherwise +cocoa-border-color+))))
      (draw-polygon medium point-seq :filled nil :ink ink :line-thickness 1))))

(defun climi::draw-engraved-label* (pane x1 y1 x2 y2)
  (climi::draw-label* pane x1 y1 x2 y2 :ink +cocoa-muted-ink+))

(defmethod handle-repaint :after ((pane climi::3D-border-mixin) region)
  (declare (ignore region))
  (unless (typep pane 'climi::scroll-bar-pane)
    (with-bounding-rectangle* (x1 y1 x2 y2) (sheet-region pane)
      (draw-rectangle* pane x1 y1 (- x2 1) (- y2 1)
                       :filled nil
                       :ink +cocoa-hairline-color+
                       :line-thickness 1))))

(defmethod handle-repaint ((pane climi::raised-pane) region)
  (declare (ignore region))
  (with-bounding-rectangle* (x1 y1 x2 y2) (sheet-region pane)
    (draw-rectangle* pane x1 y1 x2 y2 :filled t :ink +cocoa-menu-bg+)
    (draw-rectangle* pane x1 y1 (- x2 1) (- y2 1)
                     :filled nil :ink +cocoa-border-color+ :line-thickness 1)))

(defmethod handle-repaint ((pane climi::lowered-pane) region)
  (declare (ignore region))
  (with-bounding-rectangle* (x1 y1 x2 y2) (sheet-region pane)
    (draw-rectangle* pane x1 y1 (- x2 1) (- y2 1)
                     :filled nil :ink +cocoa-hairline-color+ :line-thickness 1)))

;;; ----------------------------------------------------------------------------
;;; Clean macOS Menu Bar & Dropdown Menus
;;; ----------------------------------------------------------------------------

(defmethod handle-repaint :after ((pane climi::hmenu-pane) region)
  (declare (ignore region))
  (with-bounding-rectangle* (x1 y1 x2 y2) (sheet-region pane)
    (declare (ignore y1))
    (draw-line* pane x1 (- y2 1) x2 (- y2 1) :ink +cocoa-hairline-color+ :line-thickness 1)))

(defmethod compose-space ((gadget climi::menu-button-pane) &key width height)
  (declare (ignore width height))
  (let* ((top-bar-p (typep (sheet-parent gadget) 'climi::hmenu-pane))
         (xpad (if top-bar-p 10 12))
         (ypad (if top-bar-p 5 4)))
    (space-requirement+* (climi::compose-label-space gadget)
                         :min-width (* 2 xpad)
                         :width (* 2 xpad)
                         :max-width +fill+
                         :min-height (* 2 ypad)
                         :height (* 2 ypad)
                         :max-height +fill+)))

(defmethod handle-repaint ((pane climi::menu-button-pane) region)
  (declare (ignore region))
  (let* ((top-bar-p (typep (sheet-parent pane) 'climi::hmenu-pane))
         (active-p (gadget-active-p pane))
         (armed-p (and active-p (climi::gadget-armed-p pane)))
         (xpad (if top-bar-p 10 12))
         (ypad (if top-bar-p 5 4))
         (bg (cond
               (armed-p +cocoa-accent-blue+)
               (top-bar-p +cocoa-menubar-bg+)
               (t +cocoa-menu-bg+)))
         (fg (cond
               ((not active-p) +cocoa-muted-ink+)
               (armed-p +white+)
               (t +cocoa-text-ink+))))
    (with-bounding-rectangle* (x1 y1 x2 y2) (sheet-region pane)
      (draw-rectangle* pane x1 y1 x2 y2 :ink (if top-bar-p +cocoa-menubar-bg+ +cocoa-menu-bg+) :filled t)
      (when armed-p
        (if top-bar-p
            (draw-rectangle* pane (+ x1 2) (+ y1 2) (- x2 2) (- y2 2) :ink bg :filled t)
            (draw-rectangle* pane (+ x1 3) (+ y1 1) (- x2 3) (- y2 1) :ink bg :filled t)))
      (climi::draw-label* pane (+ x1 xpad) (+ y1 ypad) (- x2 xpad) (- y2 ypad) :ink fg)
      (when top-bar-p
        (draw-line* pane x1 (- y2 1) x2 (- y2 1) :ink +cocoa-hairline-color+ :line-thickness 1)))))

(defmethod handle-repaint ((gadget climi::menu-button-submenu-pane) region)
  (declare (ignore region))
  (call-next-method)
  (when (typep (sheet-parent gadget) 'climi::hmenu-pane)
    (return-from handle-repaint))
  (with-bounding-rectangle* (x1 y1 x2 y2) (sheet-region gadget)
    (when (and (> (- x2 x1) 18) (> (- y2 y1) 10))
      (let* ((armed-p (and (gadget-active-p gadget) (climi::gadget-armed-p gadget)))
             (ink (if armed-p +white+ +cocoa-muted-ink+))
             (cy (/ (+ y1 y2) 2))
             (cx (- x2 11)))
        (draw-polygon* gadget
                       (list cx (- cy 4)
                             (+ cx 4) cy
                             cx (+ cy 4))
                       :ink ink :filled t)))))

(defmethod compose-space ((gadget climi::menu-divider-leaf-pane) &key width height)
  (declare (ignore width height))
  (if (slot-value gadget 'climi::label)
      (call-next-method)
      (make-space-requirement :min-width 1 :width 1 :max-width +fill+
                              :min-height 9 :height 9 :max-height 9)))

(defmethod handle-repaint ((pane climi::menu-divider-leaf-pane) region)
  (declare (ignore region))
  (if (slot-value pane 'climi::label)
      (call-next-method)
      (with-bounding-rectangle* (x1 y1 x2 y2) (sheet-region pane)
        (draw-rectangle* pane x1 y1 x2 y2 :ink +cocoa-menu-bg+ :filled t)
        (let ((ym (round (/ (+ y1 y2) 2))))
          (draw-line* pane (+ x1 8) ym (- x2 8) ym
                      :ink +cocoa-hairline-color+ :line-thickness 1)))))

;;; ----------------------------------------------------------------------------
;;; Clean Flat Push Buttons
;;; ----------------------------------------------------------------------------

(defmethod handle-repaint ((pane climi::push-button-pane) region)
  (declare (ignore region))
  (let* ((active-p (gadget-active-p pane))
         (armed-p (climi::gadget-armed-p pane))
         (pressed-p (and active-p armed-p (slot-value pane 'climi::pressedp)))
         (bg (cond
               (pressed-p +cocoa-accent-blue+)
               ((and active-p armed-p) +cocoa-button-hover-bg+)
               (t +cocoa-button-bg+)))
         (fg (cond
               ((not active-p) +cocoa-muted-ink+)
               (pressed-p +white+)
               (t +cocoa-text-ink+)))
         (xpad (climi::pane-x-spacing pane))
         (ypad (climi::pane-y-spacing pane)))
    (with-bounding-rectangle* (x1 y1 x2 y2) (sheet-region pane)
      (draw-rectangle* pane x1 y1 x2 y2 :ink bg :filled t)
      (draw-rectangle* pane x1 y1 (- x2 1) (- y2 1)
                       :filled nil
                       :ink (if pressed-p +cocoa-accent-blue+ +cocoa-border-color+)
                       :line-thickness 1)
      (climi::draw-label* pane (+ x1 xpad 1) (+ y1 ypad 1)
                          (- x2 xpad 1) (- y2 ypad 1) :ink fg))))

;;; ----------------------------------------------------------------------------
;;; Sleek Arrowless macOS Scrollbars
;;; ----------------------------------------------------------------------------

(defun climi::scroll-bar-up-region (sb)
  (declare (ignore sb))
  +nowhere+)

(defun climi::scroll-bar-down-region (sb)
  (declare (ignore sb))
  +nowhere+)

(defun climi::scroll-bar/thumb-bed* (sb)
  (with-bounding-rectangle* (minx miny maxx maxy)
      (transform-region (climi::scroll-bar-transformation sb) (sheet-region sb))
    (declare (ignore minx maxx))
    (let* ((y1 (+ miny 2))
           (y3 (- maxy 2))
           (bed (max 1 (- y3 y1)))
           (ts (climi::scroll-bar-thumb-size sb))
           (min-thumb (min bed (max 20 climi::*minimum-thumb-size*))))
      (multiple-value-bind (range) (gadget-range sb)
        (let ((ts-in-pixels (round (* bed (/ ts (max 1 (+ range ts)))))))
          (climi::clampf ts-in-pixels min-thumb bed)
          (values y1 (- y3 ts-in-pixels) y3))))))

(defun climi::scroll-bar-thumb-bed-region (sb)
  (with-bounding-rectangle* (minx miny maxx maxy)
      (transform-region (climi::scroll-bar-transformation sb) (sheet-region sb))
    (declare (ignore miny maxy))
    (multiple-value-bind (y1 y2 y3) (climi::scroll-bar/thumb-bed* sb)
      (declare (ignore y2))
      (make-rectangle* minx y1 maxx y3))))

(defun climi::%scroll-bar/update-display (scroll-bar)
  (let ((value (gadget-value scroll-bar))
        (trans (climi::scroll-bar-transformation scroll-bar))
        (dragging-p (eq (slot-value scroll-bar 'climi::event-state) :dragging)))
    (with-drawing-options (scroll-bar :transformation trans)
      (with-bounding-rectangle* (sx1 sy1 sx2 sy2)
          (transform-region trans (sheet-region scroll-bar))
        ;; Clean light track + subtle inner hairline
        (draw-rectangle* scroll-bar sx1 sy1 sx2 sy2 :ink +cocoa-track-bg+ :filled t)
        (draw-line* scroll-bar sx1 sy1 sx1 sy2 :ink +cocoa-hairline-color+ :line-thickness 1)
        ;; Sleek rounded pill thumb
        (with-bounding-rectangle* (x1 y1 x2 y2) (climi::scroll-bar-thumb-region scroll-bar value)
          (let* ((w (- x2 x1))
                 (pad (max 2 (floor (* w 0.2))))
                 (px1 (+ x1 pad))
                 (px2 (- x2 pad))
                 (r (max 2.0 (/ (- px2 px1) 2.0)))
                 (cx (/ (+ px1 px2) 2.0))
                 (ink (if dragging-p +cocoa-thumb-drag-color+ +cocoa-thumb-color+)))
            (if (> (- y2 y1) (* 2 r))
                (progn
                  (draw-circle* scroll-bar cx (+ y1 r) r :ink ink :filled t)
                  (draw-circle* scroll-bar cx (- y2 r) r :ink ink :filled t)
                  (draw-rectangle* scroll-bar px1 (+ y1 r) px2 (- y2 r) :ink ink :filled t))
                (draw-rectangle* scroll-bar px1 y1 px2 y2 :ink ink :filled t))))))))

;;; ----------------------------------------------------------------------------
;;; Clean Light Completion / Typeout Popover Box
;;; ----------------------------------------------------------------------------

(defun climi::replay-typeout (stream)
  (when-let ((drawer (climi::typeout-drawer stream)))
    (climi::increment-cursor-position (stream-text-cursor stream) 0 6)
    (terpri stream)
    (updating-output (stream :unique-id :typeout)
      (climi::stream-text-output-record stream nil)
      (climi::empty-stream-cursor stream (stream-text-cursor stream))
      (surrounding-output-with-border
          (stream :filled t
                  :background +cocoa-popover-bg+
                  :outline-ink +cocoa-border-color+
                  :line-thickness 1
                  :padding-x 10
                  :padding-y 6)
        (with-drawing-options (stream :ink +cocoa-text-ink+)
          (funcall drawer stream)))
      (fresh-line stream))))

(defmethod clim:redraw-input-buffer :after
    ((stream climi::standard-input-editing-stream) &optional (start-position 0))
  (declare (ignore start-position))
  (unless (stream-rescanning-p stream)
    (let ((inner (climi::encapsulating-stream-stream* stream)))
      (when (and inner (typep inner 'clim:pane) (sheet-grafted-p inner))
        (let ((cur-h (bounding-rectangle-height (sheet-region inner)))
              (hist-h (max (text-style-height (medium-merged-text-style inner) inner)
                           (bounding-rectangle-height (stream-output-history inner)))))
          (when (> (abs (- cur-h hist-h)) 1)
            (change-space-requirements inner)))))))
