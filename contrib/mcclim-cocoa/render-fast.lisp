(in-package #:mcclim-cocoa)

;;; ============================================================================
;;; Fast Pure-Lisp Pixel Rendering for COCOA-MEDIUM
;;;
;;; Replaces mcclim-render's generic per-pixel ETYPECASE / REGION-CONTAINS-POSITION-P
;;; loops for the hot drawing paths (filled rectangles, area clears, and cached
;;; TrueType glyph blits) with tight 1D (simple-array (unsigned-byte 32) (*))
;;; loops over exact intersected clip rectangles. Non-rectangular clips and
;;; pattern/gradient inks transparently fall back to mcclim-render via
;;; CALL-NEXT-METHOD.
;;; ============================================================================

(declaim (inline %resolve-design %clamp-fixnum))

(defun %resolve-design (design)
  (loop while (climi::indirect-ink-p design)
        do (setf design (climi::indirect-ink-ink design)))
  design)

(defun %clamp-fixnum (v lo hi)
  (declare (type fixnum v lo hi)
           (optimize (speed 3) (safety 0)))
  (cond ((< v lo) lo)
        ((> v hi) hi)
        (t v)))

(defun %fast-fill-opaque (data base stride x1 y1 x2 y2 rgba)
  (declare (type (simple-array (unsigned-byte 32) (*)) data)
           (type fixnum base stride x1 y1 x2 y2)
           (type (unsigned-byte 32) rgba)
           (optimize (speed 3) (safety 0)))
  (when (and (< x1 x2) (< y1 y2))
    (let ((row (+ base (the fixnum (* y1 stride)) x1))
          (w (- x2 x1)))
      (declare (type fixnum row w))
      (loop for y fixnum from y1 below y2 do
        (let ((end (+ row w)))
          (declare (type fixnum end))
          (loop for i fixnum from row below end do
            (setf (aref data i) rgba)))
        (incf row stride)))))

(defun %fast-fill-xor (data base stride x1 y1 x2 y2 mask)
  (declare (type (simple-array (unsigned-byte 32) (*)) data)
           (type fixnum base stride x1 y1 x2 y2)
           (type (unsigned-byte 32) mask)
           (optimize (speed 3) (safety 0)))
  (when (and (< x1 x2) (< y1 y2))
    (let ((row (+ base (the fixnum (* y1 stride)) x1))
          (w (- x2 x1)))
      (declare (type fixnum row w))
      (loop for y fixnum from y1 below y2 do
        (let ((end (+ row w)))
          (declare (type fixnum end))
          (loop for i fixnum from row below end do
            (setf (aref data i)
                  (logxor mask (the (unsigned-byte 32) (aref data i))))))
        (incf row stride)))))

(defun %fast-fill-blend (data base stride x1 y1 x2 y2 r-fg g-fg b-fg a-fg)
  (declare (type (simple-array (unsigned-byte 32) (*)) data)
           (type fixnum base stride x1 y1 x2 y2 r-fg g-fg b-fg a-fg)
           (optimize (speed 3) (safety 0)))
  (when (and (< x1 x2) (< y1 y2) (> a-fg 0))
    (let ((row (+ base (the fixnum (* y1 stride)) x1))
          (w (- x2 x1))
          (inv-a (- 255 a-fg)))
      (declare (type fixnum row w inv-a))
      (loop for y fixnum from y1 below y2 do
        (let ((end (+ row w)))
          (declare (type fixnum end))
          (loop for i fixnum from row below end do
            (let* ((bg (the (unsigned-byte 32) (aref data i)))
                   (r-bg (logand (ash bg -16) #xff))
                   (g-bg (logand (ash bg -8) #xff))
                   (b-bg (logand bg #xff))
                   (r (ash (+ (* r-fg a-fg) (* r-bg inv-a) 128) -8))
                   (g (ash (+ (* g-fg a-fg) (* g-bg inv-a) 128) -8))
                   (b (ash (+ (* b-fg a-fg) (* b-bg inv-a) 128) -8)))
              (declare (type fixnum r-bg g-bg b-bg r g b))
              (setf (aref data i)
                    (logior #xff000000 (ash r 16) (ash g 8) b)))))
        (incf row stride)))))

(defun %fast-blit-glyph (dst dst-base dst-stride
                         src src-base src-stride
                         x1 y1 x2 y2 sx0 sy0
                         rgba r-fg g-fg b-fg)
  (declare (type (simple-array (unsigned-byte 32) (*)) dst)
           (type (simple-array (unsigned-byte 8) (*)) src)
           (type fixnum dst-base dst-stride src-base src-stride
                 x1 y1 x2 y2 sx0 sy0 r-fg g-fg b-fg)
           (type (unsigned-byte 32) rgba)
           (optimize (speed 3) (safety 0)))
  (when (and (< x1 x2) (< y1 y2))
    (let ((drow (+ dst-base (the fixnum (* y1 dst-stride)) x1))
          (srow (+ src-base (the fixnum (* sy0 src-stride)) sx0))
          (w (- x2 x1)))
      (declare (type fixnum drow srow w))
      (loop for y fixnum from y1 below y2 do
        (loop for dx fixnum from 0 below w do
          (let ((a (the fixnum (aref src (+ srow dx)))))
            (declare (type fixnum a))
            (cond
              ((= a 0))
              ((= a 255)
               (setf (aref dst (+ drow dx)) rgba))
              (t
               (let* ((di (+ drow dx))
                      (bg (the (unsigned-byte 32) (aref dst di)))
                      (r-bg (logand (ash bg -16) #xff))
                      (g-bg (logand (ash bg -8) #xff))
                      (b-bg (logand bg #xff))
                      (inv-a (- 255 a))
                      (r (ash (+ (* r-fg a) (* r-bg inv-a) 128) -8))
                      (g (ash (+ (* g-fg a) (* g-bg inv-a) 128) -8))
                      (b (ash (+ (* b-fg a) (* b-bg inv-a) 128) -8)))
                 (declare (type fixnum di r-bg g-bg b-bg inv-a r g b))
                 (setf (aref dst di)
                       (logior #xff000000 (ash r 16) (ash g 8) b)))))))
        (incf drow dst-stride)
        (incf srow src-stride)))))

(defun %map-rectangular-clip (clip x1 y1 x2 y2 max-x max-y fn)
  "Call FN with intersected integer (rx1 ry1 rx2 ry2) for each rectangle in CLIP.
   Returns T if CLIP was rectangular (including +everywhere+ and +nowhere+),
   or NIL if CLIP is non-rectangular and the caller should fall back."
  (declare (type fixnum x1 y1 x2 y2 max-x max-y))
  (let ((bx1 (%clamp-fixnum x1 0 max-x))
        (by1 (%clamp-fixnum y1 0 max-y))
        (bx2 (%clamp-fixnum x2 0 max-x))
        (by2 (%clamp-fixnum y2 0 max-y)))
    (declare (type fixnum bx1 by1 bx2 by2))
    (when (or (>= bx1 bx2) (>= by1 by2))
      (return-from %map-rectangular-clip t))
    (cond
      ((or (null clip) (eq clip +everywhere+))
       (funcall fn bx1 by1 bx2 by2)
       t)
      ((eq clip +nowhere+)
       t)
      ((typep clip 'standard-rectangle)
       (with-bounding-rectangle* (cx1 cy1 cx2 cy2) clip
         (let ((rx1 (max bx1 (floor cx1)))
               (ry1 (max by1 (floor cy1)))
               (rx2 (min bx2 (ceiling cx2)))
               (ry2 (min by2 (ceiling cy2))))
           (declare (type fixnum rx1 ry1 rx2 ry2))
           (when (and (< rx1 rx2) (< ry1 ry2))
             (funcall fn rx1 ry1 rx2 ry2))))
       t)
      ((typep clip 'standard-rectangle-set)
       (map-over-region-set-regions
        (lambda (r)
          (with-bounding-rectangle* (cx1 cy1 cx2 cy2) r
            (let ((rx1 (max bx1 (floor cx1)))
                  (ry1 (max by1 (floor cy1)))
                  (rx2 (min bx2 (ceiling cx2)))
                  (ry2 (min by2 (ceiling cy2))))
              (declare (type fixnum rx1 ry1 rx2 ry2))
              (when (and (< rx1 rx2) (< ry1 ry2))
                (funcall fn rx1 ry1 rx2 ry2)))))
        clip)
       t)
      (t nil))))

(defun %cocoa-fast-fill-rect (mirror design x1 y1 x2 y2 clip)
  "Attempt fast rectangular fill on MIRROR. Returns T if handled, NIL to fall back."
  (let ((image (mcclim-render:image-mirror-image mirror)))
    (unless image (return-from %cocoa-fast-fill-rect t))
    (let* ((d (%resolve-design design))
           (arr (clime:pattern-array image))
           (max-y (array-dimension arr 0))
           (max-x (array-dimension arr 1))
           (ix1 (floor x1))
           (iy1 (floor y1))
           (ix2 (ceiling x2))
           (iy2 (ceiling y2))
           (dirty-x1 max-x)
           (dirty-y1 max-y)
           (dirty-x2 0)
           (dirty-y2 0))
      (declare (type fixnum max-x max-y ix1 iy1 ix2 iy2 dirty-x1 dirty-y1 dirty-x2 dirty-y2))
      (multiple-value-bind (sv base) (cl-user::%resolve-array-data arr 0)
        (unless (typep sv '(simple-array (unsigned-byte 32) (*)))
          (return-from %cocoa-fast-fill-rect nil))
        (cond
          ((typep d 'color)
           (let ((rgba (logior #xff000000 (climi::%rgba-value d))))
             (unless (%map-rectangular-clip
                      clip ix1 iy1 ix2 iy2 max-x max-y
                      (lambda (rx1 ry1 rx2 ry2)
                        (%fast-fill-opaque sv base max-x rx1 ry1 rx2 ry2 rgba)
                        (when (< rx1 dirty-x1) (setf dirty-x1 rx1))
                        (when (< ry1 dirty-y1) (setf dirty-y1 ry1))
                        (when (> rx2 dirty-x2) (setf dirty-x2 rx2))
                        (when (> ry2 dirty-y2) (setf dirty-y2 ry2))))
               (return-from %cocoa-fast-fill-rect nil))))
          ((typep d '(or opacity climi::uniform-compositum))
           (let* ((rgba (climi::%rgba-value d))
                  (a (ldb (byte 8 24) rgba))
                  (r (ldb (byte 8 16) rgba))
                  (g (ldb (byte 8 8) rgba))
                  (b (ldb (byte 8 0) rgba)))
             (unless (%map-rectangular-clip
                      clip ix1 iy1 ix2 iy2 max-x max-y
                      (lambda (rx1 ry1 rx2 ry2)
                        (cond
                          ((= a 0))
                          ((= a 255)
                           (%fast-fill-opaque sv base max-x rx1 ry1 rx2 ry2
                                              (logior #xff000000 rgba)))
                          (t
                           (%fast-fill-blend sv base max-x rx1 ry1 rx2 ry2 r g b a)))
                        (when (< rx1 dirty-x1) (setf dirty-x1 rx1))
                        (when (< ry1 dirty-y1) (setf dirty-y1 ry1))
                        (when (> rx2 dirty-x2) (setf dirty-x2 rx2))
                        (when (> ry2 dirty-y2) (setf dirty-y2 ry2))))
               (return-from %cocoa-fast-fill-rect nil))))
          ((typep d 'climi::standard-flipping-ink)
           (let ((mask (logxor (climi::%rgba-value (flipping-ink-design1 d))
                               (climi::%rgba-value (flipping-ink-design2 d)))))
             (unless (%map-rectangular-clip
                      clip ix1 iy1 ix2 iy2 max-x max-y
                      (lambda (rx1 ry1 rx2 ry2)
                        (%fast-fill-xor sv base max-x rx1 ry1 rx2 ry2 mask)
                        (when (< rx1 dirty-x1) (setf dirty-x1 rx1))
                        (when (< ry1 dirty-y1) (setf dirty-y1 ry1))
                        (when (> rx2 dirty-x2) (setf dirty-x2 rx2))
                        (when (> ry2 dirty-y2) (setf dirty-y2 ry2))))
               (return-from %cocoa-fast-fill-rect nil))))
          (t
           (return-from %cocoa-fast-fill-rect nil)))
        (when (and (< dirty-x1 dirty-x2) (< dirty-y1 dirty-y2))
          (mcclim-render::%notify-image-updated
           mirror (make-rectangle* dirty-x1 dirty-y1 dirty-x2 dirty-y2)))
        t))))

(defmethod medium-clear-area ((medium cocoa-medium) x1 y1 x2 y2)
  (when-let ((mirror (medium-drawable medium)))
    (let ((tr (medium-device-transformation medium)))
      (climi::with-transformed-positions* (tr x1 y1 x2 y2)
        (when (< x2 x1) (rotatef x2 x1))
        (when (< y2 y1) (rotatef y2 y1))
        (mcclim-render:with-image-locked (mirror)
          (unless (%cocoa-fast-fill-rect mirror (medium-background medium)
                                         x1 y1 x2 y2 (medium-device-region medium))
            (call-next-method)))))))

(defmethod medium-draw-rectangle* ((medium cocoa-medium) x1 y1 x2 y2 filled)
  (let ((tr (medium-device-transformation medium)))
    (if (and filled (rectilinear-transformation-p tr))
        (when-let ((mirror (medium-drawable medium)))
          (climi::with-transformed-positions* (tr x1 y1 x2 y2)
            (when (< x2 x1) (rotatef x2 x1))
            (when (< y2 y1) (rotatef y2 y1))
            (let ((handled
                    (mcclim-render:with-image-locked (mirror)
                      (%cocoa-fast-fill-rect mirror (medium-ink medium)
                                             x1 y1 x2 y2 (medium-device-region medium)))))
              (unless handled
                (call-next-method)))))
        (call-next-method))))

(defmethod medium-draw-text* ((medium cocoa-medium) string x y
                              start end
                              align-x align-y
                              toward-x toward-y transform-glyphs)
  (let* ((len (length string))
         (end (if (null end) len (min end len)))
         (count (- end start)))
    (when (<= count 0)
      (return-from medium-draw-text*))
    (let ((mirror (medium-drawable medium)))
      (unless mirror
        (return-from medium-draw-text*))
      (let* ((ink (%resolve-design (medium-ink medium)))
             (clip (medium-device-region medium))
             (direction (medium-line-direction medium))
             (tr (mcclim-truetype:text-transformation
                  medium x y toward-x toward-y direction transform-glyphs)))
        ;; Fast path for solid color + translation transform + rectangular clip
        (unless (and (typep ink 'color)
                     (translation-transformation-p tr)
                     (or (null clip)
                         (eq clip +everywhere+)
                         (eq clip +nowhere+)
                         (typep clip 'standard-rectangle)
                         (typep clip 'standard-rectangle-set)))
          (return-from medium-draw-text* (call-next-method)))
        (when (eq clip +nowhere+)
          (return-from medium-draw-text*))
        (let* ((port (port medium))
               (font (text-style-mapping port (medium-text-style medium)))
               (glyph-ids (mcclim-render::glyph-codes-buffer medium count))
               (rgba (logior #xff000000 (climi::%rgba-value ink)))
               (r-fg (ldb (byte 8 16) rgba))
               (g-fg (ldb (byte 8 8) rgba))
               (b-fg (ldb (byte 8 0) rgba)))
          (mcclim-truetype:fill-glyph-indexes medium font string start end glyph-ids)
          (multiple-value-bind (gx gy xmin ymin xmax ymax)
              (mcclim-truetype:font-prepare-glyphs medium font string start end align-x align-y)
            (climi::with-transformed-position (tr gx gy)
              (let ((px (climi::round-coordinate gx))
                    (py (climi::round-coordinate gy)))
                (declare (type fixnum px py))
                (mcclim-render:with-image-locked (mirror)
                  (let ((image (mcclim-render:image-mirror-image mirror)))
                    (when image
                      (let* ((arr (clime:pattern-array image))
                             (max-y (array-dimension arr 0))
                             (max-x (array-dimension arr 1)))
                        (multiple-value-bind (dst dst-base) (cl-user::%resolve-array-data arr 0)
                          (loop for id fixnum from 0 below count
                                for code = (aref glyph-ids id)
                                for info = (mcclim-truetype:font-glyph-info font code direction)
                                for glyf = (mcclim-truetype:glyph-info-pixarray info)
                                do (let* ((gh (array-dimension glyf 0))
                                          (gw (array-dimension glyf 1))
                                          (x1 (- px (mcclim-truetype:glyph-info-origin-x info)))
                                          (y1 (- py (mcclim-truetype:glyph-info-origin-y info)))
                                          (x2 (+ x1 gw))
                                          (y2 (+ y1 gh)))
                                     (declare (type fixnum gh gw x1 y1 x2 y2))
                                     (when (and (> gw 0) (> gh 0))
                                       (multiple-value-bind (src src-base)
                                           (cl-user::%resolve-array-data glyf 0)
                                         (%map-rectangular-clip
                                          clip x1 y1 x2 y2 max-x max-y
                                          (lambda (rx1 ry1 rx2 ry2)
                                            (%fast-blit-glyph
                                             dst dst-base max-x
                                             src src-base gw
                                             rx1 ry1 rx2 ry2
                                             (- rx1 x1) (- ry1 y1)
                                             rgba r-fg g-fg b-fg)))))
                                     (incf px (mcclim-truetype:glyph-info-advance-dx info))
                                     (incf py (mcclim-truetype:glyph-info-advance-dy info)))))))))
                (climi::with-transformed-positions* (tr xmin ymin xmax ymax)
                  (mcclim-render::%notify-image-updated
                   mirror (make-rectangle* (floor xmin) (floor ymin)
                                           (ceiling xmax) (ceiling ymax)))))))))
      (values))))
