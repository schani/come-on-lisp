(in-package #:mcclim-cocoa)

;;; ============================================================================
;;; macOS NSEvent Keyboard & Modifier Translation -> McCLIM Events
;;; ============================================================================

(defun ns-modifiers-to-clim (flags)
  (logior (if (logtest flags +ns-mod-shift+)   +shift-key+   0)
          (if (logtest flags +ns-mod-control+) +control-key+ 0)
          (if (logtest flags +ns-mod-option+)  +meta-key+    0)
          (if (logtest flags +ns-mod-command+) +super-key+   0)))

;;; macOS Carbon/HIToolbox hardware virtual keyCodes -> (key-name . character)
(defparameter *macos-special-keycodes*
  '((36  . (:return    . #\Return))
    (76  . (:return    . #\Return))     ; keypad enter
    (48  . (:tab       . #\Tab))
    (49  . (:space     . #\Space))
    (51  . (:backspace . #\Backspace))  ; macOS Delete (backspace)
    (53  . (:escape    . #\Escape))
    (117 . (:delete    . #\Rubout))     ; macOS Forward Delete (fn+Delete)
    (123 . (:left      . nil))
    (124 . (:right     . nil))
    (125 . (:down      . nil))
    (126 . (:up        . nil))
    (115 . (:home      . nil))
    (119 . (:end       . nil))
    (116 . (:page-up   . nil))
    (121 . (:page-down . nil))
    (114 . (:insert    . nil))
    (122 . (:f1        . nil))
    (120 . (:f2        . nil))
    (99  . (:f3        . nil))
    (118 . (:f4        . nil))
    (96  . (:f5        . nil))
    (97  . (:f6        . nil))
    (98  . (:f7        . nil))
    (100 . (:f8        . nil))
    (101 . (:f9        . nil))
    (109 . (:f10       . nil))
    (103 . (:f11       . nil))
    (111 . (:f12       . nil))))

(defun char-to-clim-key-name (ch)
  (cond
    ((eql ch #\Return)    :return)
    ((eql ch #\Newline)   :return)
    ((eql ch #\Tab)       :tab)
    ((eql ch #\Space)     :space)
    ((eql ch #\Backspace) :backspace)
    ((eql ch #\Rubout)    :delete)
    ((eql ch #\Escape)    :escape)
    ((alpha-char-p ch)
     (intern (string (char-upcase ch)) :keyword))
    ((graphic-char-p ch)
     (intern (string ch) :keyword))
    (t
     (intern (format nil "KEY-~D" (char-code ch)) :keyword))))

(defun decode-ns-key-event (event)
  "Decode an AppKit keyDown/keyUp NSEvent into
   (values modifier-state key-name character key-code)."
  (let* ((flags (objc-send-u64 event "modifierFlags"))
         (mods (ns-modifiers-to-clim flags))
         (keycode (objc-send-u16 event "keyCode"))
         (special (assoc keycode *macos-special-keycodes*)))
    (when special
      (let* ((kname (cadr special))
             (ch (cddr special)))
        (return-from decode-ns-key-event
          (values mods kname ch (if ch (char-code ch) keycode)))))
    ;; For Control / Meta (Option) / Super (Command), use charactersIgnoringModifiers
    ;; so Option+x gives #\x + +meta-key+ instead of macOS's dead/accented "≈",
    ;; and Control+x gives #\x + +control-key+ instead of control code 24!
    (let* ((has-cmd-mod (logtest mods (logior +control-key+ +meta-key+ +super-key+)))
           (nsstr (objc-send-ptr event
                                 (if has-cmd-mod
                                     "charactersIgnoringModifiers"
                                     "characters")))
           (str (nsstring-to-lisp nsstr))
           (ch (and (> (length str) 0) (char str 0))))
      (cond
        ((null ch)
         (values mods (intern (format nil "KEYCODE-~D" keycode) :keyword) nil keycode))
        ;; Ignore macOS private-use function key codepoints (0xF700..0xF8FF) if unmapped
        ((<= #xF700 (char-code ch) #xF8FF)
         (values mods (intern (format nil "FUNC-~X" (char-code ch)) :keyword) nil keycode))
        (t
         ;; When Control/Meta/Super is held without Shift, ensure lowercase letter
         ;; (and strip Shift from character if needed so C-x / M-x match CLIM gestures).
         (let* ((eff-ch (if (and has-cmd-mod
                                 (zerop (logand mods +shift-key+))
                                 (upper-case-p ch))
                            (char-downcase ch)
                            ch))
                (kname (char-to-clim-key-name eff-ch)))
           (values mods kname eff-ch (char-code eff-ch))))))))
