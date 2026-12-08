;;;; Come On Lisp — Pure-Lisp Native macOS ARM64 Mach-O 64-bit Executable Emitter
;;;; Generates complete, kernel-accepted, SHA-256 ad-hoc signed Apple Silicon
;;;; Mach-O executables with LC_DYLD_CHAINED_FIXUPS directly from Common Lisp.
;;;; ZERO C compiler, ZERO ld, ZERO codesign required!

(in-package #:col-comp)

;;; ============================================================================
;;; Pure-Lisp SHA-256 (Fixnum-Only 32-bit Arithmetic, Zero Bignums!)
;;; ============================================================================

(defparameter *sha256-k*
  (make-array 64 :element-type '(unsigned-byte 32) :initial-contents
    '(#x428a2f98 #x71374491 #xb5c0fbcf #xe9b5dba5 #x3956c25b #x59f111f1 #x923f82a4 #xab1c5ed5
    #xd807aa98 #x12835b01 #x243185be #x550c7dc3 #x72be5d74 #x80deb1fe #x9bdc06a7 #xc19bf174
    #xe49b69c1 #xefbe4786 #x0fc19dc6 #x240ca1cc #x2de92c6f #x4a7484aa #x5cb0a9dc #x76f988da
    #x983e5152 #xa831c66d #xb00327c8 #xbf597fc7 #xc6e00bf3 #xd5a79147 #x06ca6351 #x14292967
    #x27b70a85 #x2e1b2138 #x4d2c6dfc #x53380d13 #x650a7354 #x766a0abb #x81c2c92e #x92722c85
    #xa2bfe8a1 #xa81a664b #xc24b8b70 #xc76c51a3 #xd192e819 #xd6990624 #xf40e3585 #x106aa070
    #x19a4c116 #x1e376c08 #x2748774c #x34b0bcb5 #x391c0cb3 #x4ed8aa4a #x5b9cca4f #x682e6ff3
    #x748f82ee #x78a5636f #x84c87814 #x8cc70208 #x90befffa #xa4506ceb #xbef9a3f7 #xc67178f2)))

(defun u32 (x)
  (declare (optimize (speed 3) (safety 0)) (type fixnum x))
  (logand x #xFFFFFFFF))

(defun rotr32 (x n)
  (declare (optimize (speed 3) (safety 0)) (type fixnum x n))
  (logand (logior (ash x (- n)) (ash x (- 32 n))) #xFFFFFFFF))

(define-compiler-macro u32 (x)
  `(logand ,x #xffffffff))

(define-compiler-macro rotr32 (&whole form x count)
  (if (typep count '(integer 0 32))
      (let ((word (gensym "WORD")))
        `(let ((,word ,x))
           (logior (logand (ash ,word ,(- count)) #xffffffff)
                   (ash (logand ,word ,(1- (ash 1 count))) ,(- 32 count)))))
      form))

(defun sha256-slice (bytes start end)
  "Compute 32-byte SHA-256 digest of BYTES[START..END) as a (simple-array (unsigned-byte 8) (32))."
  (declare (optimize (speed 3) (safety 0))
           (type (simple-array (unsigned-byte 8) (*)) bytes)
           (type fixnum start end))
  (let* ((len (- end start))
         (bit-len (* len 8))
         ;; Padded length: multiple of 64 with room for 0x80 and 8-byte BE length
         (pad-len (* 64 (ceiling (+ len 9) 64)))
         (buf (make-array pad-len :element-type '(unsigned-byte 8) :initial-element 0))
         #-col (w (make-array 64 :element-type '(unsigned-byte 32) :initial-element 0))
         (h0 #x6a09e667) (h1 #xbb67ae85) (h2 #x3c6ef372) (h3 #xa54ff53a)
         (h4 #x510e527f) (h5 #x9b05688c) (h6 #x1f83d9ab) (h7 #x5be0cd19)
         (k *sha256-k*))
    (declare (type fixnum len bit-len pad-len h0 h1 h2 h3 h4 h5 h6 h7)
             (type (simple-array (unsigned-byte 8) (*)) buf)
             (type (simple-array (unsigned-byte 32) (*)) k #-col w))
    (replace buf bytes :start2 start :end2 end)
    (setf (aref buf len) #x80)
    ;; 64-bit big-endian bit length at end of buf
    (dotimes (j 8)
      (setf (aref buf (the fixnum (- pad-len 1 j)))
            (logand (ash bit-len (the fixnum (* -8 j))) #xFF)))
    #+col
    (let ((state (make-array 8 :element-type '(unsigned-byte 32)
                             :initial-contents (list h0 h1 h2 h3 h4 h5 h6 h7)))
          (out (make-array 32 :element-type '(unsigned-byte 8))))
      (cl-user::%rt-call #.col-abi::+rt-sha256-blocks+ buf k state out)
      out)
    #-col
    ;; Process each 64-byte block
    (let ((off 0))
      (declare (type fixnum off))
      (loop while (< off pad-len) do
        (let ((i 0))
          (declare (type fixnum i))
          (loop while (< i 16) do
            (let ((b (the fixnum (+ off (the fixnum (ash i 2))))))
              (declare (type fixnum b))
              (setf (aref w i)
                    (logior (ash (aref buf b) 24)
                            (ash (aref buf (the fixnum (+ b 1))) 16)
                            (ash (aref buf (the fixnum (+ b 2))) 8)
                            (aref buf (the fixnum (+ b 3))))))
            (setq i (the fixnum (+ i 1)))))
        (let ((i 16))
          (declare (type fixnum i))
          (loop while (< i 64) do
            (let* ((w15 (aref w (the fixnum (- i 15))))
                   (w2  (aref w (the fixnum (- i 2))))
                   (s0 (logxor (rotr32 w15 7) (rotr32 w15 18) (ash w15 -3)))
                   (s1 (logxor (rotr32 w2 17) (rotr32 w2 19) (ash w2 -10))))
              (declare (type fixnum w15 w2 s0 s1))
              (setf (aref w i)
                    (u32 (the fixnum (+ (aref w (the fixnum (- i 16))) s0
                                        (aref w (the fixnum (- i 7))) s1)))))
            (setq i (the fixnum (+ i 1)))))
        (let ((a h0) (b h1) (c h2) (d h3) (e h4) (f h5) (g h6) (h h7)
              (i 0))
          (declare (type fixnum a b c d e f g h i))
          (loop while (< i 64) do
            (let* ((s1 (logxor (rotr32 e 6) (rotr32 e 11) (rotr32 e 25)))
                   (ch (logxor g (logand e (logxor f g))))
                   (ki (the fixnum (aref k i)))
                   (t1 (u32 (the fixnum (+ h s1 ch ki (aref w i)))))
                   (s0 (logxor (rotr32 a 2) (rotr32 a 13) (rotr32 a 22)))
                   (maj (logior (logand a b) (logand c (logxor a b))))
                   (t2 (u32 (the fixnum (+ s0 maj)))))
              (declare (type fixnum s1 ch ki t1 s0 maj t2))
              (setq h g
                    g f
                    f e
                    e (u32 (the fixnum (+ d t1)))
                    d c
                    c b
                    b a
                    a (u32 (the fixnum (+ t1 t2)))))
            (setq i (the fixnum (+ i 1))))
          (setq h0 (u32 (the fixnum (+ h0 a)))
                h1 (u32 (the fixnum (+ h1 b)))
                h2 (u32 (the fixnum (+ h2 c)))
                h3 (u32 (the fixnum (+ h3 d)))
                h4 (u32 (the fixnum (+ h4 e)))
                h5 (u32 (the fixnum (+ h5 f)))
                h6 (u32 (the fixnum (+ h6 g)))
                h7 (u32 (the fixnum (+ h7 h)))))
        (setq off (the fixnum (+ off 64)))))
    #-col
    (let ((out (make-array 32 :element-type '(unsigned-byte 8) :initial-element 0))
          (hs (vector h0 h1 h2 h3 h4 h5 h6 h7)))
      (dotimes (i 8 out)
        (let ((hv (the fixnum (svref hs i))))
          (setf (aref out (+ (* i 4) 0)) (logand (ash hv -24) #xFF)
                (aref out (+ (* i 4) 1)) (logand (ash hv -16) #xFF)
                (aref out (+ (* i 4) 2)) (logand (ash hv -8)  #xFF)
                (aref out (+ (* i 4) 3)) (logand hv #xFF)))))))

;;; ============================================================================
;;; Byte-Buffer Helpers (Little-Endian & Big-Endian)
;;; ============================================================================

(defun macho-align (n a)
  (let ((rem (mod n a)))
    (if (= rem 0) n (+ n (- a rem)))))

(defun mb-put-u8 (buf pos v)
  (setf (aref buf pos) (logand v #xFF))
  (+ pos 1))

(defun mb-put-u16-le (buf pos v)
  (setf (aref buf pos)       (logand v #xFF)
        (aref buf (+ pos 1)) (logand (ash v -8) #xFF))
  (+ pos 2))

(defun mb-put-u32-le (buf pos v)
  (setf (aref buf pos)       (logand v #xFF)
        (aref buf (+ pos 1)) (logand (ash v -8) #xFF)
        (aref buf (+ pos 2)) (logand (ash v -16) #xFF)
        (aref buf (+ pos 3)) (logand (ash v -24) #xFF))
  (+ pos 4))

(defun mb-put-u64-le (buf pos v)
  (dotimes (i 8)
    (setf (aref buf (+ pos i)) (logand (ash v (* -8 i)) #xFF)))
  (+ pos 8))

(defun mb-put-u32-be (buf pos v)
  (setf (aref buf pos)       (logand (ash v -24) #xFF)
        (aref buf (+ pos 1)) (logand (ash v -16) #xFF)
        (aref buf (+ pos 2)) (logand (ash v -8) #xFF)
        (aref buf (+ pos 3)) (logand v #xFF))
  (+ pos 4))

(defun mb-put-u64-be (buf pos v)
  (dotimes (i 8)
    (setf (aref buf (+ pos i)) (logand (ash v (* -8 (- 7 i))) #xFF)))
  (+ pos 8))

(defun mb-put-str16 (buf pos s)
  "Write NUL-padded 16-byte fixed Mach-O segment/section name."
  (dotimes (i 16)
    (setf (aref buf (+ pos i))
          (if (< i (length s)) (char-code (char s i)) 0)))
  (+ pos 16))

(defun mb-put-cstr (buf pos s)
  "Write NUL-terminated ASCII string."
  (dotimes (i (length s))
    (setf (aref buf (+ pos i)) (char-code (char s i))))
  (setf (aref buf (+ pos (length s))) 0)
  (+ pos (length s) 1))

(defun mb-put-bytes (buf pos src)
  (let ((end (+ pos (length src))))
    (replace buf src :start1 pos :end1 end)
    end))

;;; ============================================================================
;;; Mach-O 64-bit Constants (macOS ARM64)
;;; ============================================================================

(defconstant +mh-magic-64+             #xFEEDFACF)
(defconstant +cpu-type-arm64+          #x0100000C)
(defconstant +cpu-subtype-arm64-all+   0)
(defconstant +mh-execute+              2)
(defconstant +mh-flags-default+        #x00200085) ; NOUNDEFS|DYLDLINK|TWOLEVEL|PIE

(defconstant +lc-symtab+               #x02)
(defconstant +lc-dysymtab+             #x0B)
(defconstant +lc-load-dylib+           #x0C)
(defconstant +lc-load-dylinker+        #x0E)
(defconstant +lc-segment-64+           #x19)
(defconstant +lc-code-signature+       #x1D)
(defconstant +lc-main+                 #x80000028)
(defconstant +lc-build-version+        #x32)
(defconstant +lc-dyld-exports-trie+    #x80000033)
(defconstant +lc-dyld-chained-fixups+  #x80000034)

(defconstant +macho-page-size+         16384) ; 16 KB on Apple Silicon ARM64
(defconstant +macho-text-vmaddr+       #x100000000)

;;; ============================================================================
;;; Chained Fixups Builder (Binds __DATA_CONST,__got to libSystem.B.dylib)
;;; ============================================================================

(defun build-chained-fixups (imports data-const-fileoff)
  "Build LC_DYLD_CHAINED_FIXUPS blob binding IMPORTS (list of C symbol names like \"_mmap\")
   to sequential 8-byte GOT slots starting at offset 0 of __DATA_CONST."
  (let* ((n (length imports))
         ;; Symbol string table starts with a leading NUL byte (offset 0 = empty)
         (sym-offsets (make-array n))
         (sym-pos 1))
    (let ((i 0))
      (dolist (name imports)
        (setf (aref sym-offsets i) sym-pos)
        (incf sym-pos (1+ (length name)))
        (incf i)))
    (let* ((starts-off 32)
           ;; dyld_chained_starts_in_image: 4 (seg_count=5) + 5*4 (seg_info_offset) = 24 bytes
           (seg2-starts-rel 24)
           (pages (ceiling (* n 8) +macho-page-size+))
           (starts-size (+ 22 (* pages 2)))
           (imports-off (macho-align (+ starts-off seg2-starts-rel starts-size) 8))
           (symbols-off (macho-align (+ imports-off (* n 4)) 4))
           (total-size  (macho-align (+ symbols-off sym-pos) 8))
           (blob (make-array total-size :element-type '(unsigned-byte 8) :initial-element 0)))
      ;; 1. dyld_chained_fixups_header (28 bytes)
      (mb-put-u32-le blob 0  0)            ; fixups_version = 0
      (mb-put-u32-le blob 4  starts-off)   ; starts_offset
      (mb-put-u32-le blob 8  imports-off)  ; imports_offset
      (mb-put-u32-le blob 12 symbols-off)  ; symbols_offset
      (mb-put-u32-le blob 16 n)            ; imports_count
      (mb-put-u32-le blob 20 1)            ; imports_format = DYLD_CHAINED_IMPORT
      (mb-put-u32-le blob 24 0)            ; symbols_format = 0
      ;; 2. dyld_chained_starts_in_image (5 segments: PAGEZERO, TEXT, DATA_CONST, DATA, LINKEDIT)
      (mb-put-u32-le blob (+ starts-off 0) 5)
      (mb-put-u32-le blob (+ starts-off 4) 0)               ; seg 0 __PAGEZERO
      (mb-put-u32-le blob (+ starts-off 8) 0)               ; seg 1 __TEXT
      (mb-put-u32-le blob (+ starts-off 12) seg2-starts-rel); seg 2 __DATA_CONST
      (mb-put-u32-le blob (+ starts-off 16) 0)              ; seg 3 __DATA
      (mb-put-u32-le blob (+ starts-off 20) 0)              ; seg 4 __LINKEDIT
      ;; 3. dyld_chained_starts_in_segment for __DATA_CONST
      (let ((p (+ starts-off seg2-starts-rel)))
        (mb-put-u32-le blob (+ p 0)  starts-size)                    ; size
        (mb-put-u16-le blob (+ p 4)  +macho-page-size+)     ; page_size = 16384
        (mb-put-u16-le blob (+ p 6)  6)                     ; DYLD_CHAINED_PTR_64_OFFSET
        (mb-put-u64-le blob (+ p 8)  data-const-fileoff)    ; segment_offset
        (mb-put-u32-le blob (+ p 16) 0)                     ; max_valid_pointer
        (mb-put-u16-le blob (+ p 20) pages))               ; every page starts at slot zero
      ;; 4. dyld_chained_import[n]: lib_ordinal=1 (bits 0..7), weak=0 (bit 8), name_offset (bits 9..31)
      (dotimes (i n)
        (let ((imp (logior 1 (ash (aref sym-offsets i) 9))))
          (mb-put-u32-le blob (+ imports-off (* i 4)) imp)))
      ;; 5. Symbol names
      (let ((i 0))
        (dolist (name imports)
          (mb-put-cstr blob (+ symbols-off (aref sym-offsets i)) name)
          (incf i)))
      blob)))

;;; ============================================================================
;;; Pure-Lisp Ad-Hoc Linker-Signed LC_CODE_SIGNATURE Builder (SHA-256)
;;; ============================================================================

(defun build-code-signature (img code-limit exec-seg-limit ident)
  "Build embedded SuperBlob + CodeDirectory (v0x20400, SHA-256, flags=0x20002)
   over IMG[0..CODE-LIMIT)."
  (let* ((ident-len (1+ (length ident)))
         (n-slots (ceiling code-limit 4096))
         (cd-hdr-size 88)
         (hash-off (+ cd-hdr-size ident-len))
         (cd-len (+ hash-off (* n-slots 32)))
         (sb-len (+ 20 cd-len))
         (cs (make-array (macho-align sb-len 16) :element-type '(unsigned-byte 8) :initial-element 0)))
    ;; SuperBlob header (20 bytes, big-endian)
    (mb-put-u32-be cs 0  #xFADE0CC0) ; CSMAGIC_EMBEDDED_SIGNATURE
    (mb-put-u32-be cs 4  sb-len)
    (mb-put-u32-be cs 8  1)          ; count = 1
    (mb-put-u32-be cs 12 0)          ; CSSLOT_CODEDIRECTORY
    (mb-put-u32-be cs 16 20)         ; offset = 20
    ;; CodeDirectory header (88 bytes at offset 20, big-endian)
    (let ((p 20))
      (mb-put-u32-be cs (+ p 0)  #xFADE0C02) ; CSMAGIC_CODEDIRECTORY
      (mb-put-u32-be cs (+ p 4)  cd-len)
      (mb-put-u32-be cs (+ p 8)  #x00020400) ; version 2.04
      (mb-put-u32-be cs (+ p 12) #x00020002) ; CS_ADHOC | CS_LINKER_SIGNED
      (mb-put-u32-be cs (+ p 16) hash-off)
      (mb-put-u32-be cs (+ p 20) cd-hdr-size); identOffset = 88
      (mb-put-u32-be cs (+ p 24) 0)          ; nSpecialSlots
      (mb-put-u32-be cs (+ p 28) n-slots)    ; nCodeSlots
      (mb-put-u32-be cs (+ p 32) code-limit) ; codeLimit
      (mb-put-u8     cs (+ p 36) 32)         ; hashSize = 32 (SHA-256)
      (mb-put-u8     cs (+ p 37) 2)          ; hashType = 2 (SHA-256)
      (mb-put-u8     cs (+ p 38) 0)          ; platform
      (mb-put-u8     cs (+ p 39) 12)         ; pageSize = log2(4096) = 12
      (mb-put-u32-be cs (+ p 40) 0)          ; spare2
      (mb-put-u32-be cs (+ p 44) 0)          ; scatterOffset
      (mb-put-u32-be cs (+ p 48) 0)          ; teamOffset
      (mb-put-u32-be cs (+ p 52) 0)          ; spare3
      (mb-put-u64-be cs (+ p 56) 0)          ; codeLimit64
      (mb-put-u64-be cs (+ p 64) 0)          ; execSegBase
      (mb-put-u64-be cs (+ p 72) exec-seg-limit) ; execSegLimit
      (mb-put-u64-be cs (+ p 80) 1)          ; CS_EXECSEG_MAIN_BINARY
      ;; Identifier string
      (mb-put-cstr cs (+ p cd-hdr-size) ident)
      ;; Page SHA-256 hashes
      (dotimes (s n-slots)
        (let* ((lo (* s 4096))
               (hi (min (+ lo 4096) code-limit))
               (digest (sha256-slice img lo hi)))
          (mb-put-bytes cs (+ p hash-off (* s 32)) digest))))
    cs))

;;; ============================================================================
;;; Complete ARM64 Mach-O 64-bit Executable Writer
;;; ============================================================================

(defun macho-layout (text-bytes data-bytes imports)
  "Compute exact segment/section offsets & virtual addresses for a Mach-O executable.
   Returns plist (:text-off :text-vm :got-off :got-vm :data-off :data-vm :linkedit-off ...)."
  (let* ((header-size 32)
         ;; Load command sizes:
         ;;   0: LC_SEGMENT_64 __PAGEZERO        72
         ;;   1: LC_SEGMENT_64 __TEXT + 1 sect   72 + 80 = 152
         ;;   2: LC_SEGMENT_64 __DATA_CONST + 1  72 + 80 = 152
         ;;   3: LC_SEGMENT_64 __DATA + 1 sect   72 + 80 = 152
         ;;   4: LC_SEGMENT_64 __LINKEDIT        72
         ;;   5: LC_DYLD_CHAINED_FIXUPS          16
         ;;   6: LC_DYLD_EXPORTS_TRIE            16
         ;;   7: LC_SYMTAB                       24
         ;;   8: LC_DYSYMTAB                     80
         ;;   9: LC_LOAD_DYLINKER (/usr/lib/dyld) 32
         ;;  10: LC_BUILD_VERSION                32
         ;;  11: LC_MAIN                         24
         ;;  12: LC_LOAD_DYLIB (libSystem)       56
         ;;  13: LC_CODE_SIGNATURE               16
         (ncmds 14)
         (sizeofcmds (+ 72 152 152 152 72 16 16 24 80 32 32 24 56 16))
         (text-off (macho-align (+ header-size sizeofcmds) 16))
         (text-size (length text-bytes))
         (text-seg-size (macho-align (+ text-off text-size) +macho-page-size+))
         ;; __DATA_CONST (__got)
         (got-off text-seg-size)
         (got-vm (+ +macho-text-vmaddr+ got-off))
         (got-size (max 8 (* (length imports) 8)))
         (data-const-seg-size (macho-align got-size +macho-page-size+))
         ;; __DATA (__data)
         (data-off (+ got-off data-const-seg-size))
         (data-vm (+ +macho-text-vmaddr+ data-off))
         (data-size (max 16 (length data-bytes)))
         (data-seg-size (macho-align data-size +macho-page-size+))
         ;; __LINKEDIT
         (linkedit-off (+ data-off data-seg-size))
         (linkedit-vm (+ +macho-text-vmaddr+ linkedit-off)))
    (list :ncmds ncmds :sizeofcmds sizeofcmds
          :text-off text-off :text-size text-size :text-vm (+ +macho-text-vmaddr+ text-off)
          :text-seg-size text-seg-size
          :got-off got-off :got-size got-size :got-vm got-vm
          :data-const-seg-size data-const-seg-size
          :data-off data-off :data-size data-size :data-vm data-vm
          :data-seg-size data-seg-size
          :linkedit-off linkedit-off :linkedit-vm linkedit-vm)))

(defun write-macho-executable (path text-bytes data-bytes imports entry-rel-off
                               &key (ident "col"))
  "Write a complete, signed, runnable macOS ARM64 Mach-O executable to PATH.
   TEXT-BYTES: (simple-array (unsigned-byte 8) (*)) ARM64 machine code placed at :text-off.
   DATA-BYTES: (simple-array (unsigned-byte 8) (*)) writable initial __DATA bytes.
   IMPORTS:    list of C symbol names from /usr/lib/libSystem.B.dylib (bound into __got[0..N-1]).
   ENTRY-REL-OFF: byte offset of _main relative to start of TEXT-BYTES."
  (let* ((lay (macho-layout text-bytes data-bytes imports))
         (ncmds (getf lay :ncmds))
         (sizeofcmds (getf lay :sizeofcmds))
         (text-off (getf lay :text-off))
         (text-size (getf lay :text-size))
         (text-vm (getf lay :text-vm))
         (text-seg-size (getf lay :text-seg-size))
         (got-off (getf lay :got-off))
         (got-size (getf lay :got-size))
         (got-vm (getf lay :got-vm))
         (data-const-seg-size (getf lay :data-const-seg-size))
         (data-off (getf lay :data-off))
         (data-size (getf lay :data-size))
         (data-vm (getf lay :data-vm))
         (data-seg-size (getf lay :data-seg-size))
         (linkedit-off (getf lay :linkedit-off))
         (linkedit-vm (getf lay :linkedit-vm))
         ;; Build __LINKEDIT blobs
         (fixups (build-chained-fixups imports got-off))
         (fixups-off linkedit-off)
         (fixups-size (length fixups))
         ;; Minimal empty exports trie (8 zero bytes: terminal=0, children=0)
         (exports-off (macho-align (+ fixups-off fixups-size) 8))
         (exports-size 8)
         ;; Empty symtab/strtab (4 zero bytes)
         (symoff (macho-align (+ exports-off exports-size) 8))
         (stroff symoff)
         (strsize 4)
         ;; Code signature offset (16-byte aligned!)
         (cs-off (macho-align (+ stroff strsize) 16))
         ;; Predict code signature size (depends only on cs-off and ident!)
         (cs-n-slots (ceiling cs-off 4096))
         (cs-raw-len (+ 20 88 (1+ (length ident)) (* cs-n-slots 32)))
         (cs-size (macho-align cs-raw-len 16))
         (total-file-size (+ cs-off cs-size))
         (linkedit-filesize (- total-file-size linkedit-off))
         (linkedit-vmsize (macho-align linkedit-filesize +macho-page-size+))
         (img (make-array total-file-size :element-type '(unsigned-byte 8) :initial-element 0))
         (p 0))
    ;; ---- Mach-O 64-bit Header (32 bytes) ----
    (setq p (mb-put-u32-le img p +mh-magic-64+))
    (setq p (mb-put-u32-le img p +cpu-type-arm64+))
    (setq p (mb-put-u32-le img p +cpu-subtype-arm64-all+))
    (setq p (mb-put-u32-le img p +mh-execute+))
    (setq p (mb-put-u32-le img p ncmds))
    (setq p (mb-put-u32-le img p sizeofcmds))
    (setq p (mb-put-u32-le img p +mh-flags-default+))
    (setq p (mb-put-u32-le img p 0)) ; reserved
    ;; ---- LC 0: __PAGEZERO (72 bytes) ----
    (setq p (mb-put-u32-le img p +lc-segment-64+))
    (setq p (mb-put-u32-le img p 72))
    (setq p (mb-put-str16  img p "__PAGEZERO"))
    (setq p (mb-put-u64-le img p 0))
    (setq p (mb-put-u64-le img p +macho-text-vmaddr+))
    (setq p (mb-put-u64-le img p 0))
    (setq p (mb-put-u64-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    ;; ---- LC 1: __TEXT + __text section (152 bytes) ----
    (setq p (mb-put-u32-le img p +lc-segment-64+))
    (setq p (mb-put-u32-le img p 152))
    (setq p (mb-put-str16  img p "__TEXT"))
    (setq p (mb-put-u64-le img p +macho-text-vmaddr+))
    (setq p (mb-put-u64-le img p text-seg-size))
    (setq p (mb-put-u64-le img p 0))
    (setq p (mb-put-u64-le img p text-seg-size))
    (setq p (mb-put-u32-le img p 5)) ; maxprot = r-x
    (setq p (mb-put-u32-le img p 5)) ; initprot = r-x
    (setq p (mb-put-u32-le img p 1)) ; nsects = 1
    (setq p (mb-put-u32-le img p 0)) ; flags
    ;; section __TEXT,__text (80 bytes)
    (setq p (mb-put-str16  img p "__text"))
    (setq p (mb-put-str16  img p "__TEXT"))
    (setq p (mb-put-u64-le img p text-vm))
    (setq p (mb-put-u64-le img p text-size))
    (setq p (mb-put-u32-le img p text-off))
    (setq p (mb-put-u32-le img p 4)) ; align 2^4 = 16
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p #x80000400)) ; S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    ;; ---- LC 2: __DATA_CONST + __got section (152 bytes) ----
    (setq p (mb-put-u32-le img p +lc-segment-64+))
    (setq p (mb-put-u32-le img p 152))
    (setq p (mb-put-str16  img p "__DATA_CONST"))
    (setq p (mb-put-u64-le img p got-vm))
    (setq p (mb-put-u64-le img p data-const-seg-size))
    (setq p (mb-put-u64-le img p got-off))
    (setq p (mb-put-u64-le img p data-const-seg-size))
    (setq p (mb-put-u32-le img p 3)) ; rw-
    (setq p (mb-put-u32-le img p 3))
    (setq p (mb-put-u32-le img p 1))
    (setq p (mb-put-u32-le img p #x10)) ; SG_READ_ONLY
    ;; section __DATA_CONST,__got (80 bytes)
    (setq p (mb-put-str16  img p "__got"))
    (setq p (mb-put-str16  img p "__DATA_CONST"))
    (setq p (mb-put-u64-le img p got-vm))
    (setq p (mb-put-u64-le img p got-size))
    (setq p (mb-put-u32-le img p got-off))
    (setq p (mb-put-u32-le img p 3)) ; align 2^3 = 8
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 6)) ; S_NON_LAZY_SYMBOL_POINTERS
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    ;; ---- LC 3: __DATA + __data section (152 bytes) ----
    (setq p (mb-put-u32-le img p +lc-segment-64+))
    (setq p (mb-put-u32-le img p 152))
    (setq p (mb-put-str16  img p "__DATA"))
    (setq p (mb-put-u64-le img p data-vm))
    (setq p (mb-put-u64-le img p data-seg-size))
    (setq p (mb-put-u64-le img p data-off))
    (setq p (mb-put-u64-le img p data-seg-size))
    (setq p (mb-put-u32-le img p 3)) ; rw-
    (setq p (mb-put-u32-le img p 3))
    (setq p (mb-put-u32-le img p 1))
    (setq p (mb-put-u32-le img p 0))
    ;; section __DATA,__data (80 bytes)
    (setq p (mb-put-str16  img p "__data"))
    (setq p (mb-put-str16  img p "__DATA"))
    (setq p (mb-put-u64-le img p data-vm))
    (setq p (mb-put-u64-le img p data-size))
    (setq p (mb-put-u32-le img p data-off))
    (setq p (mb-put-u32-le img p 4)) ; align 2^4 = 16
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    ;; ---- LC 4: __LINKEDIT (72 bytes) ----
    (setq p (mb-put-u32-le img p +lc-segment-64+))
    (setq p (mb-put-u32-le img p 72))
    (setq p (mb-put-str16  img p "__LINKEDIT"))
    (setq p (mb-put-u64-le img p linkedit-vm))
    (setq p (mb-put-u64-le img p linkedit-vmsize))
    (setq p (mb-put-u64-le img p linkedit-off))
    (setq p (mb-put-u64-le img p linkedit-filesize))
    (setq p (mb-put-u32-le img p 1)) ; r--
    (setq p (mb-put-u32-le img p 1))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p 0))
    ;; ---- LC 5: LC_DYLD_CHAINED_FIXUPS (16 bytes) ----
    (setq p (mb-put-u32-le img p +lc-dyld-chained-fixups+))
    (setq p (mb-put-u32-le img p 16))
    (setq p (mb-put-u32-le img p fixups-off))
    (setq p (mb-put-u32-le img p fixups-size))
    ;; ---- LC 6: LC_DYLD_EXPORTS_TRIE (16 bytes) ----
    (setq p (mb-put-u32-le img p +lc-dyld-exports-trie+))
    (setq p (mb-put-u32-le img p 16))
    (setq p (mb-put-u32-le img p exports-off))
    (setq p (mb-put-u32-le img p exports-size))
    ;; ---- LC 7: LC_SYMTAB (24 bytes) ----
    (setq p (mb-put-u32-le img p +lc-symtab+))
    (setq p (mb-put-u32-le img p 24))
    (setq p (mb-put-u32-le img p symoff))
    (setq p (mb-put-u32-le img p 0))
    (setq p (mb-put-u32-le img p stroff))
    (setq p (mb-put-u32-le img p strsize))
    ;; ---- LC 8: LC_DYSYMTAB (80 bytes) ----
    (setq p (mb-put-u32-le img p +lc-dysymtab+))
    (setq p (mb-put-u32-le img p 80))
    (dotimes (i 18) (setq p (mb-put-u32-le img p 0)))
    ;; ---- LC 9: LC_LOAD_DYLINKER /usr/lib/dyld (32 bytes) ----
    (let ((start-p p))
      (setq p (mb-put-u32-le img p +lc-load-dylinker+))
      (setq p (mb-put-u32-le img p 32))
      (setq p (mb-put-u32-le img p 12))
      (mb-put-cstr img p "/usr/lib/dyld")
      (setq p (+ start-p 32)))
    ;; ---- LC 10: LC_BUILD_VERSION (32 bytes: macOS 14.0, sdk 14.0) ----
    (setq p (mb-put-u32-le img p +lc-build-version+))
    (setq p (mb-put-u32-le img p 32))
    (setq p (mb-put-u32-le img p 1))          ; PLATFORM_MACOS
    (setq p (mb-put-u32-le img p #x000E0000)) ; minos 14.0.0
    (setq p (mb-put-u32-le img p #x000E0000)) ; sdk 14.0.0
    (setq p (mb-put-u32-le img p 1))          ; ntools = 1
    (setq p (mb-put-u32-le img p 3))          ; TOOL_LD
    (setq p (mb-put-u32-le img p #x00010000)) ; version 1.0
    ;; ---- LC 11: LC_MAIN (24 bytes) ----
    (setq p (mb-put-u32-le img p +lc-main+))
    (setq p (mb-put-u32-le img p 24))
    (setq p (mb-put-u64-le img p (+ text-off entry-rel-off)))
    (setq p (mb-put-u64-le img p (* 32 1024 1024)))
    ;; ---- LC 12: LC_LOAD_DYLIB /usr/lib/libSystem.B.dylib (56 bytes) ----
    (let ((start-p p))
      (setq p (mb-put-u32-le img p +lc-load-dylib+))
      (setq p (mb-put-u32-le img p 56))
      (setq p (mb-put-u32-le img p 24))         ; name offset
      (setq p (mb-put-u32-le img p 2))          ; timestamp
      (setq p (mb-put-u32-le img p #x054F0000)) ; current version
      (setq p (mb-put-u32-le img p #x00010000)) ; compat version 1.0.0
      (mb-put-cstr img p "/usr/lib/libSystem.B.dylib")
      (setq p (+ start-p 56)))
    ;; ---- LC 13: LC_CODE_SIGNATURE (16 bytes) ----
    (setq p (mb-put-u32-le img p +lc-code-signature+))
    (setq p (mb-put-u32-le img p 16))
    (setq p (mb-put-u32-le img p cs-off))
    (setq p (mb-put-u32-le img p cs-size))
    ;; ---- Copy __TEXT,__text ----
    (mb-put-bytes img text-off text-bytes)
    ;; ---- Populate __DATA_CONST,__got chained bind pointers ----
    (let ((n (length imports)))
      (dotimes (i n)
        (let* ((next (if (and (< i (1- n)) (not (zerop (mod (* (1+ i) 8) +macho-page-size+)))) 2 0)) ; stride=4 bytes => +8 bytes = 2
               ;; bind=1 (bit 63), next (bits 51..62), ordinal=i (bits 0..23)
               (val (logior (ash 1 63) (ash next 51) i)))
          (mb-put-u64-le img (+ got-off (* i 8)) val))))
    ;; ---- Copy __DATA,__data ----
    (when (> (length data-bytes) 0)
      (mb-put-bytes img data-off data-bytes))
    ;; ---- Copy __LINKEDIT fixups ----
    (mb-put-bytes img fixups-off fixups)
    ;; ---- Compute and embed SHA-256 ad-hoc LC_CODE_SIGNATURE ----
    (let ((cs (build-code-signature img cs-off text-seg-size ident)))
      (mb-put-bytes img cs-off cs))
    ;; ---- Write file ----
    (with-open-file (out path :direction :output :if-exists :supersede
                              :element-type '(unsigned-byte 8))
      (write-sequence img out))
    lay))
