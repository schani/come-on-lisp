;;;; Come On Lisp — Pure-Lisp ARM64 Runtime Trampolines
;;;; Replaces runtime/trampolines.S with 100% pure Common Lisp emitting native ARM64.

(in-package #:col-rt)

;;; ============================================================================
;;; col-enter-lisp-asm(th=x0, fn=x1) -> col_val in x0
;;; ============================================================================

(defun emit-pending-stack-error (buf ctx)
  (emit-ldr-imm buf 17 27 col-abi::+th-stack-state+)
  (emit-tbnz buf 17 0 (sys-get-fn-label ctx 'col-stack-exhausted)))

(defsysasm rt-set-underflow-trap (buf ctx)
  (declare (ignore ctx))
  (emit-ldp buf 9 10 0 +th-nil+)
  (emit-cmp-reg buf 1 9)
  (emit-mov-imm buf 11 #x800)
  (emit-csel buf 11 31 11 +cc-eq+)
  (emit-ldr-imm buf 12 0 col-abi::+th-underflow-trap+)
  (emit-str-imm buf 11 0 col-abi::+th-underflow-trap+)
  (emit-read-fpcr buf 13)
  (emit-and-imm buf 13 13 (lognot #x800))
  (emit-orr-reg buf 13 13 11)
  (emit-write-fpcr buf 13)
  (emit-cmp-imm buf 12 0)
  (emit-csel buf 0 9 10 +cc-eq+)
  (emit-ret buf))

(defsysasm col-enter-lisp-asm (buf ctx)
  ;; Save C callee-saved GP + FP registers (160 bytes)
  (emit-sub-imm buf 31 31 160)
  (emit-stp buf 19 20 31 0)
  (emit-stp buf 21 22 31 16)
  (emit-stp buf 23 24 31 32)
  (emit-stp buf 25 26 31 48)
  (emit-stp buf 27 28 31 64)
  (emit-stp buf 29 30 31 80)
  (emit-stp-d buf 8  9  31 96)
  (emit-stp-d buf 10 11 31 112)
  (emit-stp-d buf 12 13 31 128)
  (emit-stp-d buf 14 15 31 144)

  ;; The sentinel links nested Lisp entries and records their native root depth.
  (emit-sub-imm buf 31 31 64)
  (emit-stp buf 29 30 31 48)
  (emit-add-imm buf 29 31 48)
  (emit-ldr-imm buf 17 0 +th-c-root-ptr+)
  (emit-stur buf 17 29 -24)
  (emit-movz buf 16 0 0)
  (emit-movk buf 16 #xC01E 48)
  (emit-stur buf 16 29 -8)
  (emit-ldr-imm buf 17 0 +th-saved-fp+)
  (emit-stur buf 17 29 -16)

  (emit-ldr-imm buf 17 0 col-abi::+th-quiet-fp+)
  (emit-stur buf 17 29 -40)
  (emit-str-imm buf 31 0 col-abi::+th-quiet-fp+)
  (emit-read-fpcr buf 16)
  (emit-stur buf 16 29 -32)
  (let ((ready (asm-make-label buf)))
    (sys-emit-load-data-addr ctx 17 'g-fp-error-symbol)
    (emit-ldr-imm buf 17 17 0)
    (emit-cbz buf 17 ready)
    (emit-movz buf 17 #x9800 0) ; mask underflow, inexact and input denormal
    (emit-mov-reg buf 9 16)
    (emit-bic-reg buf 16 16 17)
    (emit-orr-imm buf 16 16 #x700) ; invalid, divide-by-zero, overflow
    (emit-ldr-imm buf 17 0 col-abi::+th-underflow-trap+)
    (emit-orr-reg buf 16 16 17)
    (emit-cmp-reg buf 16 9)
    (emit-b-cond buf +cc-eq+ ready)
    (emit-write-fpcr buf 16)
    (asm-bind-label buf ready))

  ;; Initialize Lisp runtime registers
  (emit-mov-reg buf 27 0)       ; thread
  (emit-ldr-imm buf 28 27 0)    ; alloc_ptr
  (emit-ldr-imm buf 25 27 8)    ; alloc_end
  (emit-ldr-imm buf 26 27 104)  ; nil_val

  ;; Initialize callee-saved regs
  (emit-mov-reg buf 19 26)
  (emit-mov-reg buf 20 26)
  (emit-mov-reg buf 21 26)
  (emit-mov-reg buf 22 26)
  (emit-movz buf 23 0 0)
  (emit-mov-reg buf 24 26)

  (emit-pending-stack-error buf ctx)
  ;; Call fn (x1) with 0 args
  (emit-mov-reg buf 7 1)
  (emit-movz buf 6 0 0)
  (emit-ldur buf 16 7 3)        ; fn->entry = *(fn - 5 + 8)
  (emit-blr buf 16)

  ;; Sync alloc pointers, mv_count, and restore outer saved_fp
  (emit-str-imm buf 28 27 0)
  (emit-str-imm buf 25 27 8)
  (emit-str-imm buf 6  27 72)
  (emit-ldur buf 17 29 -16)
  (emit-str-imm buf 17 27 +th-saved-fp+)

  (emit-ldur buf 17 29 -40)
  (emit-str-imm buf 17 27 col-abi::+th-quiet-fp+)
  (let ((restored (asm-make-label buf)))
    (emit-ldur buf 16 29 -32)
    (emit-read-fpcr buf 17)
    (emit-cmp-reg buf 16 17)
    (emit-b-cond buf +cc-eq+ restored)
    (emit-write-fpcr buf 16)
    (asm-bind-label buf restored))

  ;; Pop sentinel entry frame & restore C callee-saved regs
  (emit-add-imm buf 31 31 64)
  (emit-ldp buf 19 20 31 0)
  (emit-ldp buf 21 22 31 16)
  (emit-ldp buf 23 24 31 32)
  (emit-ldp buf 25 26 31 48)
  (emit-ldp buf 27 28 31 64)
  (emit-ldp buf 29 30 31 80)
  (emit-ldp-d buf 8  9  31 96)
  (emit-ldp-d buf 10 11 31 112)
  (emit-ldp-d buf 12 13 31 128)
  (emit-ldp-d buf 14 15 31 144)
  (emit-add-imm buf 31 31 160)
  (emit-ret buf))

;;; ============================================================================
;;; col-gc-alloc-trampoline
;;;   In:  x17 = (live_tagged_reg_mask << 32) | alloc_size
;;;   Out: x16 = newly allocated 16-byte aligned raw pointer
;;; ============================================================================

(defsysasm col-gc-alloc-trampoline (buf ctx)
  (emit-str-imm buf 28 27 0)
  (emit-str-imm buf 29 27 80)
  (emit-mov-sp buf 16 31)
  (emit-str-imm buf 16 27 88)

  ;; Save x0..x24, x30, d0..d31 (480 bytes)
  (emit-sub-imm buf 31 31 480)
  (emit-stp buf 0  1  31 0)
  (emit-stp buf 2  3  31 16)
  (emit-stp buf 4  5  31 32)
  (emit-stp buf 6  7  31 48)
  (emit-stp buf 8  9  31 64)
  (emit-stp buf 10 11 31 80)
  (emit-stp buf 12 13 31 96)
  (emit-stp buf 14 15 31 112)
  (emit-stp buf 31 31 31 128)
  (emit-stp buf 31 19 31 144)
  (emit-stp buf 20 21 31 160)
  (emit-stp buf 22 23 31 176)
  (emit-stp buf 24 31 31 192)
  (emit-str-imm buf 30 31 208)

  (loop for d from 0 to 30 by 2
        for off from 224 by 16 do
        (emit-stp-d buf d (1+ d) 31 off))

  ;; col-gc-alloc-slow(th, size, reg_save, reg_mask)
  (emit-mov-reg buf 0 27)
  (emit-ubfm buf 1 17 0 31)     ; zero-extended 32-bit size
  (emit-mov-sp buf 2 31)        ; reg_save[0..24]
  (emit-lsr-imm buf 3 17 32)    ; reg_mask
  (emit-bl buf (sys-get-fn-label ctx 'col-gc-alloc-slow))
  ;; Discard the uninitialized allocation if a native stack fault interrupted GC.
  (let ((ok (asm-make-label buf)))
    (emit-ldr-imm buf 17 27 col-abi::+th-stack-state+)
    (emit-tbz buf 17 0 ok)
    (emit-mov-reg buf 28 0)
    (emit-ldr-imm buf 25 27 +th-alloc-end+)
    (emit-b buf (sys-get-fn-label ctx 'col-stack-exhausted))
    (asm-bind-label buf ok))
  (emit-mov-reg buf 16 0)       ; return raw alloc ptr in x16

  ;; Reload updated alloc pointers
  (emit-ldr-imm buf 28 27 0)
  (emit-ldr-imm buf 25 27 8)

  ;; Restore FP regs
  (loop for d from 0 to 30 by 2
        for off from 224 by 16 do
        (emit-ldp-d buf d (1+ d) 31 off))

  ;; Restore GP regs (with GC-updated pointers)
  (emit-ldr-imm buf 30 31 208)
  (emit-ldr-imm buf 24 31 192)
  (emit-ldp buf 22 23 31 176)
  (emit-ldp buf 20 21 31 160)
  (emit-ldr-imm buf 19 31 152)
  (emit-ldp buf 14 15 31 112)
  (emit-ldp buf 12 13 31 96)
  (emit-ldp buf 10 11 31 80)
  (emit-ldp buf 8  9  31 64)
  (emit-ldp buf 6  7  31 48)
  (emit-ldp buf 4  5  31 32)
  (emit-ldp buf 2  3  31 16)
  (emit-ldp buf 0  1  31 0)
  (emit-add-imm buf 31 31 480)
  (emit-ret buf))

(defsysasm col-safepoint-trampoline (buf ctx)
  ;; x17 is the caller's tagged GP mask. Keep only roots below the frame
  ;; descriptor. The raw register bank and FP registers sit below the roots.
  (emit-sub-imm buf 31 31 16)
  (emit-stp buf 29 30 31 0)
  (emit-mov-sp buf 29 31)
  (emit-sub-imm buf 31 31 576)
  (emit-mov-imm buf 16 (logior (ash #xC01F 48) 21))
  (emit-stur buf 16 29 -8)
  (let ((done (asm-make-label buf)))
    (emit-tbz buf 17 31 done)
    (dotimes (r 4)
      (emit-cmp-imm buf 6 r)
      (emit-b-cond buf +cc-ls+ done)
      (emit-orr-imm buf 17 17 (ash 1 r)))
    (asm-bind-label buf done))
  (dotimes (r 16)
    (emit-str-imm buf r 31 (+ 256 (* 8 r)))
    (emit-tst-imm buf 17 (ash 1 r))
    (emit-csel buf 16 r 31 +cc-ne+)
    (emit-stur buf 16 29 (- -16 (* 8 r))))
  (loop for r in '(19 20 21 22 24) for off from -144 downto -176 by 8 do
    (emit-stur buf r 29 off)
    ;; A callback may itself collect before these registers are restored.
    (emit-mov-reg buf r 26))
  (emit-stp buf 23 17 31 384)
  (loop for d from 0 to 30 by 2 do
    (emit-stp-d buf d (1+ d) 31 (* 8 d)))

  ;; Keep a live MV overflow packet in the stack-argument area of a
  ;; second Lisp frame so callbacks can freely reuse the thread's buffer.
  (emit-mov-reg buf 23 29)
  (let ((done (asm-make-label buf)))
    (emit-tbz buf 17 31 done)
    (emit-subs-imm buf 2 6 4)
    (emit-b-cond buf +cc-le+ done)
    (emit-lsl-imm buf 2 2 3)                     ; bytes of overflow values
    (emit-add-imm buf 0 2 47)                    ; align16(32 + bytes)
    (emit-and-imm buf 0 0 (lognot 15))
    (emit-mov-sp buf 1 31)
    (emit-sub-reg buf 1 1 0)
    (emit-mov-sp buf 31 1)
    (emit-stp buf 29 30 31 16)
    (emit-add-imm buf 29 31 16)
    (emit-lsl-imm buf 0 2 13)                    ; n_stack_args << 16
    (emit-movk buf 0 #xC01F 48)
    (emit-stur buf 0 29 -8)
    (emit-add-imm buf 0 29 16)
    (emit-ldr-imm buf 1 27 +th-mv-buf+)
    (sys-emit-load-got ctx 16 "_memcpy")
    (emit-blr buf 16)
    (asm-bind-label buf done))

  (let ((poll (asm-make-label buf)) (resume (asm-make-label buf)))
    (asm-bind-label buf poll)
    (emit-str-imm buf 29 27 +th-saved-fp+)
    (emit-str-imm buf 28 27 +th-alloc-ptr+)
    (emit-str-imm buf 25 27 +th-alloc-end+)
    (emit-mov-reg buf 0 27)
    (emit-bl buf (sys-get-fn-label ctx 'col-safepoint-slow))
    (emit-ldr-imm buf 28 27 +th-alloc-ptr+)
    (emit-ldr-imm buf 25 27 +th-alloc-end+)
    (emit-pending-stack-error buf ctx)
    (emit-cmp-reg buf 0 26)
    (emit-b-cond buf +cc-eq+ resume)
    (emit-mov-reg buf 7 0)
    (emit-mov-imm buf 6 0)
    (emit-ldur buf 16 7 3)
    (emit-blr buf 16)
    (emit-b buf poll)
    (asm-bind-label buf resume))

  (let ((done (asm-make-label buf)))
    (emit-cmp-reg buf 23 29)
    (emit-b-cond buf +cc-eq+ done)
    (emit-ldur buf 2 29 -8)
    (emit-ubfm buf 2 2 16 31)
    (emit-lsl-imm buf 2 2 3)
    (emit-add-imm buf 1 29 16)
    (emit-ldr-imm buf 0 27 +th-mv-buf+)
    (sys-emit-load-got ctx 16 "_memcpy")
    (emit-blr buf 16)
    (emit-mov-reg buf 29 23)
    (emit-sub-imm buf 31 29 576)
    (asm-bind-label buf done))
  (loop for d from 0 to 30 by 2 do
    (emit-ldp-d buf d (1+ d) 31 (* 8 d)))
  (emit-ldp buf 23 17 31 384)
  (let ((done (asm-make-label buf)))
    (emit-tbz buf 17 31 done)
    (emit-ldr-imm buf 16 31 (+ 256 (* 8 6)))
    (emit-str-imm buf 16 27 +th-mv-count+)
    (asm-bind-label buf done))
  (dotimes (r 16)
    (emit-ldr-imm buf r 31 (+ 256 (* 8 r)))
    (emit-ldur buf 16 29 (- -16 (* 8 r)))
    (emit-tst-imm buf 17 (ash 1 r))
    (emit-csel buf r 16 r +cc-ne+))
  (loop for r in '(19 20 21 22 24) for off from -144 downto -176 by 8 do
    (emit-ldur buf r 29 off))
  (emit-add-imm buf 31 31 576)
  (emit-ldp buf 29 30 31 0)
  (emit-add-imm buf 31 31 16)
  (emit-str-imm buf 29 27 +th-saved-fp+)
  (emit-ret buf))

;;; ============================================================================
;;; col-call-c-trampoline
;;;   In:  x16 = runtime fn address, x0..x5 / d0..d7 = args
;;;   Out: x0 / d0 = return value, x6 = 1
;;; ============================================================================

(defsysasm col-call-c-trampoline (buf ctx)
  (emit-sub-imm buf 31 31 64)
  (emit-stp buf 29 30 31 48)
  (emit-add-imm buf 29 31 48)
  (emit-movz buf 17 5 0)
  (emit-movk buf 17 #xC01F 48)
  (emit-stp buf 24 17 29 -16)
  (emit-stp buf 20 19 29 -32)
  (emit-stp buf 22 21 29 -48)

  (emit-str-imm buf 29 27 80)
  (emit-stp buf 28 25 27 0)

  (emit-quiet-fp buf (lambda () (emit-blr buf 16)))

  (emit-ldp buf 28 25 27 0)
  (emit-pending-stack-error buf ctx)
  (emit-ldp buf 19 24 29 -24)
  (emit-ldp buf 21 20 29 -40)
  (emit-ldur buf 22 29 -48)
  (emit-movz buf 6 1 0)
  (emit-ldp buf 29 30 31 48)
  (emit-add-imm buf 31 31 64)
  (emit-ret buf))

;;; ============================================================================
;;; col-throw-trampoline
;;;   In: x0..x3 = mv 0..3, x6 = nvals, x7 = tag, x8 = unwind kind
;;; ============================================================================

(defsysasm col-throw-trampoline (buf ctx)
  (let ((l-loop       (asm-make-label buf))
        (l-chk-match  (asm-make-label buf))
        (l-uwp-fast   (asm-make-label buf))
        (l-uwp-mv     (asm-make-label buf))
        (l-uwp-mv-sv  (asm-make-label buf))
        (l-uwp-mv-rs  (asm-make-label buf))
        (l-uwp-lp     (asm-make-label buf))
        (l-uwp-scan   (asm-make-label buf))
        (l-uwp-bind   (asm-make-label buf))
        (l-uwp-bskip  (asm-make-label buf))
        (l-uwp-call   (asm-make-label buf))
        (l-uwp-found  (asm-make-label buf))
        (l-uwp-fbind  (asm-make-label buf))
        (l-uwp-fbskip (asm-make-label buf))
        (l-uwp-done   (asm-make-label buf))
        (l-bind-lp    (asm-make-label buf))
        (l-bind-skip  (asm-make-label buf))
        (l-restore    (asm-make-label buf))
        (l-slow       (asm-make-label buf)))
    (emit-ldr-imm buf 9 27 col-abi::+th-stack-state+)
    (emit-cbnz buf 9 l-slow)
    ;; Fast path: scan unwind stack in registers (x16 = cur entry, x9 = unwind_base, x15 = has_uwp)
    ;; x0..x3 = mv0..3, x6 = nvals, x7 = tag, x8 = kind (all untouched during scan!)
    (emit-ldr-imm buf 16 27 +th-unwind-ptr+)
    (emit-ldr-imm buf 9  27 +th-unwind-base+)
    (emit-mov-imm buf 15 0)
    (asm-bind-label buf l-loop)
    (emit-sub-imm buf 16 16 +unwind-entry-size+)
    (emit-cmp-reg buf 16 9)
    (emit-b-cond buf +cc-lo+ l-slow)
    (emit-ldp buf 10 11 16 0)       ; x10 = kind, x11 = tag
    (emit-cmp-imm buf 10 +unwind-protect+)
    (emit-b-cond buf +cc-ne+ l-chk-match)
    (emit-mov-imm buf 15 1)
    (emit-b buf l-loop)
    (asm-bind-label buf l-chk-match)
    (emit-cmp-reg buf 10 8)
    (emit-b-cond buf +cc-ne+ l-loop)
    (emit-cmp-reg buf 11 7)
    (emit-b-cond buf +cc-ne+ l-loop)

    ;; Target found in x16! If intervening unwind-protects exist, run them directly in Lisp state!
    (emit-cbnz buf 15 l-uwp-fast)

    ;; Matched target in x16 with ZERO intervening unwind-protects!
    ;; Keep persistent +unwind-tagbody+ entries on the unwind stack so escaping GO
    ;; does not have to re-push the 96-byte entry on every jump.
    (emit-add-imm buf 10 16 +unwind-entry-size+)
    (emit-cmp-imm buf 8 +unwind-tagbody+)
    (emit-csel buf 10 10 16 +cc-eq+)
    (emit-str-imm buf 10 27 +th-unwind-ptr+)
    (emit-ldr-imm buf 10 16 +ue-bind-sp+)
    (emit-ldr-imm buf 11 27 +th-bind-ptr+)
    (emit-cmp-reg buf 11 10)
    (emit-b-cond buf +cc-ls+ l-restore)
    (asm-bind-label buf l-bind-lp)
    (emit-sub-imm buf 11 11 16)
    (emit-ldp buf 12 13 11 0)       ; x12 = sym, x13 = old_val
    (emit-and-imm buf 14 12 15)
    (emit-cmp-imm buf 14 +tag-symbol+)
    (emit-b-cond buf +cc-ne+ l-bind-skip)
    (emit-stur buf 13 12 1)         ; (sym - 7) + 8 = sym + 1
    (asm-bind-label buf l-bind-skip)
    (emit-cmp-reg buf 11 10)
    (emit-b-cond buf +cc-hi+ l-bind-lp)
    (emit-str-imm buf 11 27 +th-bind-ptr+)

    (asm-bind-label buf l-restore)
    ;; Restore th->c_root_ptr from the target's enclosing entry sentinel when any
    ;; C/runtime frame pushed C roots (e.g. col-unwind-to before a cleanup rethrow).
    (let ((l-croot-ok (asm-make-label buf))
          (l-croot-walk (asm-make-label buf))
          (l-croot-found (asm-make-label buf)))
      (emit-ldp buf 9 10 27 +th-c-root-base+)
      (emit-cmp-reg buf 9 10)
      (emit-b-cond buf +cc-eq+ l-croot-ok)
      (emit-ldr-imm buf 9 16 +ue-fp+)
      (emit-movz buf 11 #xC01E 0)
      (asm-bind-label buf l-croot-walk)
      (emit-cbz buf 9 l-croot-ok)
      (emit-ldur buf 10 9 -8)
      (emit-lsr-imm buf 10 10 48)
      (emit-cmp-reg buf 10 11)
      (emit-b-cond buf +cc-eq+ l-croot-found)
      (emit-ldr-imm buf 9 9 0)
      (emit-b buf l-croot-walk)
      (asm-bind-label buf l-croot-found)
      (emit-ldur buf 10 9 -24)
      (emit-str-imm buf 10 27 +th-c-root-ptr+)
      (asm-bind-label buf l-croot-ok))
    (emit-ldp buf 29 17 16 +ue-fp+)
    (emit-mov-sp  buf 31 17)
    (emit-str-imm buf 29 27 +th-saved-fp+)
    (emit-ldp buf 19 20 16 +ue-x19+)
    (emit-ldp buf 21 22 16 +ue-x21+)
    (emit-ldp buf 23 24 16 +ue-x23+)
    (emit-ldr-imm buf 17 16 +ue-pc+)
    (emit-br buf 17)

    ;; Direct Lisp-register unwind-protect fast path (0..64 values, avoids col-enter-lisp-asm!):
    ;; Pushes a GC-valid Lisp frame holding all thrown values as tagged GC roots and
    ;; stores (nvals, found) untagged at [sp+0], [sp+8] strictly below the tagged area.
    (asm-bind-label buf l-uwp-fast)
    (emit-cmp-imm buf 6 64)
    (emit-b-cond buf +cc-hi+ l-slow)
    (emit-ldr-imm buf 9 27 col-abi::+th-stack-limit+)
    (emit-add-imm buf 9 9 1 1)      ; + 4096 safety margin
    (emit-mov-sp buf 10 31)
    (emit-cmp-reg buf 10 9)
    (emit-b-cond buf +cc-lo+ l-slow)
    (emit-cmp-imm buf 6 4)
    (emit-b-cond buf +cc-hi+ l-uwp-mv)
    ;; 0..4 values: fixed 80B frame (n_tagged = 4 at [fp-16]..[fp-40], [sp+0]=nvals, [sp+8]=found)
    (emit-cmp-imm buf 6 1) (emit-csel buf 0 0 26 +cc-hs+)
    (emit-cmp-imm buf 6 2) (emit-csel buf 1 1 26 +cc-hs+)
    (emit-cmp-imm buf 6 3) (emit-csel buf 2 2 26 +cc-hs+)
    (emit-cmp-imm buf 6 4) (emit-csel buf 3 3 26 +cc-hs+)
    (emit-sub-imm buf 31 31 80)
    (emit-stp buf 29 30 31 64)
    (emit-add-imm buf 29 31 64)
    (emit-movz buf 10 4 0)          ; n_tagged = 4 ([fp-16]..[fp-40])
    (emit-movk buf 10 #xC01F 48)    ; +frame-magic-lisp+
    (emit-stur buf 10 29 -8)
    (emit-stp buf 1 0 29 -24)       ; [fp-16]=mv0, [fp-24]=mv1
    (emit-stp buf 3 2 29 -40)       ; [fp-32]=mv2, [fp-40]=mv3
    (emit-stp buf 6 16 31 0)        ; [sp+0]=nvals, [sp+8]=found (below tagged slots!)
    (emit-b buf l-uwp-lp)

    ;; 5..64 values: variable-size GC-valid frame holding mv0..mv_{nvals-1} at [fp-16]..[fp-8*(nvals+1)]
    (asm-bind-label buf l-uwp-mv)
    (emit-lsl-imm buf 10 6 3)       ; x10 = nvals * 8
    (emit-add-imm buf 10 10 39)     ; + 8 (desc) + 16 (nvals, found) + 15 (align16)
    (emit-lsr-imm buf 10 10 4)
    (emit-lsl-imm buf 10 10 4)      ; x10 = below_fp (16-byte aligned)
    (emit-add-imm buf 11 10 16)     ; x11 = total frame bytes (below_fp + 16)
    (emit-mov-sp buf 12 31)
    (emit-sub-reg buf 12 12 11)
    (emit-mov-sp buf 31 12)         ; sp = old_sp - frame_bytes
    (emit-add-reg buf 12 12 10)     ; x12 = new_fp = sp + below_fp
    (emit-stp buf 29 30 12 0)       ; [new_fp+0]=prev_fp, [new_fp+8]=lr
    (emit-mov-reg buf 29 12)        ; fp = new_fp
    (emit-mov-reg buf 10 6)         ; n_tagged = nvals
    (emit-movk buf 10 #xC01F 48)    ; +frame-magic-lisp+
    (emit-stur buf 10 29 -8)
    (emit-stp buf 1 0 29 -24)       ; [fp-16]=mv0, [fp-24]=mv1
    (emit-stp buf 3 2 29 -40)       ; [fp-32]=mv2, [fp-40]=mv3
    (emit-ldr-imm buf 10 27 +th-mv-buf+)
    (emit-lsl-imm buf 11 6 3)
    (emit-sub-reg buf 11 29 11)
    (emit-sub-imm buf 11 11 8)      ; dst = fp - 8*(nvals+1), ascending to fp - 48
    (emit-sub-imm buf 12 6 4)       ; count = nvals - 4 (>= 1)
    (let ((l-sv-2 (asm-make-label buf))
          (l-sv-1 (asm-make-label buf))
          (l-sv-end (asm-make-label buf)))
      (emit-subs-imm buf 12 12 4)
      (emit-b-cond buf +cc-lt+ l-sv-2)
      (asm-bind-label buf l-uwp-mv-sv)
      (emit-ldp buf 13 14 10 0)
      (emit-ldp buf 15 17 10 16)
      (emit-add-imm buf 10 10 32)
      (emit-stp buf 13 14 11 0)
      (emit-stp buf 15 17 11 16)
      (emit-add-imm buf 11 11 32)
      (emit-subs-imm buf 12 12 4)
      (emit-b-cond buf +cc-ge+ l-uwp-mv-sv)
      (asm-bind-label buf l-sv-2)
      (emit-adds-imm buf 12 12 4)
      (emit-cbz buf 12 l-sv-end)
      (emit-cmp-imm buf 12 2)
      (emit-b-cond buf +cc-lt+ l-sv-1)
      (emit-ldp-post buf 13 14 10 16)
      (emit-stp-post buf 13 14 11 16)
      (emit-sub-imm buf 12 12 2)
      (emit-cbz buf 12 l-sv-end)
      (asm-bind-label buf l-sv-1)
      (emit-ldr-imm buf 13 10 0)
      (emit-str-imm buf 13 11 0)
      (asm-bind-label buf l-sv-end))
    (emit-str-imm buf 31 27 +th-mv-count+) ; clear mv-count (xzr=31 in str!)
    (emit-stp buf 6 16 31 0)        ; [sp+0]=nvals, [sp+8]=found

    (asm-bind-label buf l-uwp-lp)
    (emit-ldr-imm buf 16 27 +th-unwind-ptr+)
    (emit-ldr-imm buf 9 31 8)       ; x9 = found ([sp+8])
    (asm-bind-label buf l-uwp-scan)
    (emit-cmp-reg buf 16 9)
    (emit-b-cond buf +cc-ls+ l-uwp-done)
    (emit-sub-imm buf 16 16 +unwind-entry-size+)
    (emit-cmp-reg buf 16 9)
    (emit-b-cond buf +cc-eq+ l-uwp-found)
    (emit-ldr-imm buf 10 16 +ue-kind+)
    (emit-cmp-imm buf 10 +unwind-protect+)
    (emit-b-cond buf +cc-ne+ l-uwp-scan)
    ;; Pop this unwind-protect entry and restore special bindings down to its bind_sp
    (emit-str-imm buf 16 27 +th-unwind-ptr+)
    (emit-ldr-imm buf 10 16 +ue-bind-sp+)
    (emit-ldr-imm buf 11 27 +th-bind-ptr+)
    (emit-cmp-reg buf 11 10)
    (emit-b-cond buf +cc-ls+ l-uwp-call)
    (asm-bind-label buf l-uwp-bind)
    (emit-sub-imm buf 11 11 16)
    (emit-ldp buf 12 13 11 0)
    (emit-and-imm buf 14 12 15)
    (emit-cmp-imm buf 14 +tag-symbol+)
    (emit-b-cond buf +cc-ne+ l-uwp-bskip)
    (emit-stur buf 13 12 1)
    (asm-bind-label buf l-uwp-bskip)
    (emit-cmp-reg buf 11 10)
    (emit-b-cond buf +cc-hi+ l-uwp-bind)
    (emit-str-imm buf 11 27 +th-bind-ptr+)
    (asm-bind-label buf l-uwp-call)
    (emit-ldr-imm buf 7 16 +ue-tag+) ; cleanup closure (+tag-func+)
    (emit-mov-imm buf 6 0)           ; 0 arguments
    (emit-ldur buf 16 7 3)           ; entry pc
    (emit-blr buf 16)
    (emit-b buf l-uwp-lp)

    (asm-bind-label buf l-uwp-found)
    (emit-ldr-imm buf 10 16 +ue-kind+)
    (emit-add-imm buf 11 16 +unwind-entry-size+)
    (emit-cmp-imm buf 10 +unwind-tagbody+)
    (emit-csel buf 10 11 16 +cc-eq+)
    (emit-str-imm buf 10 27 +th-unwind-ptr+)
    (emit-ldr-imm buf 10 16 +ue-bind-sp+)
    (emit-ldr-imm buf 11 27 +th-bind-ptr+)
    (emit-cmp-reg buf 11 10)
    (emit-b-cond buf +cc-ls+ l-uwp-done)
    (asm-bind-label buf l-uwp-fbind)
    (emit-sub-imm buf 11 11 16)
    (emit-ldp buf 12 13 11 0)
    (emit-and-imm buf 14 12 15)
    (emit-cmp-imm buf 14 +tag-symbol+)
    (emit-b-cond buf +cc-ne+ l-uwp-fbskip)
    (emit-stur buf 13 12 1)
    (asm-bind-label buf l-uwp-fbskip)
    (emit-cmp-reg buf 11 10)
    (emit-b-cond buf +cc-hi+ l-uwp-fbind)
    (emit-str-imm buf 11 27 +th-bind-ptr+)

    (asm-bind-label buf l-uwp-done)
    (emit-ldp buf 1 0 29 -24)
    (emit-ldp buf 3 2 29 -40)
    (emit-ldp buf 6 16 31 0)        ; x6 = nvals, x16 = found
    (emit-cmp-imm buf 6 4)
    (emit-b-cond buf +cc-ls+ l-restore)
    (emit-ldr-imm buf 10 27 +th-mv-buf+)
    (emit-lsl-imm buf 11 6 3)
    (emit-sub-reg buf 11 29 11)
    (emit-sub-imm buf 11 11 8)      ; src = fp - 8*(nvals+1), ascending to fp - 48
    (emit-sub-imm buf 12 6 4)       ; count = nvals - 4 (>= 1)
    (let ((l-rs-2 (asm-make-label buf))
          (l-rs-1 (asm-make-label buf))
          (l-rs-end (asm-make-label buf)))
      (emit-subs-imm buf 12 12 4)
      (emit-b-cond buf +cc-lt+ l-rs-2)
      (asm-bind-label buf l-uwp-mv-rs)
      (emit-ldp buf 13 14 11 0)
      (emit-ldp buf 15 17 11 16)
      (emit-add-imm buf 11 11 32)
      (emit-stp buf 13 14 10 0)
      (emit-stp buf 15 17 10 16)
      (emit-add-imm buf 10 10 32)
      (emit-subs-imm buf 12 12 4)
      (emit-b-cond buf +cc-ge+ l-uwp-mv-rs)
      (asm-bind-label buf l-rs-2)
      (emit-adds-imm buf 12 12 4)
      (emit-cbz buf 12 l-rs-end)
      (emit-cmp-imm buf 12 2)
      (emit-b-cond buf +cc-lt+ l-rs-1)
      (emit-ldp-post buf 13 14 11 16)
      (emit-stp-post buf 13 14 10 16)
      (emit-sub-imm buf 12 12 2)
      (emit-cbz buf 12 l-rs-end)
      (asm-bind-label buf l-rs-1)
      (emit-ldr-imm buf 13 11 0)
      (emit-str-imm buf 13 10 0)
      (asm-bind-label buf l-rs-end))
    (emit-str-imm buf 6 27 +th-mv-count+)
    (emit-b buf l-restore)

    ;; Slow path: intervening unwind-protect or missing target
    (asm-bind-label buf l-slow)
    ;; Keep native unwind bookkeeping and cleanup entry atomic with respect to
    ;; stack exhaustion. Check before consuming any unwind entries.
    (let ((ready (asm-make-label buf)))
      (emit-ldr-imm buf 9 27 col-abi::+th-stack-state+)
      (emit-tbnz buf 9 1 ready)
      (emit-ldr-imm buf 9 27 col-abi::+th-stack-limit+)
      (emit-add-imm buf 9 9 1 1)
      (emit-mov-sp buf 10 31)
      (emit-cmp-reg buf 10 9)
      (emit-b-cond buf +cc-lo+ (sys-get-fn-label ctx 'col-stack-exhausted))
      (asm-bind-label buf ready))
    (let ((l-found (asm-make-label buf)))
      (emit-sub-imm buf 31 31 64)
      (emit-stp buf 0 1 31 0)
      (emit-stp buf 2 3 31 16)
      (emit-stp buf 6 30 31 32)
      (emit-stp buf 7 8 31 48)

      (emit-str-imm buf 29 27 80)
      (emit-str-imm buf 28 27 0)
      (emit-str-imm buf 25 27 8)

      ;; col-unwind-to(th, kind, tag, mv03_ptr, nvals)
      (emit-mov-reg buf 0 27)
      (emit-mov-reg buf 1 8)
      (emit-mov-reg buf 2 7)
      (emit-mov-sp  buf 3 31)
      (emit-mov-reg buf 4 6)
      (emit-bl buf (sys-get-fn-label ctx 'col-unwind-to))
      (emit-cbnz buf 0 l-found)
      ;; Missing unwind target: restore Lisp regs and return x0=kind, x1=tag to caller!
      (emit-ldr-imm buf 28 27 0)
      (emit-ldr-imm buf 25 27 8)
      (emit-ldr-imm buf 30 31 40)
      (emit-ldp buf 1 0 31 48)
      (emit-add-imm buf 31 31 64)
      (emit-ret buf)

      (asm-bind-label buf l-found)
      (emit-mov-reg buf 16 0)

      ;; Reload return values before switching sp
      (emit-ldp buf 0 1 31 0)
      (emit-ldp buf 2 3 31 16)
      (emit-ldr-imm buf 6 27 72)

      ;; Restore frame & callee-saved regs
      (emit-ldr-imm buf 28 27 0)
      (emit-ldr-imm buf 25 27 8)
      (emit-b buf l-restore))))

;;; ============================================================================
;;; col-apply-trampoline
;;;   In: x0 = fn (TAG_FUNC), x1 = simple-vector of args (TAG_OTHER)
;;; ============================================================================

(defsysasm col-apply-trampoline (buf ctx)
  (let ((l-regs  (asm-make-label buf))
        (l-loop  (asm-make-label buf))
        (l-call  (asm-make-label buf))
        (overflow (asm-make-label buf)))
    (emit-sub-imm buf 31 31 32)
    (emit-stp buf 29 30 31 16)
    (emit-add-imm buf 29 31 16)
    (emit-movz buf 16 1 0)
    (emit-movk buf 16 #xC01F 48)
    (emit-stur buf 16 29 -8)
    (emit-stur buf 24 29 -16)

    (emit-mov-reg buf 7 0)
    (emit-and-imm buf 9 1 #xFFFFFFFFFFFFFFF0)
    (emit-ldr-imm buf 6 9 0)
    (emit-lsr-imm buf 6 6 12)
    (emit-add-imm buf 9 9 8)

    ;; If nargs > 6, allocate stack space for extra args (16-byte aligned)
    (emit-cmp-imm buf 6 6)
    (emit-b-cond buf +cc-ls+ l-regs)
    (emit-sub-imm buf 10 6 6)
    (emit-add-imm buf 11 10 1)
    (emit-and-imm buf 11 11 #xFFFFFFFFFFFFFFFE)
    (emit-lsl-imm buf 11 11 3)
    (emit-mov-sp  buf 16 31)
    (emit-sub-reg buf 16 16 11)
    (emit-ldr-imm buf 17 27 col-abi::+th-stack-limit+)
    (emit-cmp-reg buf 16 17)
    (emit-b-cond buf +cc-lo+ overflow)
    (emit-mov-sp  buf 31 16)
    ;; Copy extra args (count in x10 >= 1) from [x9 + 48..] to [x16 + 0..] using ldp/stp pairs!
    (emit-add-imm buf 12 9 48)
    (let ((l-odd (asm-make-label buf))
          (l-six (asm-make-label buf)))
      (emit-subs-imm buf 10 10 2)
      (emit-b-cond buf +cc-lt+ l-odd)
      (asm-bind-label buf l-loop)
      (emit-ldp-post buf 13 14 12 16)
      (emit-stp-post buf 13 14 16 16)
      (emit-subs-imm buf 10 10 2)
      (emit-b-cond buf +cc-ge+ l-loop)
      (asm-bind-label buf l-odd)
      (emit-adds-imm buf 10 10 2)
      (emit-cbz buf 10 l-six)
      (emit-ldr-imm buf 13 12 0)
      (emit-str-imm buf 13 16 0)
      ;; nargs > 6 => load all 6 register args unconditionally with 3 ldp instructions!
      (asm-bind-label buf l-six)
      (emit-ldp buf 0 1 9 0)
      (emit-ldp buf 2 3 9 16)
      (emit-ldp buf 4 5 9 32)
      (emit-b buf l-call))

    (asm-bind-label buf l-regs)
    (emit-cmp-imm buf 6 0) (emit-b-cond buf +cc-eq+ l-call)
    (emit-ldr-imm buf 0 9 0)
    (emit-cmp-imm buf 6 1) (emit-b-cond buf +cc-eq+ l-call)
    (emit-ldr-imm buf 1 9 8)
    (emit-cmp-imm buf 6 2) (emit-b-cond buf +cc-eq+ l-call)
    (emit-ldr-imm buf 2 9 16)
    (emit-cmp-imm buf 6 3) (emit-b-cond buf +cc-eq+ l-call)
    (emit-ldr-imm buf 3 9 24)
    (emit-cmp-imm buf 6 4) (emit-b-cond buf +cc-eq+ l-call)
    (emit-ldr-imm buf 4 9 32)
    (emit-cmp-imm buf 6 5) (emit-b-cond buf +cc-eq+ l-call)
    (emit-ldr-imm buf 5 9 40)

    (asm-bind-label buf l-call)
    (emit-pending-stack-error buf ctx)
    (emit-ldur buf 16 7 3)
    (emit-blr buf 16)

    (emit-sub-imm buf 31 29 16)
    (emit-ldur buf 24 29 -16)
    (emit-ldp buf 29 30 31 16)
    (emit-add-imm buf 31 31 32)
    (emit-ret buf)

    (asm-bind-label buf overflow)
    (sys-emit-load-data-addr ctx 16 'g-stack-error-symbol)
    (emit-ldr-imm buf 16 16 0)
    (let ((ready (asm-make-label buf)))
      (emit-cbnz buf 16 ready)
      ;; Standalone cores can omit the Lisp condition system.
      (emit-movz buf 0 1 0)
      (sys-emit-load-got ctx 16 "_exit")
      (emit-blr buf 16)
      (asm-bind-label buf ready))
    (emit-ldur buf 7 16 9)
    (emit-movz buf 6 0 0)
    (emit-b buf l-call)))

(defsysasm col-stack-exhausted (buf ctx)
  (emit-ldr-imm buf 16 27 col-abi::+th-stack-guard+)
  ;; Enter below the guard. A nonlocal exit restores the original stack.
  (emit-mov-sp buf 31 16)
  (emit-stp buf 28 25 27 +th-alloc-ptr+)
  (emit-mov-reg buf 0 27)
  (emit-b buf (sys-get-fn-label ctx 'signal-stack-exhausted)))

;;; ============================================================================
;;; col-ffi-call-asm(fn=x0, gp=x1, fp=x2, stack=x3, nstack=x4, ret=x5, th=x6)
;;;   Universal AAPCS64 + Darwin varargs foreign function call trampoline.
;;;   Stores return x0 -> ret[0], return d0 -> ret[1].
;;; ============================================================================

(defsysasm col-ffi-call-asm (buf ctx)
  (let ((l-regs (asm-make-label buf))
        (l-loop (asm-make-label buf))
        (locked (asm-make-label buf)) (done (asm-make-label buf))
        (overflow (asm-make-label buf)))
    (emit-sub-imm buf 31 31 64)
    (emit-stp buf 19 20 31 0)
    (emit-stp buf 21 22 31 16)
    (emit-stp buf 23 24 31 32)
    (emit-stp buf 29 30 31 48)
    (emit-add-imm buf 29 31 48)

    (emit-mov-reg buf 20 0)  ; fn-ptr
    (emit-mov-reg buf 19 5)  ; ret-buf
    (emit-mov-reg buf 21 1)  ; gp-buf
    (emit-mov-reg buf 22 2)  ; fp-buf
    (emit-mov-reg buf 11 3)  ; stack-buf
    (emit-mov-reg buf 23 6)  ; thread
    (emit-mov-reg buf 12 4)  ; nstack

    ;; Push stack / Darwin-varargs words (16-byte aligned)
    (emit-cbz buf 12 l-regs)
    (emit-add-imm buf 13 12 1)
    (emit-and-imm buf 13 13 #xFFFFFFFFFFFFFFFE)
    (emit-lsl-imm buf 13 13 3)
    (emit-mov-sp  buf 16 31)
    (emit-sub-reg buf 16 16 13)
    (emit-ldr-imm buf 15 23 col-abi::+th-stack-limit+)
    (emit-cmp-reg buf 16 15)
    (emit-b-cond buf +cc-lo+ overflow)
    (emit-mov-sp  buf 31 16)
    (emit-movz    buf 14 0 0)

    (asm-bind-label buf l-loop)
    (emit-ldr-reg-lsl3 buf 15 11 14)
    (emit-str-reg-lsl3 buf 15 16 14)
    (emit-add-imm buf 14 14 1)
    (emit-cmp-reg buf 14 12)
    (emit-b-cond  buf +cc-lt+ l-loop)

    ;; Load FP regs d0..d7 and GP regs x0..x7
    (asm-bind-label buf l-regs)
    ;; All arguments are now on the native stack and can survive a moving GC.
    (sys-emit-load-data-addr ctx 24 'g-num-threads)
    (emit-ldr-imm buf 24 24 0)
    (emit-cmp-imm buf 24 1)
    (emit-b-cond buf +cc-ls+ locked)
    (emit-mov-reg buf 0 23)
    (emit-bl buf (sys-get-fn-label ctx 'col-gil-release))
    (asm-bind-label buf locked)
    (dotimes (i 8)
      (emit-ldr-d-imm buf i 22 (* i 8)))
    (dotimes (i 8)
      (emit-ldr-imm buf i 21 (* i 8)))

    ;; Foreign code can inspect or change the FP environment.
    (emit-ldr-imm buf 22 23 col-abi::+th-quiet-fp+)
    (emit-movz buf 17 2 0) ; arbitrary foreign code owns its exception disposition
    (emit-str-imm buf 17 23 col-abi::+th-quiet-fp+)
    (emit-read-fpcr buf 21)
    (emit-movz buf 17 #x9f00 0)
    (emit-bic-reg buf 17 21 17)
    (emit-write-fpcr buf 17)
    (emit-blr buf 20)
    (emit-write-fpcr buf 21)
    (emit-str-imm buf 22 23 col-abi::+th-quiet-fp+)

    ;; Save integer/pointer return (x0) and FP/HFA returns (d0..d3)
    (emit-str-imm   buf 0 19 0)
    (emit-str-d-imm buf 0 19 8)
    (emit-str-d-imm buf 1 19 16)
    (emit-str-d-imm buf 2 19 24)
    (emit-str-d-imm buf 3 19 32)

    (emit-cmp-imm buf 24 1)
    (emit-b-cond buf +cc-ls+ done)
    (emit-mov-reg buf 0 23)
    (emit-bl buf (sys-get-fn-label ctx 'col-gil-acquire))
    (asm-bind-label buf done)
    ;; Restore stack and return
    (emit-sub-imm buf 31 29 48)
    (emit-ldp buf 19 20 31 0)
    (emit-ldp buf 21 22 31 16)
    (emit-ldp buf 23 24 31 32)
    (emit-ldp buf 29 30 31 48)
    (emit-add-imm buf 31 31 64)
    (emit-ret buf)
    (asm-bind-label buf overflow)
    (emit-mov-reg buf 0 23)
    (emit-b buf (sys-get-fn-label ctx 'signal-stack-exhausted))))

;;; ============================================================================
;;; col-ffi-callback-trampoline (entered with x16 = callback id)
;;; ============================================================================

(defsysasm col-ffi-callback-trampoline (buf ctx)
  (emit-sub-imm buf 31 31 160)
  (emit-stp buf 0 1 31 0)
  (emit-stp buf 2 3 31 16)
  (emit-stp buf 4 5 31 32)
  (emit-stp buf 6 7 31 48)
  (emit-stp-d buf 0 1 31 64)
  (emit-stp-d buf 2 3 31 80)
  (emit-stp-d buf 4 5 31 96)
  (emit-stp-d buf 6 7 31 112)
  (emit-stp buf 29 30 31 144)
  (emit-add-imm buf 29 31 144)

  ;; col-ffi-dispatch-callback(id, gp-ptr, fp-ptr, ret-ptr)
  (emit-mov-reg buf 0 16)
  (emit-mov-sp  buf 1 31)
  (emit-add-imm buf 2 1 64)
  (emit-add-imm buf 3 1 128)
  (emit-bl buf (sys-get-fn-label ctx 'col-ffi-dispatch-callback))

  (emit-ldr-imm   buf 0 31 128)
  (emit-ldr-d-imm buf 0 31 136)
  (emit-ldp buf 29 30 31 144)
  (emit-add-imm buf 31 31 160)
  (emit-ret buf))

;;; ============================================================================
;;; col-sigusr1-handler (no-op signal handler to interrupt blocking syscalls)
;;; ============================================================================

(defsysasm col-sigusr1-handler (buf ctx)
  (declare (ignore ctx))
  (emit-ret buf))
