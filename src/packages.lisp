;;;; Come On Lisp — Compiler & Architecture Package Definitions
;;;; Portable ANSI Common Lisp (runs under SBCL for cross-compilation AND natively under COL!)

(defpackage #:col
  (:use #:cl))

(defpackage #:col-mop
  (:nicknames #:mop)
  (:use #:cl))

(defpackage #:col-gray
  (:nicknames #:gray)
  (:use #:cl))

(defpackage #:col-abi
  (:use #:cl)
  (:export
   ;; Low 4-bit tags
   #:+tag-mask+ #:+fixnum-mask+ #:+tag-fixnum+ #:+tag-immed+
   #:+tag-cons+ #:+tag-func+ #:+tag-symbol+ #:+tag-instance+
   #:+tag-other+ #:+tag-header+ #:+tag-forward+
   ;; Immediate subtags
   #:+subtag-char+ #:+subtag-sfloat+ #:+subtag-unbound+ #:+subtag-eof+
   #:+subtag-unused+ #:+subtag-deleted+ #:+unbound+ #:+eof+
   ;; Widetags
   #:+wt-symbol+ #:+wt-func+ #:+wt-instance+ #:+wt-double-float+
   #:+wt-bignum+ #:+wt-ratio+ #:+wt-complex+ #:+wt-simple-vector+
   #:+wt-simple-base-string+ #:+wt-simple-string+ #:+wt-simple-bit-vector+
   #:+wt-vec-f64+ #:+wt-vec-f32+ #:+wt-vec-i64+ #:+wt-vec-u64+
   #:+wt-vec-i16+ #:+wt-vec-u16+ #:+wt-vec-u2+ #:+wt-vec-c128+ #:+wt-vec-c64+
   #:+wt-vec-i32+ #:+wt-vec-u32+ #:+wt-vec-i8+ #:+wt-vec-u8+
   #:+wt-array-header+ #:+wt-hash-table+ #:+wt-package+ #:+wt-stream+
   #:+wt-readtable+ #:+wt-pathname+ #:+wt-random-state+ #:+wt-code+
   #:+wt-cell+ #:+wt-sap+
   ;; Helpers
   #:make-hdr #:align16 #:box-fixnum #:box-char #:box-sfloat
   ;; Frame magic
   #:+frame-magic-lisp+ #:+frame-magic-entry+
   ;; Unwind kinds
   #:+unwind-catch+ #:+unwind-block+ #:+unwind-protect+ #:+unwind-tagbody+
   ;; Core magic
   #:+core-magic+
   ;; Object field byte offsets (relative to UNTAGGED pointer)
   #:+cons-car+ #:+cons-cdr+ #:+cons-size+
   #:+sym-value+ #:+sym-function+ #:+sym-name+ #:+sym-package+
   #:+sym-plist+ #:+sym-setf-fn+ #:+sym-flags+ #:+sym-size+
   #:+func-entry+ #:+func-code+ #:+func-name+ #:+func-env-base+
   #:+code-ptr+ #:+code-size+ #:+code-debug+ #:+code-consts-base+
   #:+inst-layout+ #:+inst-slots-base+
   #:+dfloat-val+ #:+dfloat-size+
   #:+ratio-num+ #:+ratio-den+ #:+ratio-size+
   #:+complex-real+ #:+complex-imag+ #:+complex-size+
   #:+vec-data-base+ #:+cell-val+ #:+cell-size+ #:+sap-ptr+ #:+sap-size+
   ;; Thread struct byte offsets (relative to x27)
   #:+th-alloc-ptr+ #:+th-alloc-end+
   #:+th-bind-base+ #:+th-bind-ptr+ #:+th-bind-end+
   #:+th-unwind-base+ #:+th-unwind-ptr+ #:+th-unwind-end+
   #:+th-mv-buf+ #:+th-mv-count+
   #:+th-saved-fp+ #:+th-saved-sp+ #:+th-rt-table+
   #:+th-nil+ #:+th-t+ #:+th-c-root-base+ #:+th-c-root-ptr+
   #:+th-alloc-bytes+ #:+th-gc-count+ #:+th-gc-time+
   #:+th-gc-tramp+ #:+th-call-c-tramp+ #:+th-throw-tramp+ #:+th-apply-tramp+
   #:+th-global-roots+
   #:+th-next+ #:+th-prev+ #:+th-pthread+ #:+th-entry-fn+
   #:+th-result+ #:+th-pending-intr+ #:+th-flags+
   ;; Unwind entry size & offsets
   #:+unwind-entry-size+
   #:+ue-kind+ #:+ue-tag+ #:+ue-fp+ #:+ue-sp+ #:+ue-bind-sp+ #:+ue-pc+
   #:+ue-x19+ #:+ue-x20+ #:+ue-x21+ #:+ue-x22+ #:+ue-x23+ #:+ue-x24+
   ;; ARM64 pinned registers
   #:+reg-nargs+ #:+reg-fn+ #:+reg-tmp0+ #:+reg-tmp1+
   #:+reg-cur-fn+ #:+reg-alloc-end+ #:+reg-nil+ #:+reg-thread+ #:+reg-alloc+
   #:+reg-fp+ #:+reg-lr+ #:+reg-sp+ #:+reg-xzr+
   #:+arg-regs+ #:+caller-saved-gp+ #:+callee-saved-tagged-gp+
   #:+callee-saved-unboxed-gp+ #:+caller-saved-fp+ #:+callee-saved-fp+
   #:+fp-tmp0+ #:+fp-tmp1+
   ;; Runtime table indices
   #:+rt-gc-collect+ #:+rt-alloc-vec+
   #:+rt-bignum-add+ #:+rt-bignum-sub+ #:+rt-bignum-mul+ #:+rt-bignum-trunc+ #:+rt-bignum-quot+
   #:+rt-bignum-cmp+ #:+rt-bignum-ash+ #:+rt-bignum-logand+ #:+rt-bignum-logior+
   #:+rt-bignum-logxor+ #:+rt-bignum-lognot+ #:+rt-bignum-to-double+
   #:+rt-bignum-from-double+ #:+rt-bignum-from-i64+
   #:+rt-math-sin+ #:+rt-math-cos+ #:+rt-math-tan+ #:+rt-math-asin+
   #:+rt-math-acos+ #:+rt-math-atan+ #:+rt-math-atan2+
   #:+rt-math-sinh+ #:+rt-math-cosh+ #:+rt-math-tanh+
   #:+rt-math-asinh+ #:+rt-math-acosh+ #:+rt-math-atanh+
   #:+rt-math-exp+ #:+rt-math-log+ #:+rt-math-pow+ #:+rt-math-sqrt+
   #:+rt-math-fmod+ #:+rt-math-floor+ #:+rt-math-ceil+ #:+rt-math-trunc+ #:+rt-math-rint+
   #:+rt-os-open+ #:+rt-os-close+ #:+rt-os-read+ #:+rt-os-write+
   #:+rt-os-lseek+ #:+rt-os-file-length+ #:+rt-os-stat+ #:+rt-os-unlink+
   #:+rt-os-rename+ #:+rt-os-mkdir+ #:+rt-os-getcwd+
   #:+rt-os-opendir+ #:+rt-os-readdir+ #:+rt-os-closedir+
   #:+rt-os-realpath+ #:+rt-os-probe-path+ #:+rt-os-getenv+
   #:+rt-os-real-time-ns+ #:+rt-os-run-time-ns+ #:+rt-os-unix-time+
   #:+rt-os-sleep-ns+ #:+rt-os-exit+ #:+rt-os-args+
   #:+rt-jit-alloc-code+ #:+rt-save-core+ #:+rt-print-debug+
   #:+rt-unwind-search+ #:+rt-memcpy-raw+ #:+rt-memset-raw+ #:+rt-error-trap+
   ;; Extended OS & Process spawning (67..80)
   #:+rt-os-setenv+ #:+rt-os-chdir+ #:+rt-os-rmdir+ #:+rt-os-chmod+
   #:+rt-os-getpid+ #:+rt-os-gethostname+ #:+rt-os-isatty+ #:+rt-os-poll+
   #:+rt-os-pipe+ #:+rt-os-spawn+ #:+rt-os-waitpid+ #:+rt-os-kill+
   #:+rt-os-lstat+ #:+rt-os-readlink+
   ;; Pure-Lisp ARM64 FFI (81..94)
   #:+rt-ffi-dlopen+ #:+rt-ffi-dlsym+ #:+rt-ffi-dlclose+ #:+rt-ffi-dlerror+
   #:+rt-ffi-malloc+ #:+rt-ffi-free+ #:+rt-ffi-make-sap+ #:+rt-ffi-sap-addr+
   #:+rt-ffi-mem-ref+ #:+rt-ffi-mem-set+ #:+rt-ffi-call+
   #:+rt-ffi-make-callback+ #:+rt-ffi-set-cb-handler+ #:+rt-os-errno+
   ;; Pthreads & Synchronization (95..108)
   #:+rt-thr-create+ #:+rt-thr-current+ #:+rt-thr-join+ #:+rt-thr-yield+
   #:+rt-thr-interrupt+ #:+rt-thr-destroy+ #:+rt-thr-check-intr+
   #:+rt-mutex-create+ #:+rt-mutex-lock+ #:+rt-mutex-unlock+
   #:+rt-cond-create+ #:+rt-cond-wait+ #:+rt-cond-signal+
   #:+rt-ffi-vec-ptr+
   #:+rt-ffi-copy-to-sap+))

(defpackage #:col-asm
  (:use #:cl)
  (:export
   #:asm-buf #:make-asm-buf #:asm-buf-far-tbz-p #:asm-pos #:asm-make-label #:asm-bind-label
   #:asm-finalize #:asm-emit32 #:asm-align
   ;; Condition codes
   #:+cc-eq+ #:+cc-ne+ #:+cc-cs+ #:+cc-hs+ #:+cc-cc+ #:+cc-lo+
   #:+cc-mi+ #:+cc-pl+ #:+cc-vs+ #:+cc-vc+ #:+cc-hi+ #:+cc-ls+
   #:+cc-ge+ #:+cc-lt+ #:+cc-gt+ #:+cc-le+ #:+cc-al+
   ;; Integer instructions
   #:emit-nop #:emit-ret #:emit-br #:emit-blr #:emit-b #:emit-bl #:emit-b-cond
   #:emit-cbz #:emit-cbnz #:emit-tbz #:emit-tbnz #:emit-adr #:emit-adrp-pages
   #:emit-mov-reg #:emit-mov-sp #:emit-movz #:emit-movk #:emit-movn #:emit-mov-imm
   #:emit-add-imm #:emit-adds-imm #:emit-sub-imm #:emit-subs-imm
   #:emit-add-reg #:emit-adds-reg #:emit-sub-reg #:emit-subs-reg
   #:emit-adc #:emit-adcs #:emit-sbc #:emit-sbcs
   #:emit-add-shifted #:emit-sub-shifted
   #:emit-cmp-imm #:emit-cmp-reg #:emit-ccmp-reg #:emit-ccmp-imm #:emit-cmn-imm #:emit-tst-reg #:emit-tst-imm
   #:emit-neg #:emit-negs
   #:emit-mul #:emit-madd #:emit-msub #:emit-smulh #:emit-umulh #:emit-sdiv #:emit-udiv #:emit-clz
   #:emit-and-reg #:emit-orr-reg #:emit-eor-reg #:emit-bic-reg #:emit-mvn
   #:emit-and-imm #:emit-orr-imm #:emit-eor-imm
   #:emit-lsl-imm #:emit-lsr-imm #:emit-asr-imm
   #:emit-lsl-reg #:emit-lsr-reg #:emit-asr-reg
   #:emit-ubfm #:emit-sbfm
   #:emit-csel #:emit-cset #:emit-cinc
   ;; Memory instructions
   #:emit-ldr-imm #:emit-str-imm #:emit-ldur #:emit-stur
   #:emit-ldr-w-imm #:emit-str-w-imm #:emit-ldur-w #:emit-stur-w
   #:emit-ldrsw-imm #:emit-ldursw
   #:emit-ldrb-imm #:emit-strb-imm #:emit-ldurb #:emit-sturb #:emit-ldrsb-imm
   #:emit-ldr-reg #:emit-str-reg #:emit-ldr-reg-lsl3 #:emit-str-reg-lsl3
   #:emit-ldr-w-reg-lsl2 #:emit-str-w-reg-lsl2
   #:emit-ldrb-reg #:emit-strb-reg
   #:emit-ldp #:emit-stp #:emit-ldp-post #:emit-stp-pre #:emit-stp-post
   ;; Floating-point (f64 / f32) instructions
   #:emit-read-fpcr #:emit-write-fpcr #:emit-quiet-fp
   #:emit-fadd-d #:emit-fsub-d #:emit-fmul-d #:emit-fdiv-d
   #:emit-fmadd-d #:emit-fmsub-d #:emit-fneg-d #:emit-fabs-d #:emit-fsqrt-d
   #:emit-fcmp-d #:emit-fcmp-d-zero #:emit-fcsel-d #:emit-fmov-d #:emit-float-constant
   #:emit-fmov-x-to-d #:emit-fmov-d-to-x #:emit-fmov-w-to-s #:emit-fmov-s-to-w
   #:emit-scvtf-d #:emit-scvtf-s #:emit-ucvtf-d #:emit-fcvtms-d #:emit-fcvtzs-d #:emit-fcvtzu-d #:emit-fcvtns-d
   #:emit-fcvt-d-to-s #:emit-fcvt-s-to-d
   #:emit-frintm-d #:emit-frintp-d #:emit-frintz-d #:emit-frintn-d
   #:emit-fadd-s #:emit-fsub-s #:emit-fmul-s #:emit-fdiv-s
   #:emit-fneg-s #:emit-fabs-s #:emit-fsqrt-s #:emit-fcmp-s
   #:emit-ldr-d-imm #:emit-str-d-imm #:emit-ldur-d #:emit-stur-d
   #:emit-ldr-s-reg #:emit-str-s-reg #:emit-ldr-d-reg #:emit-str-d-reg #:emit-ldr-d-reg-lsl3 #:emit-str-d-reg-lsl3
   #:emit-ldr-s-imm #:emit-str-s-imm #:emit-ldur-s #:emit-stur-s
   #:emit-ldp-d #:emit-stp-d
   ;; Disassembler
   #:disassemble-bytes #:disassemble-insn))

(defpackage #:col-comp
  (:use #:cl #:col-abi #:col-asm)
  (:export
   #:compiled-unit #:compiled-unit-p #:compiled-unit-name
   #:compiled-unit-bytes #:compiled-unit-consts #:compiled-unit-env-count
   #:compile-lambda-to-unit
   #:compile-forms-to-core
   #:compile-files-to-core
   #:disassemble-lambda
   #:genesis-image #:make-genesis-image #:genesis-write-core
   #:macho-layout #:write-macho-executable))

(defpackage #:col-rt
  (:use #:cl #:col-abi #:col-asm)
  (:export #:build-col-executable))
