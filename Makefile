# Come On Lisp (COL) — 100% Pure Common Lisp Build System
# ZERO C files, ZERO clang, ZERO ld, ZERO codesign!
# Emits signed macOS ARM64 Mach-O executables and relocatable .core images directly from Lisp.

SBCL     := sbcl
COL      ?= ./build/col
COL_CORE ?= build/col.core

CORE_SRCS := $(wildcard src/core/*.lisp)
COMP_SRCS := $(wildcard src/arch/*.lisp src/compiler/*.lisp)
RT_SRCS   := $(wildcard src/runtime/*.lisp) src/build-executable.lisp

.PHONY: all clean runtime cold col selfhost test test-gcstress test-sacla test-clisp test-mop test-random test-quicklisp test-ansi test-all bench lem climacs

all: build/col build/col.core

build:
	mkdir -p build

# Stage 0a: Emit standalone signed ARM64 Mach-O executable directly from pure Lisp
build/col: $(RT_SRCS) src/packages.lisp src/arch/arm64-abi.lisp src/arch/arm64-asm.lisp src/arch/macho-arm64.lisp | build
	$(SBCL) --noinform --non-interactive \
		--eval '(handler-bind ((style-warning (function muffle-warning))) (load "src/load-compiler.lisp"))' \
		--eval '(col-rt:build-col-executable "build/col")'
	chmod +x build/col

runtime: build/col

# Stage 0b: Compile 20 ANSI CL core files into initial cold.core
build/cold.core: $(CORE_SRCS) $(COMP_SRCS) src/load-compiler.lisp src/build-cold.lisp | build
	$(SBCL) --noinform --non-interactive \
		--eval '(handler-bind ((style-warning (function muffle-warning))) (load "src/load-compiler.lisp") (load "src/build-cold.lisp"))' \
		--eval '(build-cold-core "build/cold.core")'

cold: build/cold.core

# Stage 1: Self-compile entire compiler + Mach-O + runtime builder natively inside COL (ZERO SBCL!)
build/col.core: build/col build/cold.core $(COMP_SRCS) $(RT_SRCS) src/load-compiler.lisp src/build-col.lisp
	rm -rf build/cache
	./build/col --core build/cold.core --non-interactive \
		--load src/build-col.lisp \
		--eval '(build-col-core "build/col.core")'

col: build/col.core

# Stage 2: 100% ZERO-C, ZERO-SBCL Self-Hosting Proof!
#   col + col.core  -->  col2 (bit-identical signed Mach-O binary!) + cold2.core + col2.core
build/col2: build/col build/col.core $(RT_SRCS)
	./build/col --core build/col.core --non-interactive \
		--eval '(col-rt:build-col-executable "build/col2")'
	chmod +x build/col2

build/cold2.core: build/col2 build/col.core $(CORE_SRCS) src/build-cold.lisp
	./build/col2 --core build/col.core --non-interactive \
		--load src/build-cold.lisp \
		--eval '(build-cold-core "build/cold2.core")'

build/col2.core: build/col2 build/cold2.core $(COMP_SRCS) $(RT_SRCS) src/load-compiler.lisp src/build-col.lisp
	./build/col2 --core build/cold2.core --non-interactive \
		--load src/build-col.lisp \
		--eval '(build-col-core "build/col2.core")'

selfhost: build/col2 build/col2.core
	cmp build/col build/col2 && echo "SUCCESS: build/col and build/col2 are 100% BIT-FOR-BIT IDENTICAL!"
	codesign --verify --strict build/col2
	./build/col2 --core build/col2.core --non-interactive --load tests/run-tests.lisp

test: build/col build/col.core
	./build/col --core build/col.core --non-interactive --load tests/run-tests.lisp

test-gcstress: build/col build/col.core
	COL_GC_STRESS=1000000 ./build/col --core build/col.core --non-interactive --load tests/run-tests.lisp

test-sacla: build/col build/col.core
	./build/col --core build/col.core --non-interactive --load tests/run-sacla.lisp

test-clisp: build/col build/col.core
	./build/col --core build/col.core --non-interactive --load tests/run-clisp.lisp

# Cached FASLs of an older build can hide or cause failures.
test-mop test-quicklisp: export XDG_CACHE_HOME = $(CURDIR)/build/cache

test-mop: build/col build/col.core
	./build/col --core build/col.core --non-interactive --load tests/run-mop-features.lisp

test-random: build/col build/col.core
	./build/col --core build/col.core --non-interactive --load tests/run-random-tests.lisp

test-quicklisp: build/col build/col.core
	./build/col --core build/col.core --non-interactive --load tests/run-quicklisp-suites.lisp

test-ansi: build/col build/col.core
	./build/col --core build/col.core --non-interactive --load tests/run-ansi.lisp

test-all: test test-gcstress test-random test-sacla test-mop test-quicklisp test-clisp test-ansi

bench: build/col build/col.core
	@echo "=== Come On Lisp (build/col.core) ==="
	./build/col --core build/col.core --non-interactive --load benchmarks/run-benchmarks.lisp
	@echo "=== SBCL ==="
	$(SBCL) --noinform --non-interactive --load benchmarks/run-benchmarks.lisp

lem: build/col build/col.core
	$(COL) --core $(COL_CORE) --non-interactive \
		--eval '(load "external/quicklisp/setup.lisp")' \
		--eval '(pushnew :lem-minimal-build *features*)' \
		--eval '(pushnew (truename "external/lem/") asdf:*central-registry* :test (function equal))' \
		--eval '(asdf:load-system :lem-ncurses)' \
		--eval '(lem:lem "-q"$(if $(FILE), "$(FILE)"))'

MCCLIM_COCOA_SRCS := $(wildcard contrib/mcclim-cocoa/*.asd contrib/mcclim-cocoa/*.lisp)

build/climacs.core: build/col build/col.core $(MCCLIM_COCOA_SRCS)
	$(COL) --core $(COL_CORE) --non-interactive \
		--eval '(load "external/quicklisp/setup.lisp")' \
		--eval '(pushnew (truename "contrib/mcclim-cocoa/") asdf:*central-registry* :test (function equal))' \
		--eval '(ql:quickload :climacs :silent t)' \
		--eval '(when (string= "'"$$(uname -s)"'" "Darwin") (asdf:load-system :mcclim-cocoa))' \
		--eval '(clrhash col-comp::*jit-code-bytes*)' \
		--eval '(save-lisp-and-die "build/climacs.core")'

climacs: build/col build/climacs.core
	@server_path="$(CLIMACS_SERVER_PATH)"; \
	if [ -z "$$server_path" ]; then \
		if [ "$$(uname -s)" = "Darwin" ]; then \
			server_path="(:cocoa)"; \
		else \
			if [ -z "$$DISPLAY" ]; then \
				echo "Error: DISPLAY is not set (set DISPLAY or CLIMACS_SERVER_PATH)." >&2; \
				exit 1; \
			fi; \
			server_path="(:clx)"; \
		fi; \
	fi; \
	$(COL) --core build/climacs.core --non-interactive \
		--eval '(when (and (member (first (quote '"$$server_path"')) (quote (:cocoa :macos))) (not (find-package :mcclim-cocoa))) (asdf:load-system :mcclim-cocoa))' \
		--eval '(setf clim:*default-server-path* (quote '"$$server_path"'))' \
		--eval '$(if $(FILE),(climacs::climacs-common (list (quote esa-io::com-find-file) "$(FILE)") :width 1000 :height 700),(climacs:climacs :width 1000 :height 700))'

clean:
	rm -rf build/col build/col2 build/*.core build/cache

