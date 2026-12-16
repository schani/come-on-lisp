# Come On Lisp (COL)

A self-hosting Common Lisp for macOS on Apple Silicon (ARM64), written entirely in Lisp.

- **No C anywhere.** The runtime, garbage collector, bignum arithmetic, threads and FFI are Lisp. COL writes its own signed Mach-O executables and core images without clang, ld or codesign.
- **Native compiler.** SSA IR, type inference, register allocation and an ARM64 backend. `EVAL` and `COMPILE` produce native code.
- **Self-hosting.** SBCL is needed once, to bootstrap. COL then rebuilds itself, and the second-generation binary is bit-for-bit identical to the first.
- **Full language.** CLOS with the MOP, conditions and restarts, `LOOP`, `FORMAT`, an SBCL-compatible pretty printer, Gray streams, Unicode, threads, and ASDF/Quicklisp.
- **Runs real programs.** Climacs on McCLIM with a native Cocoa backend (`contrib/mcclim-cocoa`); a build target for the [Lem](https://github.com/lem-project/lem) editor.

## Standards compliance

| Suite | Result |
|---|---|
| [ansi-test](https://gitlab.common-lisp.net/ansi-test/ansi-test) | 21,931 / 21,935 (99.98%)¹ |
| SACLA conformance tests | 9,994 / 9,994 |
| CLISP test suite (portable parts) | 8,443 / 8,443 |
| [mop-features](https://codeberg.org/pcostanza/mop-features) | 247 / 247 |
| Test suites of 18 Quicklisp libraries² | 246 passed, 0 failed, 10 skipped³ |

¹ The 4 failures are `LOOP.1.40`–`43`. They assume a particular value of the loop variable after `LOOP` terminates. COL follows the portable suites, which assume a different value. As for SBCL, the 8 tests that assume trapped floating-point underflow are disabled.
² alexandria, cl-ppcre, babel, flexi-streams, split-sequence, anaphora, nibbles, ieee-floats, esrap, parse-float, bordeaux-threads, cl-unicode, iterate, pathname-utils, cl-change-case, swap-bytes, fiveam, global-vars.
³ The skipped tests are Windows-specific.

## Performance vs. SBCL 2.6.9

Each figure is the geometric mean of COL's speed relative to SBCL, so 100% means equal speed and 200% means twice as fast. Measured on an Apple M2 Max, best of several runs.

| Suite | Benchmarks | COL speed vs. SBCL | Slowest benchmark |
|---|---:|---:|---:|
| `make bench` (classic programs) | 13 | 155% | 86% (binary-trees) |
| `benchmarks/cl-bench.lisp` (Gabriel benchmarks) | 14 | 152% | 104% (div2-rec) |
| `benchmarks/shootout.lisp` | 9 | 145% | 91% (mandelbrot) |
| `benchmarks/bench-selfcompile.lisp` (total) | 1 | 168% | |
| `benchmarks/maxima/`: compiling Maxima 5.50.0 | 1 | 403% | |
| `benchmarks/maxima/`: Maxima test suite (15,551 tests) | 1 | 138% | |
| `benchmarks/adversarial.lisp` | 29 | 223% | 60% (apply-list-2M) |
| `benchmarks/adversarial-rounds/` (rounds 1–17) | 2381 | 255–416% | 25%⁴ (large-live-set) |

⁴ Excluding `seq/subseq-concatenate-100k` and `str/string-upcase-100k`, where SBCL skips most of the measured work. COL is slower than SBCL on 127 of the 2,381 rows, by more than 10% on 51. SBCL never collects during `gc/large-live-set`; the next slowest rows are at 60%. The OS-bound rows `stream5/ub8-partial-seek-roundtrip` and `thread5/condition-ping-pong` vary by up to 50% between runs; their best times are ahead of SBCL.

Against compiled GNU CLISP 2.49.92, COL is faster on all 2,428 benchmarks CLISP can run (slowest: 105%, `strings7/capitalise-word-region`; round 17 geomean 29.4×); see [`benchmarks/clisp/`](benchmarks/clisp/README.md).

The adversarial rounds are micro-benchmarks written specifically to find operations where COL loses to SBCL; most of each round's losses were then fixed. Run one with `--load benchmarks/adversarial-rounds/round3.lisp`; `--eval '(defvar *adv-only* "hash3/")'` before it selects benchmarks by name.

## Building

Requirements: macOS on Apple Silicon, and [SBCL](https://www.sbcl.org) for the one-time bootstrap.

```sh
make all        # build/col + build/col.core
make selfhost   # rebuild COL with COL and check the result is bit-identical
./build/col --core build/col.core
```

The tests and applications need third-party checkouts in `external/`: `ansi-test`, `clisp`, `mop-features`, `quicklisp`, `lem` and `Climacs`.

```sh
make test       # unit tests
make test-ansi  # ansi-test
make test-all   # every suite above
make bench      # COL vs. SBCL
make lem        # Lem editor in the terminal
make climacs    # Climacs (McCLIM, native Cocoa window)
```

## Layout

| Path | Contents |
|---|---|
| `src/core/` | The standard library: numbers, sequences, CLOS, the reader, the printer, streams, … |
| `src/compiler/` | The compiler: frontend, IR, optimizer, register allocator, ARM64 code generator, FASL files |
| `src/arch/` | ARM64 assembler and Mach-O writer |
| `src/runtime/` | The runtime, written in Lisp: GC, bignums, hash tables, threads, OS interface |
| `contrib/mcclim-cocoa/` | Native macOS backend for McCLIM |
| `tests/`, `benchmarks/` | Test runners and benchmarks |
