# Maxima on COL and SBCL

Run `benchmarks/maxima/run.sh` on macOS ARM64 with SBCL 2.6.9 and Python 3 on PATH. It builds COL, verifies the Maxima 5.50.0 tarball against the SHA-256 pinned in the script, and keeps sources and logs under `~/Work/maxima-src/run.*`. Set `MAXIMA_BENCH_DIR` to use another directory outside the checkout. [Official release](https://sourceforge.net/projects/maxima/files/Maxima-source/5.50.0-source/) · [Homebrew checksum](https://formulae.brew.sh/formula/maxima)

Each trial starts from a fresh extraction of the same patched release. Elapsed time covers `maxima-compile` and, in a fresh Lisp process after `maxima-load` and runtime initialization, Maxima's default `run_testsuite()`. The table reports the faster of two trials for each workload. Unexpected passes count as passes. Expected failures count only tests that actually failed. Per-test diagnostics are in each trial's `suite.log`.

## Apple M2 Max, macOS 26.7.3

| Run | COL compile (s) | SBCL compile (s) | SBCL/COL | COL suite (s) | SBCL suite (s) | SBCL/COL |
|---|---:|---:|---:|---:|---:|---:|
| Baseline (`run.d6jQ1v`) | 4.036 | 16.810 | 4.165× | 37.503 | 39.808 | 1.061× |
| Revised (`run.9CKl1T`) | 7.466 | 24.282 | 3.252× | 116.302 | 60.048 | 0.516× |
| Revised, repeat (`run.mMZwoZ`) | 6.292 | 66.295 | 10.537× | 55.399 | 131.068 | 2.366× |

Every trial produced 15,444 passes, zero failures and 107 expected failures. Concurrent jobs made the revised whole-suite wall ratios fluctuate from 0.516× to 2.366×. Alternating implementations at each test file gave 1.050× before and 1.078× after on CPU time. COL used 2.6% less CPU on the suite and 8.2% less compiling Maxima's sources. [Per-file timings and profiles](ANALYSIS.md)

## COL port

- `configure.lisp` and `src/globals.lisp` name the implementation. `src/maxima.system` gives defsystem an absolute binary directory for nested modules.
- `lisp-utils/defsystem.lisp` selects CLtL2 package setup, skips the legacy module definitions, saves COL's native `require`, and skips its replacement.
- `src/utils.lisp` and `src/intl.lisp` read environment variables through `col:getenv`. `src/init-cl.lisp` selects double-float literals at startup.
- `src/macsys.lisp` implements Maxima's `system` with a child shell and a pipe to the active output stream.
- `src/nparse.lisp` uses character buffers for strings and sharp-reader input. `src/mdebug.lisp` does likewise for split strings. COL stores ASCII literals as base strings, so their element type cannot hold arbitrary Unicode input.
