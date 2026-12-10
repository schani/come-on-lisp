# Maxima on COL, SBCL and CLISP

Run `benchmarks/maxima/run.sh` on macOS ARM64 with SBCL 2.6.9 and Python 3 on PATH. It builds COL, verifies the Maxima 5.50.0 tarball against the SHA-256 pinned in the script, and keeps sources and logs under `~/Work/maxima-src/run.*`. Set `MAXIMA_BENCH_DIR` to use another directory outside the checkout. [Official release](https://sourceforge.net/projects/maxima/files/Maxima-source/5.50.0-source/) · [Homebrew checksum](https://formulae.brew.sh/formula/maxima)

Pass `clisp` to compare COL with GNU CLISP. The CLISP results are in [the comparison report](../clisp/README.md).

Each trial starts from a fresh extraction of the same patched release. Elapsed time covers `maxima-compile` and, in a fresh Lisp process after `maxima-load` and runtime initialization, Maxima's default `run_testsuite()`. The table reports the faster of two trials for each workload. Unexpected passes count as passes. Expected failures count only tests that actually failed. Per-test diagnostics are in each trial's `suite.log`.

## Apple M2 Max, macOS 26.7.3

| Lisp | Compile (s) | Suite (s) | Passed | Failed | Expected failures |
|---|---:|---:|---:|---:|---:|
| COL | 3.574 | 27.568 | 15,444 | 0 | 107 |
| SBCL 2.6.9 | 14.536 | 36.155 | 15,444 | 0 | 107 |
| SBCL / COL | 4.067× | 1.311× | | | |

Both implementations produced the same outcomes across all 15,551 tests in both trials.

## COL port

- `configure.lisp` and `src/globals.lisp` name the implementation. `src/maxima.system` gives defsystem an absolute binary directory for nested modules.
- `lisp-utils/defsystem.lisp` selects CLtL2 package setup, skips the legacy module definitions, saves COL's native `require`, and skips its replacement.
- `src/utils.lisp` and `src/intl.lisp` read environment variables through `col:getenv`. `src/init-cl.lisp` selects double-float literals at startup.
- `src/macsys.lisp` implements Maxima's `system` with a child shell and a pipe to the active output stream.
- `src/nparse.lisp` uses character buffers for strings and sharp-reader input. `src/mdebug.lisp` does likewise for split strings. COL stores ASCII literals as base strings, so their element type cannot hold arbitrary Unicode input.
