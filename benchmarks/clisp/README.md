# COL versus GNU CLISP

COL is faster than compiled CLISP on **2,428 of 2,428 comparable rows**. GNU CLISP could not run 20 workloads as specified. The lowest ratio was **1.047×** on `strings7/capitalise-word-region`.

Apple M2 Max, 96 GB, macOS 26.7.3. GNU CLISP 2.49.92 (2018-02-18), Homebrew revision 1. SBCL 2.6.9. Suites through round 7 were measured December 10, 2026 at `abcf681`; round 8 was added and measured December 12, 2026 (all 160 comparable round 8 rows beat CLISP, geomean 39.98×, 0 rows below 1.05×); round 9 was added and measured December 12, 2026 (all 135 comparable round 9 rows beat CLISP, geomean 36.87×, 0 rows below 1.05×); round 10 was added and measured December 13, 2026 (all 89 comparable round 10 rows beat CLISP, geomean 29.16×, 0 rows below 1.05×); round 11 was added and measured December 13, 2026 (all 74 comparable round 11 rows beat CLISP, geomean 41.25×, 0 rows below 1.05×); round 12 was added and measured December 14, 2026 (all 73 comparable round 12 rows beat CLISP, geomean 32.25×, 0 rows below 1.05×); round 13 was added and measured December 14, 2026 (all 78 comparable round 13 rows beat CLISP, geomean 28.83×, 0 rows below 1.05×); round 14 was added and measured December 14, 2026 (all 83 comparable round 14 rows beat CLISP, geomean 30.00×, 0 rows below 1.05×); round 15 was added and measured December 14, 2026 (all 85 comparable round 15 rows beat CLISP, geomean 27.60×, 0 rows below 1.05×); round 16 was added and measured December 14, 2026 (all 86 comparable round 16 rows beat CLISP, geomean 23.27×, 0 rows below 1.05×); round 17 was added and measured December 14, 2026 (all 90 comparable round 17 rows beat CLISP, geomean 29.39×, 0 rows below 1.05×). The Maxima row was measured December 9, 2026 at `0c128a8` plus the CLISP-round fixes.

## Suite geomeans

Each ratio divides the shortest compiled CLISP elapsed time by the shortest COL elapsed time across two fresh processes. Each suite retains its own warmup and repetitions. The geomeans weight each comparable row equally.

| Suite | Paired rows | Expected | Geomean |
|---|---:|---:|---:|
| run-benchmarks | 13 | 13 | 79.11× |
| cl-bench | 14 | 14 | 26.73× |
| shootout | 9 | 9 | 103.95× |
| adversarial | 29 | 29 | 46.93× |
| round1 | 120 | 121 | 44.54× |
| round2 | 182 | 185 | 30.26× |
| round3 | 261 | 265 | 31.44× |
| round4 | 202 | 205 | 27.73× |
| round5 | 189 | 197 | 28.10× |
| round6 | 202 | 202 | 34.24× |
| round7 | 252 | 252 | 41.07× |
| round8 | 160 | 161 | 39.98× |
| round9 | 135 | 135 | 36.87× |
| round10 | 89 | 89 | 29.16× |
| round11 | 74 | 74 | 41.25× |
| round12 | 73 | 73 | 32.25× |
| round13 | 78 | 78 | 28.83× |
| round14 | 83 | 83 | 30.00× |
| round15 | 85 | 85 | 27.60× |
| round16 | 86 | 86 | 23.27× |
| round17 | 90 | 90 | 29.39× |
| maxima | 2 | 2 | 7.49× |

## Rows below 1.05×

| Suite | Row | CLISP ms | COL ms | Ratio |
|---|---|---:|---:|---:|
| round7 | `strings7/capitalise-word-region` | 18.415 | 17.595 | 1.047× |
| round3 | `io3/directory-and-namestring` | 2.574 | 2.457 | 1.048× |

## Baseline misses

Initial figures come from the baseline sweep. Paired figures use the original executable and core alongside CLISP and the final COL build, reversing the order for trial two. Near-target rows were repeated this way because the machine had competing workloads. The final column uses the same CLISP trials as the paired baseline.

| Suite | Row below 0.80× before optimization | Initial | Paired before | After |
|---|---|---:|---:|---:|
| round2 | `eval/coerce-lambda-function-5k` | 0.105× | 0.265× | 5.582× |
| round2 | `eval/eval-let-lambda-10k` | 0.220× | 0.199× | 6.248× |
| round2 | `io2/probe-file-1k` | 0.708× | 0.517× | 1.714× |
| round3 | `ctl3/deep-recursion-rest-args` | 0.054× | 0.055× | 10.510× |
| round3 | `eval3/eval-defun-and-call-2k` | 0.298× | 0.261× | 8.245× |
| round3 | `eval3/eval-flet-macrolet-5k` | 0.289× | 0.341× | 9.941× |
| round4 | `eval4/coerce-lambda-to-function-2k` | 0.139× | 0.132× | 3.676× |
| round4 | `eval4/eval-let-special-progn-20k` | 0.016× | 0.014× | 3.492× |
| round4 | `seq4/coerce-vector-to-string` | 0.905× | 0.606× | 11.662× |
| round4 | `seq4/concatenate-ub8-vectors` | 0.640× | 0.622× | 42.321× |
| round4 | `str4/string-equal-utf8-text` | 0.611× | 0.602× | 2.892× |
| round5 | `compile5/coerce-destructuring-closure` | 0.768× | 0.751× | 25.717× |
| round5 | `compile5/eval-symbol-macrolet` | 0.140× | 0.142× | 2.071× |
| round5 | `reader5/nested-backquote-eval` | 0.351× | 0.317× | 6.174× |
| round6 | `compile6/eval-progv-bound-and-unbound` | 0.013× | 0.013× | 2.000× |
| round6 | `compile6/generalized-place-environment` | 0.119× | 0.121× | 1.446× |
| round6 | `compile6/lexical-environment-macroexpand` | 0.377× | 0.403× | 17.200× |
| round6 | `style6/lexical-macro-environment-eval` | 0.338× | 0.357× | 10.197× |

Earlier interleaved measurements also crossed the target on these rows. The GCD observation preceded the Lehmer change.

| Row | Earlier | Final |
|---|---:|---:|
| `clos/defclass-redefine-50` | 0.638× | 1.288× |
| `compile5/keyword-default-chain` | 0.799× | 88.200× |
| `num4/bignum-gcd-big-20k` | 0.670× | 1.487× |
| `seq4/nreverse-vector-5k` | 0.325× | 1.649× |

## Unsupported rows

- round1 `ctl/mutual-labels-10M` — CLISP exhausts its Lisp stack during mutual recursion
- round2 `str2/write-string-to-string-stream` — CLISP's string stream cannot grow its buffer to 6,553,600 characters
- round2 `ctl2/fdefinition-setf-fn-2M` — CLISP implements (SETF SVREF) with a SETF expander and exposes no setter function
- round2 `thread/create-join-500` — the Homebrew CLISP image lacks threads
- round3 `ctl3/mutual-global-tail-10M` — CLISP exhausts its stack during mutual recursion
- round3 `ctl3/funcall-setf-function-5M` — CLISP implements (SETF CAR) with a SETF expander and exposes no setter function
- round3 `clos3/and-method-combination-2M` — FIXNUM is not a class in CLISP
- round3 `str3/write-char-loop-to-string-5M` — CLISP's string stream cannot grow its buffer to 6,553,600 characters
- round4 `prog4/html-builder-concatenate-x10` — 5,001 arguments exceed CLISP's CALL-ARGUMENTS-LIMIT of 4,096
- round4 `ctl4/tail-call-mutual-labels-args-20M` — CLISP exhausts its Lisp stack during mutual recursion
- round4 `num4/sqrt-bignum-to-double-500k` — CLISP overflows when SQRT converts the integer argument to its default single float
- round5 `control5/restart-bind-test-function` — CLISP retests the restart with NIL during INVOKE-RESTART and signals CONTROL-ERROR
- round5 `number5/decode-subnormal` — CLISP's least positive double is normalized, so its input is never subnormal
- round5 `number5/float-sign-negative-zero` — CLISP reads -0.0d0 as positive zero
- round5 `thread5/uncontended-mutex` — the Homebrew CLISP image lacks threads
- round5 `thread5/condition-notify-idle` — the Homebrew CLISP image lacks threads
- round5 `thread5/two-writers-locked` — the Homebrew CLISP image lacks threads
- round5 `thread5/condition-ping-pong` — the Homebrew CLISP image lacks threads
- round5 `thread5/special-binding-isolation` — the Homebrew CLISP image lacks threads
- round8 `float8/ratio-subnormal-to-float` — CLISP's least positive double is normalized, so subnormal ratios underflow

## Maxima 5.50.0

| Implementation | Compile (s) | Test suite (s) | Passed | Unexpected failures | Expected failures |
|---|---:|---:|---:|---:|---:|
| CLISP | 17.111 | 599.897 | 15,428 | 13 | 110 |
| COL | 4.663 | 39.213 | 15,444 | 0 | 107 |

Both implementations completed all 15,551 cases twice. CLISP's unexpected failures were in `rtest16` (3), `rtest_sign` (5), `rtest_elliptic` (2), and `rtest_sinc` (3). Both passed all 119 Unicode cases.

## COL optimizations

- Bignum GCD batches certified Euclidean steps. ISQRT shifts limb prefixes with the ARM64 limb loop. Reference tests cover signs, carries, zero and algorithm boundaries.
- The JIT reuses instructions with fresh literal pools and handles simple lexical evaluation and local macro expansion directly. Recursive local functions that only count or forward a rest list can carry its length.
- Default EQL tree substitution skips a predicate dispatch per node. Specialized vectors use bulk concatenation and aligned reversal. Character-vector coercion and case-insensitive string comparison process multiple characters per iteration.
- Darwin `PROBE-FILE` retrieves canonical path and type in one system call. It uses slot 509 of the 512-entry runtime table.

## SBCL comparison

Two independent batches ran each row in fresh processes. Each used baseline COL, SBCL, final COL, then the reverse order. Each ratio takes the best of its two trials. The SBCL columns use the second batch. A speed change above 1.00× means COL improved.

| Suite | Baseline COL / SBCL | Final COL / SBCL | COL speed change, first batch | Second batch |
|---|---:|---:|---:|---:|
| run-benchmarks | 1.555× | 1.504× | 0.999× | 0.967× |
| cl-bench | 1.614× | 1.588× | 0.987× | 0.984× |
| shootout | 1.482× | 1.465× | 0.979× | 0.989× |

Rows more than 5% slower than baseline in both batches received another independent pair.

| Suite | Row | First batch | Second batch | Follow-up |
|---|---|---:|---:|---:|
| run-benchmarks | `clos(500k)` | 0.852× | 0.936× | 0.928× |
| cl-bench | `BOYER (x50)` | 0.871× | 0.866× | 0.937× |
| shootout | `binary-trees (16)` | 0.785× | 0.766× | 0.791× |

Running each original suite end to end in the same interleaved order gave these geomeans.

| Suite | Baseline COL / SBCL | Final COL / SBCL | Final COL / baseline |
|---|---:|---:|---:|
| run-benchmarks | 1.449× | 1.514× | 1.045× |
| cl-bench | 1.559× | 1.569× | 1.006× |
| shootout | 1.509× | 1.521× | 1.007× |

In suite order, `clos(500k)` and BOYER reached 1.299× and 1.033× their baseline speeds. Shootout binary-trees reached 0.962× in suite order and 0.791× in the isolated follow-up. Its first trials used up to 58 garbage collections per invocation. After a full collection and further repetitions, both builds used 14–15, with median times of 51.5 ms for COL and 53.5 ms for baseline.

Two other rows fell more than 5% in suite order. `ack(3 10)` reached 0.927× and `binary-trees(14)` reached 0.937×. Their isolated repeats reached 1.029× and 1.046× respectively.

## Verification

`make all && make test && make test-all && make selfhost && make test-random` passed. The 412 unit tests passed on both generations. ANSI passed 21,931/21,935 with the four expected failures `LOOP.1.40–43`. SACLA, CLISP, MOP and library checks passed. Random testing passed 100/100 differential forms and 907/907 type-propagation cases. The signed ARM64 executables were byte-identical.

## Reproduce

```sh
brew install clisp
benchmarks/clisp/run.sh
```

The runner compiles CLISP sources to bytecode, including nested source loads. Rounds 5 and 6 run by category. Several CLISP round 1–4 trials were resumed by category or row. Portable fixture bounds, initial contents and a fresh input for destructive merge sort keep work comparable across implementations.

Pass suite names to select a subset, for example `benchmarks/clisp/run.sh cl-bench round5`. Use `IMPLS="sbcl col"` for an SBCL comparison. Maxima uses a pinned source release and a separate build tree for each trial.

Raw logs and generated summaries are under the ignored `benchmarks/clisp/raw/`. Set `OUT` to select a destination. For these results, `raw/results/{baseline,final}/sources.tsv` maps each timing to the source log. Regenerate the threshold tables with `python3 benchmarks/clisp/report.py benchmarks/clisp/raw/results/final --before benchmarks/clisp/raw/results/baseline`.
