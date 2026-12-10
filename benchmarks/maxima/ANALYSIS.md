# Why the Maxima suite was only 6% faster

The original 37.503 s versus 39.808 s compares elapsed time for one workload. The 154% classic score is a geometric mean that gives each of 13 programs equal weight. Five integration and limit files consume 43.9% of COL's suite CPU time. Across them COL leads SBCL by only 3.9% (21.22 versus 22.05 s).

## Where the gap comes from

Three runs at baseline `0c128a8` give 48.34 COL and 50.31 SBCL CPU seconds when summing per-file medians. Reaching 1.30× at this SBCL time would take 38.70 s. For the ranking, charge each file its positive excess over its own 1.30× budget, `max(0, COL − SBCL/1.30)`. Those excesses total 10.14 s. Files already above target offset 0.50 s of that.

1. **Symbolic integration and limits account for 42.0% of the excess (4.26 s).** In `rtest_limit_gruntz` alone (14.3%), list traversal and equality take 28.2% of COL samples. Maxima's `alike1` takes 15.4% on COL and 17.8% on SBCL. In `rtest_integrate` (12.5%), plist reads take 15.0% on COL. SBCL spends 9.6% in `GET3`, 5.2% in `GETL` and 3.0% in `SYMBOL-PLIST`. The group also includes `rtestint`, `rtest_limit_extra` and `rtest_limit`.
2. **Multiprecision arithmetic accounts for another 34.8% by file (3.53 s).** The largest contributor is `rtest14` (13.7%). On COL, 38.2% of its samples are in Lisp/runtime arithmetic and another 9.0% in Maxima numeric routines. Shifting bignums takes 5.5% in the runtime entry alone. On SBCL, Maxima's `FPROUND` accounts for 31.1% inclusive. The same rounding code appears in `rtest_hg` (8.3% of the excess), `rtest_gamma` and `rtest_expintegral`. In `rtest_extensions`, COL arithmetic reaches 86.1%, and SBCL spends 55.6% in bignum multiply and 18.5% in bignum truncate.
3. **The other 78 files contribute 23.2% (2.35 s).** Several have poor ratios and little influence on the total. For example, `rtest_nfloat` spends 0.21 of 0.24 COL CPU seconds loading code inside the test.

These percentages locate the missing seconds by file. A profiler's fraction of time inside a function cannot establish how many seconds an optimization would recover.

## Profile and GC

COL's 98,342 interrupted program counters were mapped against the generated executable and loaded Lisp code. The 86 files with samples covered over 99.99% of suite CPU time. Each file's sample distribution was weighted by its median COL CPU time. The sampler polled the main thread every 0.5 ms, including time descheduled. SBCL used `sb-sprof` CPU sampling at 1 ms on 17 files. Percentages above are self samples except where marked as inclusive.

| COL work | Estimated suite share |
|---|---:|
| Lisp/runtime arithmetic | 17.5% |
| Maxima numeric routines | 3.4% |
| List traversal and equality | 10.3% |
| Calls, returns, function-entry and symbol-function loads | 9.6% |
| Symbol properties | 5.6% |
| Maxima evaluator and named simplifiers | 4.4% |
| Reader, printer, strings, streams and file operations | 2.8% |
| GC functions | 2.5% |
| Special-variable access and binding-stack instructions | 1.9% |
| Hash tables | 1.2% |
| CLOS dispatch | 0.1% |
| Conditions, catch/throw and unwind instructions | <0.1% |
| Other Maxima / Lisp / runtime / unmapped | 27.1% / 8.7% / 0.7% / 4.1% |

Categories assign each sample once. For example, a call instruction inside a known arithmetic runtime routine counts as arithmetic. The call category combines direct calls with indirect `funcall`, `apply` and symbol calls. Across the whole profile, 14.3% of weighted samples land on entry arity checks, 9.8% on symbol-function or entry-pointer loads, and 9.9% on frame saves, restores or spills. These instruction counts overlap the table and include stalls at call boundaries. Inlined arithmetic and condition setup inside callers can remain unattributed. Named native integer and limb routines alone take 13.0% of the suite. Float- and ratio-named Lisp routines each account for less than 0.3%, with additional work in shared helpers. Maxima interprets the input expressions through native Lisp functions. On SBCL, `MEVAL1` is 4.0% self but 90.6% inclusive in `rtest_integrate`.

| Baseline, median of three suite totals | COL | SBCL |
|---|---:|---:|
| Allocated (decimal GB) | 34.29 | 29.24 |
| Collections | 1,900 | 545 |
| GC pause time (wall s) | 3.73 | 12.11 |

COL allocates 17.3% more and collects 3.5× as often. GC pauses favor COL, though both wall counters include scheduler delays. COL counts retired allocation regions, so small per-file byte deltas can lag a collection. For the largest contributors, the paired values below are COL / SBCL medians.

| File | Allocated GB | Collections | GC pause s |
|---|---:|---:|---:|
| `rtest_limit_gruntz` | 2.79 / 1.92 | 160 / 35 | 0.50 / 1.02 |
| `rtest14` | 3.30 / 3.50 | 189 / 65 | 0.10 / 0.66 |
| `rtest_integrate` | 4.73 / 3.14 | 271 / 58 | 0.59 / 1.44 |
| `rtest_hg` | 1.39 / 1.37 | 24 / 25 | 0.42 / 0.52 |

Process startup, loading the compiled Maxima system and runtime initialization finish before the suite timer starts. Each test file is opened and parsed inside the timer. A separate run timed the outermost calls through Maxima's `$load`, `$batchload` and `loadfile`. The 58 calls on each Lisp consumed 0.85 COL and 1.02 SBCL CPU seconds, including evaluation during loading. In `rtest_hg`, loading used 0.25 COL versus 0.07 SBCL CPU seconds.

## Changes and measurements

Short bignum addition, subtraction and shifts now operate on one or two limbs in registers. The runtime compiler avoids stack traffic for call-free operands and pairs register saves and restores. Holding the compiled Maxima files fixed, these changes plus the plist scan reduced suite CPU time from 45.88 to 43.91 s (4.3%, sums of three per-file medians).

The Lisp compiler also reuses list checks through copies, emits branchless cons/symbol predicate results and tests a standalone `LOOP FOR ... ON` cursor once per step. After recompiling Maxima, the generated `GETL` shrank from 1,308 to 984 bytes and `ALIKE1` from 5,488 to 5,132 bytes, including cold paths.

Three trials rotated baseline COL, revised COL and SBCL at every file, with Maxima compiled separately for each. The table sums per-file medians.

| Suite | Baseline COL | Revised COL | SBCL |
|---|---:|---:|---:|
| CPU seconds | 47.429 | 46.205 | 49.787 |
| Wall seconds | 94.058 | 104.233 | 111.184 |

COL used 2.6% less CPU by per-file medians and 1.1–2.4% less in each complete trial. Its speed relative to SBCL rose from 1.050× to 1.078×. A second three-trial comparison of revised COL and SBCL alone gave 46.630 versus 50.456 CPU seconds (1.082×). Reaching 1.30× in the three-way comparison would require another 7.91 CPU seconds. The largest numeric gains were `rtest14` (3.913 → 3.307 s), `rtest_hg` (1.826 → 1.545 s) and `rtest_gamma` (3.287 → 3.034 s). Among the symbolic files, `rtest_integrate` rose from 7.080 to 7.180 s and `rtest_limit_gruntz` from 5.831 to 5.926 s. The smaller `rtest_limit` rose from 1.105 to 1.264 s. Wall time rose 10.8% in this comparison. Two further runs of the standard whole-suite benchmark on the same binaries gave conflicting wall ratios under concurrent load. [Whole-suite timings](README.md)

In a separate full run, macOS process counters at file boundaries recorded 563.7 billion retired instructions for baseline COL, 535.5 billion for revised COL (−5.0%) and 477.2 billion for SBCL. On `rtest14`, COL fell from 56.2 to 46.4 billion (−17.4%). On `rtest_limit_gruntz` it fell from 67.5 to 66.1 billion (−2.1%), still above SBCL's 53.7 billion.

Fresh COL builds alternating at each of 314 Maxima source files took 6.054 → 5.559 CPU seconds (8.2% less) and 18.455 → 14.775 wall seconds, summed over per-file medians from three pairs. This times compiler calls inside `maxima-compile`. The README reports the entire operation.

In three workload-interleaved CPU runs, geometric mean COL speed relative to the original build was 1.013× on the classic suite, 0.995× on cl-bench and 1.018× on shootout. Relative to SBCL it was 1.530×, 1.736× and 1.553× respectively. Repeats of apparent outliers (including typed Fibonacci, TAK, spectral norm and pidigits) gave paired old/new ratios from 0.99× to 1.02× across two independent process pairs and 20 repetitions.

## Call, allocation and nursery changes

At `1704340`, three file-interleaved trials gave **1.083× → 1.188× SBCL** against parent `6059375`. The target was 1.30×. The table sums the median for each of 88 files. The five integration and limit files took 14.08 → 12.91 CPU seconds. The five multiprecision files took 8.20 → 7.78.

| Maxima | Baseline COL | Revised COL | SBCL |
|---|---:|---:|---:|
| CPU seconds | 33.583 | 30.608 | 36.366 |
| Retired instructions (billions) | 537.1 | 494.5 | 474.6 |
| Allocated GB | 34.35 | 32.07 | 29.24 |
| Collections | 1903 | 304 | 545 |
| Peak physical footprint (MiB) | 412 | 316 | 148 |

Allocation samples identified rest lists in binary `APPEND` and `NCONC`, digit lists in `GENSYM`, and intermediate bignums. Variable-arity frames now save register arguments in pairs and trace only supplied arguments. Small leaf functions can keep their constant pool in a caller-saved register. Ordinary named calls still read the current function cell and validate arity. COL's `ALIKE1` shrank from 5,132 to 5,072 bytes and `GETL` from 984 to 976, including cold paths. SBCL emits 1,516 and 412 bytes. An arity-specific entry experiment cut instructions but left CPU time at 38.47 versus 38.49 seconds, and slowed typed Fibonacci.

Each row compares two builds interleaved across all 88 files in one trial. These CPU deltas are sensitive to concurrent load. The guarded-return and decimal-string experiments used the same provisional nursery policy. The last row holds the compiled Maxima files and Lisp core fixed.

| Change | Δ CPU seconds | Δ retired instructions (billions) |
|---|---:|---:|
| Argument saves | +0.13 | -2.65 |
| Binary APPEND and NCONC | -0.66 | -2.79 |
| Call and leaf code generation | -0.27 | -8.00 |
| Ceiling shifts | -0.83 | -4.86 |
| List and plist scans | +0.10 | -0.86 |
| Guarded single-value returns | +0.32 | +0.73 |
| Decimal fixnum strings | -0.57 | -0.85 |
| Nursery sizing | -1.80 | -18.82 |

Across three file-interleaved pairs, compiling 314 Maxima files took 4.211 → 3.908 CPU seconds. Across seven workload-interleaved trials, SBCL/COL CPU ratios went from 1.508× to 1.544× on classic, held at 1.557× on cl-bench, and fell from 1.481× to 1.471× on shootout. Each suite uses the geometric mean of its workloads’ median paired ratios. An earlier seven-trial run gave 1.514× → 1.545×, 1.543× → 1.559× and 1.401× → 1.420×. Pidigits improved 3.1% in 40 paired repeats. In 20 further post-restart pairs, Boyer took 0.9% longer, fannkuch 3.3%, and k-nucleotide and binary-trees (16) 4.3% each.

During rapidly rising host load before a restart, one full paired trial gave COL 76.41 → 82.55 CPU seconds against SBCL's 78.58, despite a drop from 534.5B to 494.9B instructions. The table uses the complete three-trial rerun after restart. Raw timings, disassemblies and counters are in `~/Work/maxima-src/call-profile.kj4p080v/`.

## Tagged operations, list scans and multiprecision

At `856ea2c`, 52,660 main-thread samples put 2,462 in the two-argument property lookup, 2,318 in `ALIKE1` and 1,614 in the limb multiply-add loop. In `rtest_integrate`, property lookup and `GETL` accounted for 871 and 589 samples. In `rtest_limit_gruntz`, 1,422 landed in `ALIKE1`. In `rtest_extensions`, limb multiply-add and division accounted for 1,095 and 518.

The disassemblies showed repeated tag tests in COL's `GETL`, register moves and frame traffic in its evaluator, and shorter list loops in SBCL. COL now reuses proven tags and unchanged cons fields, keeps final fixnum sums tagged, and returns simple results before building a frame. Named calls load their current target during argument setup. CLOS call sites check the instance layout before the generation and function identity. The plist scan reads four live pairs per iteration. Native runtime arithmetic uses register operands and immediate masks. Positive bignum right shifts write directly to the nursery. Schoolbook multiplication handles four limbs per iteration and switches to Karatsuba at 96 limbs. Long division subtracts two product limbs at once.

| Generated bytes, including cold paths | COL before | COL after | SBCL |
|---|---:|---:|---:|
| ALIKE1 | 5,072 | 4,664 | 1,516 |
| GETL | 976 | 872 | 412 |
| GET | 676 | 668 | 40 |
| MEVAL1 | 16,136 | 15,128 | 10,036 |
| SIMPLIFYA | 4,660 | 4,548 | 3,220 |
| MEMBER-EQ | 292 | 292 | 84 |
| ASSOC | 3,492 | 3,492 | 400 |
| FPROUND | 5,032 | 4,852 | 2,020 |

SBCL's `GET` entry dispatches to `GET3`. Holding the compiled Lisp fixed, the 96-limb threshold and direct right shifts removed 2.0B and 2.5B suite instructions in separate paired runs. Paired division removed 1.44B instructions and 0.69 CPU seconds in one trial. Most of that instruction reduction came from `rtest_extensions` (18.44B → 17.12B). A property cache added 5.3B instructions and 0.61 CPU seconds and was discarded. Raw per-file CPU times, counters, samples and disassemblies are in `~/Work/maxima-src/round-a054/`.

Three trials rotated `856ea2c`, revised COL and SBCL at every file. The five integration and limit files took 12.774 → 12.413 CPU seconds (199.05B → 186.15B instructions). The five multiprecision files took 8.048 → 6.658 seconds (140.96B → 113.24B instructions). The largest remaining gap against the 1.30× target was `rtest_limit_gruntz`, at 3.662 seconds versus SBCL's 4.258. Each Lisp passed 15,444 Maxima tests with 107 expected failures.

| Sum of per-file medians | COL before | COL after | SBCL |
|---|---:|---:|---:|
| CPU seconds | 30.806 | 28.603 | 36.636 |
| Retired instructions (billions) | 496.01 | 442.91 | 474.98 |
| Speed relative to SBCL | 1.189× | 1.281× | 1.000× |

The standard two-way `time-files.py` run gave 28.377 COL versus 36.560 SBCL CPU seconds, **1.288×**. At that SBCL time, 1.30× requires another 0.254 COL seconds.

Twenty interleaved repeats compared each shootout regression with both `856ea2c` and the parent of `1704340`. Entries are median CPU milliseconds.

| Shootout | Parent `6059375` | Before `856ea2c` | After |
|---|---:|---:|---:|
| fannkuch-redux | 184.71 | 201.62 | 179.24 |
| k-nucleotide | 23.02 | 25.62 | 18.00 |
| binary-trees | 45.77 | 46.25 | 42.05 |

Across 20 paired repeats of all 36 rows (50 for five rows), geometric mean speeds relative to SBCL rose from 1.537× to 1.646× on classic, 1.559× to 1.581× on cl-bench and 1.469× to 1.555× on shootout. The largest paired slowdown was 1.46% on cl-bench CTAK.

## Per-file baseline

Run `python3 benchmarks/maxima/time-files.py /path/to/run.XXXXXX > files.csv` against a matching COL build and Maxima source trees from `run.sh`. One loaded process per Lisp keeps the default suite order and state. The driver alternates Lisps at every file boundary and reverses the lead on the second of three repetitions. Waiting at the boundary is outside each file's timer. Raw timings, profiles and hardware counts for this machine are in `~/Work/maxima-src/run.mMZwoZ/profile/`.

Times are per-file medians. The wall ratio is SBCL/COL and the share uses the 97.93 s sum of COL wall medians. Concurrent jobs inflated wall times. Individual COL runs ranged from 81.64 to 142.16 wall seconds and 46.69 to 49.97 CPU seconds. The CPU columns support the ranking above.

| File | COL wall s | SBCL wall s | SBCL/COL | COL wall share | COL CPU s | SBCL CPU s |
|---|---:|---:|---:|---:|---:|---:|
| `rtest_integrate` | 20.574 | 26.152 | 1.27× | 21.01% | 7.603 | 8.232 |
| `rtest_limit_gruntz` | 15.046 | 18.423 | 1.22× | 15.36% | 6.087 | 6.025 |
| `rtest_limit_extra` | 11.671 | 15.124 | 1.30× | 11.92% | 4.174 | 4.682 |
| `rtest_hg` | 7.213 | 5.038 | 0.70× | 7.37% | 2.020 | 1.530 |
| `rtest_limit` | 5.269 | 3.744 | 0.71× | 5.38% | 1.257 | 1.129 |
| `rtest14` | 4.791 | 4.687 | 0.98× | 4.89% | 3.992 | 3.388 |
| `rtest_gamma` | 3.825 | 6.113 | 1.60× | 3.91% | 3.302 | 3.611 |
| `rtest_expintegral` | 3.258 | 3.044 | 0.93× | 3.33% | 1.517 | 1.303 |
| `rtest15` | 3.155 | 3.509 | 1.11× | 3.22% | 2.172 | 2.727 |
| `rtest16` | 2.500 | 2.849 | 1.14× | 2.55% | 2.116 | 2.359 |
| `rtestint` | 2.260 | 2.482 | 1.10× | 2.31% | 2.101 | 1.986 |
| `rtest_elliptic` | 2.064 | 2.507 | 1.21× | 2.11% | 0.797 | 0.805 |
| `rtest_numth` | 2.000 | 2.554 | 1.28× | 2.04% | 1.623 | 2.119 |
| `rtest_extensions` | 1.936 | 2.186 | 1.13× | 1.98% | 1.759 | 1.946 |
| `rtest_trig` | 1.752 | 1.700 | 0.97× | 1.79% | 1.518 | 1.582 |
| `rtest_algsys` | 1.600 | 1.411 | 0.88× | 1.63% | 0.483 | 0.498 |
| `rtest_log` | 1.088 | 0.950 | 0.87× | 1.11% | 0.388 | 0.397 |
| `rtest_nfloat` | 1.078 | 0.413 | 0.38× | 1.10% | 0.233 | 0.103 |
| `rtest_taylor` | 0.833 | 0.912 | 1.09× | 0.85% | 0.766 | 0.799 |
| `rtest8` | 0.455 | 0.765 | 1.68× | 0.46% | 0.413 | 0.669 |
| `rexamples` | 0.450 | 0.233 | 0.52× | 0.46% | 0.409 | 0.223 |
| `rtest_limit_wester` | 0.387 | 0.113 | 0.29× | 0.40% | 0.142 | 0.104 |
| `rtest_laplace` | 0.384 | 0.448 | 1.17× | 0.39% | 0.118 | 0.165 |
| `rtest_sqrt` | 0.375 | 0.394 | 1.05× | 0.38% | 0.124 | 0.122 |
| `rtest3` | 0.300 | 0.326 | 1.09× | 0.31% | 0.288 | 0.319 |
| `rtest_allnummod` | 0.268 | 0.282 | 1.05× | 0.27% | 0.261 | 0.272 |
| `rtestsum` | 0.223 | 0.167 | 0.75× | 0.23% | 0.197 | 0.148 |
| `rtest_atan2` | 0.221 | 0.266 | 1.20× | 0.23% | 0.096 | 0.089 |
| `rtesthyp` | 0.212 | 0.236 | 1.12× | 0.22% | 0.206 | 0.231 |
| `rtest_maxmin` | 0.199 | 0.207 | 1.04× | 0.20% | 0.195 | 0.197 |
| `rtest_hypgeo` | 0.194 | 0.239 | 1.23× | 0.20% | 0.171 | 0.202 |
| `rtest6a` | 0.181 | 0.182 | 1.01× | 0.18% | 0.165 | 0.149 |
| `rtest_rules` | 0.144 | 0.599 | 4.16× | 0.15% | 0.141 | 0.556 |
| `rtestifactor` | 0.141 | 0.115 | 0.82× | 0.14% | 0.123 | 0.096 |
| `rtest_gcd` | 0.131 | 0.097 | 0.74× | 0.13% | 0.052 | 0.063 |
| `rtest2` | 0.129 | 0.321 | 2.48× | 0.13% | 0.098 | 0.129 |
| `rtest5` | 0.125 | 0.137 | 1.10× | 0.13% | 0.120 | 0.119 |
| `rtest_integrate_special` | 0.106 | 0.159 | 1.50× | 0.11% | 0.057 | 0.057 |
| `rtest1` | 0.103 | 0.155 | 1.50× | 0.11% | 0.092 | 0.152 |
| `rtest_algebraic` | 0.095 | 0.084 | 0.88× | 0.10% | 0.081 | 0.077 |
| `rtest_lambert_w` | 0.092 | 0.118 | 1.28× | 0.09% | 0.060 | 0.057 |
| `rtest_signum` | 0.077 | 0.049 | 0.64× | 0.08% | 0.034 | 0.024 |
| `rtest_unicode_display` | 0.076 | 0.062 | 0.81× | 0.08% | 0.035 | 0.017 |
| `rtest_sign` | 0.068 | 0.062 | 0.91× | 0.07% | 0.059 | 0.060 |
| `rtest13` | 0.065 | 0.155 | 2.37× | 0.07% | 0.049 | 0.133 |
| `rtest_power` | 0.063 | 0.022 | 0.35× | 0.06% | 0.018 | 0.016 |
| `rtestode` | 0.062 | 0.051 | 0.83× | 0.06% | 0.061 | 0.051 |
| `rtest11` | 0.059 | 0.062 | 1.05× | 0.06% | 0.044 | 0.044 |
| `rtest10` | 0.054 | 0.049 | 0.92× | 0.05% | 0.046 | 0.039 |
| `rtest_trace` | 0.050 | 0.110 | 2.19× | 0.05% | 0.018 | 0.032 |
| `rtestnset` | 0.049 | 0.055 | 1.13× | 0.05% | 0.046 | 0.052 |
| `rtest_everysome` | 0.046 | 0.039 | 0.84× | 0.05% | 0.039 | 0.037 |
| `rtest6` | 0.045 | 0.049 | 1.07× | 0.05% | 0.034 | 0.042 |
| `rtest_carg` | 0.038 | 0.017 | 0.45× | 0.04% | 0.023 | 0.013 |
| `rtest_equal` | 0.036 | 0.037 | 1.04× | 0.04% | 0.031 | 0.035 |
| `rtest_powerseries` | 0.034 | 0.122 | 3.64× | 0.03% | 0.029 | 0.039 |
| `rtestconjugate` | 0.026 | 0.033 | 1.29× | 0.03% | 0.025 | 0.028 |
| `rtestode_zp` | 0.022 | 0.029 | 1.31× | 0.02% | 0.022 | 0.017 |
| `rtest_zeta` | 0.021 | 0.018 | 0.86× | 0.02% | 0.020 | 0.015 |
| `rtest9` | 0.018 | 0.020 | 1.11× | 0.02% | 0.017 | 0.019 |
| `rtest_abs` | 0.016 | 0.016 | 1.00× | 0.02% | 0.014 | 0.015 |
| `rtest4` | 0.015 | 0.014 | 0.93× | 0.02% | 0.014 | 0.014 |
| `rtest12` | 0.014 | 0.022 | 1.57× | 0.01% | 0.014 | 0.022 |
| `rtest_sinc` | 0.014 | 0.012 | 0.85× | 0.01% | 0.013 | 0.010 |
| `rtest_round` | 0.013 | 0.016 | 1.21× | 0.01% | 0.011 | 0.014 |
| `rtest_operators` | 0.013 | 0.022 | 1.74× | 0.01% | 0.011 | 0.018 |
| `rtest_map` | 0.011 | 0.009 | 0.84× | 0.01% | 0.007 | 0.004 |
| `rtest7` | 0.010 | 0.010 | 0.97× | 0.01% | 0.010 | 0.009 |
| `rtest_mset` | 0.010 | 0.010 | 1.07× | 0.01% | 0.007 | 0.007 |
| `rtest_boolean` | 0.009 | 0.013 | 1.38× | 0.01% | 0.006 | 0.009 |
| `rtestmt19937` | 0.009 | 0.011 | 1.28× | 0.01% | 0.007 | 0.009 |
| `rtest_ask1` | 0.008 | 0.007 | 0.83× | 0.01% | 0.008 | 0.007 |
| `rtest9a` | 0.007 | 0.010 | 1.57× | 0.01% | 0.006 | 0.009 |
| `rtest1a` | 0.006 | 0.003 | 0.61× | 0.01% | 0.005 | 0.003 |
| `rtest_hstep` | 0.006 | 0.008 | 1.35× | 0.01% | 0.005 | 0.006 |
| `rtest_ilt` | 0.005 | 0.003 | 0.67× | 0.01% | 0.003 | 0.002 |
| `rtestdefstruct` | 0.005 | 0.004 | 0.88× | 0.01% | 0.004 | 0.002 |
| `rtest6b` | 0.003 | 0.003 | 0.77× | 0.00% | 0.003 | 0.003 |
| `rtest_diff_invtrig` | 0.003 | 0.002 | 0.55× | 0.00% | 0.003 | 0.001 |
| `rtest_great` | 0.003 | 0.003 | 0.97× | 0.00% | 0.003 | 0.002 |
| `rtest_dot` | 0.002 | 0.002 | 0.71× | 0.00% | 0.002 | 0.002 |
| `rtest_setvar` | 0.002 | 0.001 | 0.60× | 0.00% | 0.002 | 0.001 |
| `rtest_sqdnst` | 0.002 | 0.002 | 0.85× | 0.00% | 0.002 | 0.002 |
| `rtest13s` | 0.002 | 0.002 | 1.13× | 0.00% | 0.002 | 0.002 |
| `rtest_plotoptions` | 0.001 | 0.001 | 0.75× | 0.00% | 0.001 | 0.001 |
| `rtest_polynomialp` | 0.001 | 0.001 | 1.13× | 0.00% | 0.001 | 0.001 |
| `rtest_scalarp` | 0.001 | 0.002 | 1.62× | 0.00% | 0.001 | 0.002 |
| `ulp_tests` | 0.001 | 0.002 | 2.03× | 0.00% | 0.001 | 0.002 |
