# COL versus GNU CLISP

Run `benchmarks/clisp/run.sh` on macOS ARM64 with GNU CLISP, SBCL and Python 3 on PATH. Install CLISP with `brew install clisp`. The runner builds COL, compiles each CLISP benchmark to bytecode, enables compilation of nested source loads, and runs two fresh processes per implementation. It runs rounds 5 and 6 by category. Maxima uses its pinned source release and build system.

Pass suite names to run a subset, for example `benchmarks/clisp/run.sh cl-bench round5`. Use `IMPLS="col sbcl"` for an SBCL comparison. Raw logs, bytecode and generated summaries are under `benchmarks/clisp/raw/`. Set `OUT` to select a directory. To combine runs, pass their directories to `python3 benchmarks/clisp/report.py`.

Each ratio divides CLISP’s best elapsed time by COL’s best elapsed time. The target is 0.80× per row. Suite geomeans weight comparable rows equally.
