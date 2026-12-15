"""Compare the best wall times from two fresh processes per implementation."""
import argparse
import importlib.util
from collections import defaultdict
from pathlib import Path
import re
import sys
from statistics import geometric_mean

BENCH = Path(__file__).resolve().parents[1]
SUITES = ["run-benchmarks", "cl-bench", "shootout", "adversarial",
          *(f"round{i}" for i in range(1, 18)), "maxima"]
DECL = re.compile(r'\((?:bench-run|run-clb|run-sho|defadv|defbench|row5|series6|data6-row|d6-row|text-row6|row7|row8|row9|row10|row11|row12|row13|row14|row15|row16|row17)\s+"([^"]+)"')
TIMED = re.compile(r"^  (.+?)\s+([0-9.]+) ms\b")
RESULT = re.compile(r"^RESULT (\S+) ([0-9.]+|ERROR) (.*)")
UNSUPPORTED_FLOATS = {
    "number5/decode-subnormal": "CLISP's least positive double is normalized, so its input is never subnormal",
    "number5/float-sign-negative-zero": "CLISP reads -0.0d0 as positive zero",
    "float8/ratio-subnormal-to-float": "CLISP's least positive double is normalized, so subnormal ratios underflow",
}
NA = {
    "str2/write-string-to-string-stream": "CLISP's string stream cannot grow its buffer to 6,553,600 characters",
    "str3/write-char-loop-to-string-5M": "CLISP's string stream cannot grow its buffer to 6,553,600 characters",
    "num4/sqrt-bignum-to-double-500k": "CLISP overflows when SQRT converts the integer argument to its default single float",
    "prog4/html-builder-concatenate-x10": "5,001 arguments exceed CLISP's CALL-ARGUMENTS-LIMIT of 4,096",
    "ctl/mutual-labels-10M": "CLISP exhausts its Lisp stack during mutual recursion",
    "ctl3/mutual-global-tail-10M": "CLISP exhausts its stack during mutual recursion",
    "ctl4/tail-call-mutual-labels-args-20M": "CLISP exhausts its Lisp stack during mutual recursion",
    "ctl2/fdefinition-setf-fn-2M": "CLISP implements (SETF SVREF) with a SETF expander and exposes no setter function",
    "ctl3/funcall-setf-function-5M": "CLISP implements (SETF CAR) with a SETF expander and exposes no setter function",
    "control5/restart-bind-test-function": "CLISP retests the restart with NIL during INVOKE-RESTART and signals CONTROL-ERROR",
    "clos3/and-method-combination-2M": "FIXNUM is not a class in CLISP",
    "thread/create-join-500": "the Homebrew CLISP image lacks threads",
}


def expected(suite):
    if suite == "maxima":
        return ["compile", "test suite"]
    folder = BENCH / "adversarial-rounds" if suite.startswith("round") else BENCH
    return DECL.findall((folder / (suite + ".lisp")).read_text())


def read_runs(dirs):
    times = defaultdict(dict)
    errors = {}
    spec = importlib.util.spec_from_file_location("maxima_report", BENCH / "maxima/report.py")
    maxima = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(maxima)
    for directory in dirs:
        for tree in (directory / "maxima").glob("*-[12]"):
            impl, trial = tree.name.rsplit("-", 1)
            suite_log = (tree / "suite.log").read_text()
            maxima.counts(suite_log)
            times["maxima", "compile", impl][trial] = 1000 * maxima.wall((tree / "compile.log").read_text())
            times["maxima", "test suite", impl][trial] = 1000 * maxima.wall(suite_log)
        for log in sorted(directory.glob("*.*.*.[12].log")):
            suite, _, impl, trial, _ = log.name.rsplit(".", 4)
            for line in log.read_text(errors="replace").splitlines():
                match = RESULT.match(line) or TIMED.match(line)
                if not match:
                    continue
                name, value = match[1], match[2]
                key = suite, name, impl
                if value == "ERROR":
                    times[key].pop(trial, None)
                    errors[key, trial] = match[3]
                else:
                    errors.pop((key, trial), None)
                    times[key][trial] = float(value)
    return times, errors


def report(dirs, ref, suites, before=()):
    times, errors = read_runs(dirs)
    baseline, _ = read_runs(before) if before else ({}, {})
    slow = []
    crossings = []
    excluded = []
    incomplete = []
    print("| Suite | Paired rows | Expected | Geomean |")
    print("|---|---:|---:|---:|")
    for suite in suites:
        ratios = []
        names = expected(suite)
        for name in names:
            reason = NA.get(name) if ref == "clisp" else None
            if ref == "clisp" and name.startswith("thread5/"):
                reason = "the Homebrew CLISP image lacks threads"
            pair = [times[suite, name, impl] for impl in (ref, "col")]
            if ref == "clisp" and name in UNSUPPORTED_FLOATS and len(pair[1]) == 2:
                excluded.append((suite, name, UNSUPPORTED_FLOATS[name]))
                continue
            if reason and not pair[0] and len(pair[1]) == 2:
                excluded.append((suite, name, reason))
                continue
            if any(len(run) < 2 or min(run.values()) <= 0 for run in pair):
                reason = next((errors[key] for impl in (ref, "col") for trial in ("1", "2")
                               if (key := ((suite, name, impl), trial)) in errors), "missing or zero timing")
                incomplete.append((suite, name, reason))
                continue
            other, col = (min(run.values()) for run in pair)
            ratio = other / col
            ratios.append(ratio)
            initial = baseline.get((suite, name, "col"), {})
            control = baseline.get((suite, name, "old"), {})
            initial_ref = baseline.get((suite, name, ref), {})
            first = min(initial_ref.values()) if len(initial_ref) == 2 else other
            initial_ratio = first / min(initial.values()) if len(initial) == 2 and min(initial.values()) > 0 else None
            control_ratio = other / min(control.values()) if len(control) == 2 and min(control.values()) > 0 else None
            if any(r is not None and r < 0.80 for r in (initial_ratio, control_ratio)):
                crossings.append((suite, name, initial_ratio, control_ratio, ratio))
            if ratio < 1.05:
                slow.append((suite, name, other, col, ratio))
        gm = f"{geometric_mean(ratios):.2f}×" if ratios else "—"
        print(f"| {suite} | {len(ratios)} | {len(names)} | {gm} |")
    print(f"\n| Suite | Row | {ref.upper()} ms | COL ms | Ratio |\n|---|---|---:|---:|---:|")
    if not slow:
        print("| — | No rows below 1.05× | — | — | — |")
    for suite, name, other, col, ratio in sorted(slow, key=lambda row: row[-1]):
        print(f"| {suite} | `{name}` | {other:.3f} | {col:.3f} | {ratio:.3f}× |")
    if before:
        print("\n| Suite | Row below 0.80× before optimization | Initial | Paired before | After |\n|---|---|---:|---:|---:|")
        for suite, name, initial, control, new in sorted(crossings, key=lambda row: (row[0], row[1])):
            values = [f"{r:.3f}×" if r is not None else "—" for r in (initial, control, new)]
            print(f"| {suite} | `{name}` | " + " | ".join(values) + " |")
    for heading, rows in [("N/A", excluded), ("Incomplete", incomplete)]:
        if rows:
            print(f"\n{heading} ({len(rows)})\n")
            for suite, name, reason in rows:
                print(f"- {suite} `{name}` — {reason}")
    return bool(incomplete) or (ref == "clisp" and any(row[-1] < 0.80 for row in slow))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dirs", nargs="+", type=Path)
    parser.add_argument("--ref", choices=("clisp", "sbcl"), default="clisp")
    parser.add_argument("--before", type=Path, action="append", default=[],
                        help="directory of pre-optimization COL trials (repeatable)")
    parser.add_argument("--suite", choices=SUITES, action="append")
    args = parser.parse_args()
    raise SystemExit(report(args.dirs, args.ref, args.suite or SUITES, args.before))
