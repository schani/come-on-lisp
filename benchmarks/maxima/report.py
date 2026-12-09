"""Validate Maxima's summaries before comparing timings."""
import re
import sys
from pathlib import Path


def wall(log):
    match = re.search(r"^BENCH-TICKS (\d+) (\d+)$", log, re.M)
    if not match:
        raise ValueError("workload did not finish")
    return int(match[1]) / int(match[2])


def counts(log):
    rows = re.findall(r"(\d+)/(\d+) tests passed(?: \(not counting (\d+) expected errors\))?", log)
    passed = sum(int(p) for p, _, _ in rows)
    failed = sum(int(n) - int(p) for p, n, _ in rows)
    expected = sum(int(e or 0) for _, _, e in rows)
    xpass = sum(map(int, re.findall(r"The following (\d+) problems? passed but", log)))
    summary = re.search(r"(?:No unexpected errors found out of|failed out of) ([\d,]+) (?:total )?tests\.", log)
    if (not summary or "Caused an error break:" in log or not rows
            or len(rows) != len(re.findall(r"^Running tests in ", log, re.M))
            or int(summary[1].replace(",", "")) != passed + failed + expected):
        raise ValueError("incomplete test suite")
    return passed + xpass, failed, expected - xpass


def report(work, reference="sbcl"):
    times = {}
    totals = {}
    for impl in (reference, "col"):
        runs = []
        for trial in (1, 2):
            tree = work / f"{impl}-{trial}"
            suite = (tree / "suite.log").read_text()
            runs.append((wall((tree / "compile.log").read_text()), wall(suite)))
            result = counts(suite)
            if trial == 2 and result != totals[impl]:
                raise ValueError(f"{impl} test counts changed between trials")
            totals[impl] = result
        times[impl] = tuple(map(min, zip(*runs)))
    if sum(totals[reference]) != sum(totals["col"]):
        raise ValueError("test totals differ between implementations")
    print("Lisp       Compile (s)   Suite (s)   Passed   Failed   Expected failures")
    for impl in ("col", reference):
        print(f"{impl.upper():<10} {times[impl][0]:11.3f} {times[impl][1]:11.3f}"
              + "".join(f" {n:8d}" for n in totals[impl]))
    print(f"{reference.upper()}/COL   " + " ".join(f"{s/c:10.3f}x" for s, c in zip(times[reference], times["col"])))


if __name__ == "__main__":
    report(Path(sys.argv[1]), *sys.argv[2:])
