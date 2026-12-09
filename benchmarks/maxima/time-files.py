"""Alternate COL and SBCL at each test-batch boundary. Write raw counters to CSV."""
import csv
import os
import subprocess
import sys
from contextlib import ExitStack
from pathlib import Path

from report import counts


def start(impl, work, stack):
    here = Path(__file__).resolve().parent
    tree = work / f"{impl}-1"
    build = here.parents[1] / "build"
    cmd = ([build / "col", "--core", build / "col.core"] if impl == "col"
           else ["sbcl", "--noinform", "--no-sysinit", "--no-userinit"])
    cmd += ["--non-interactive", "--load", "maxima-build.lisp", "--eval", "(maxima-load)",
            "--eval", "(in-package :maxima)", "--eval", "(initialize-runtime-globals)",
            "--load", here / "time-files.lisp"]
    env = dict(os.environ, LC_ALL="C", MAXIMA_USERDIR=str(tree / "user"),
               MAXIMA_TEMPDIR=str(tree / "tmp"))
    proc = stack.enter_context(subprocess.Popen(cmd, cwd=tree / "src", env=env, text=True,
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT))
    stack.callback(lambda: proc.kill() if proc.poll() is None else None)
    return proc


def boundaries(proc, writer, trial, impl):
    log = []
    for line in proc.stdout:
        log.append(line)
        if line.startswith("READY "):
            yield line.strip()
        elif line.startswith("FILE "):
            _, name, wall, unit, allocated, collections, pause, cpu = line.split()
            writer.writerow([trial, impl, name, int(wall) / int(unit), int(cpu) / int(unit),
                             allocated, collections, int(pause) / 1e9])
    if proc.wait() or counts("".join(log)) != (15444, 0, 107):
        raise RuntimeError(f"{impl} trial {trial} failed\n{''.join(log[-20:])}")


def main(work):
    writer = csv.writer(sys.stdout)
    writer.writerow(["trial", "lisp", "file", "wall_s", "cpu_s", "bytes", "collections", "gc_s"])
    for trial in (1, 2, 3):
        with ExitStack() as stack:
            runners = []
            for impl in (("col", "sbcl") if trial % 2 else ("sbcl", "col")):
                proc = start(impl, work, stack)
                runners.append((proc, boundaries(proc, writer, trial, impl)))
            ready = [next(rows, None) for _, rows in runners]
            while any(ready):
                if ready[0] != ready[1]:
                    raise ValueError(f"test order differs: {ready}")
                for i, (proc, rows) in enumerate(runners):
                    proc.stdin.write("\n")
                    proc.stdin.flush()
                    ready[i] = next(rows, None)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
