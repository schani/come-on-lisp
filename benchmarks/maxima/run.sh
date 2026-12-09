#!/bin/bash
set -eu
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(cd "$here/../.." && pwd -P)
reference=${1:-sbcl}
case "$reference" in sbcl|clisp) ;; *) echo "Usage: $0 [sbcl|clisp]" >&2; exit 2;; esac
impls=${MAXIMA_IMPLS:-"$reference col"}
for impl in $impls; do
  case "$impl" in col|clisp|sbcl) ;; *) echo "Unknown implementation: $impl" >&2; exit 2;; esac
done
base=${MAXIMA_BENCH_DIR:-"$HOME/Work/maxima-src"}
mkdir -p "$base"
base=$(cd "$base" && pwd -P)
case "$base/" in "$repo/"*) echo "Choose a benchmark directory outside the repository" >&2; exit 1;; esac
release=maxima-5.50.0.tar.gz
sha=0bc4b5e11fe153ef20b24a3a816b668ece5378cc738fa24ca426b62fd6d8fc37
cd "$base"
if [[ ! -f $release ]]; then
  tmp=$(mktemp "$release.XXXXXX")
  trap 'rm -f "$tmp"' EXIT
  curl -fL --retry 3 "https://downloads.sourceforge.net/project/maxima/Maxima-source/5.50.0-source/$release" -o "$tmp"
  echo "$sha  $tmp" | shasum -a 256 -c -
  mv "$tmp" "$release"
fi
echo "$sha  $release" | shasum -a 256 -c -
case " $impls " in *" sbcl "*)
  [[ $(sbcl --version) == "SBCL 2.6.9" ]] || { echo "SBCL 2.6.9 required" >&2; exit 1; };;
esac
case " $impls " in *" col "*) make -C "$repo" all;; esac
work=$(mktemp -d "$base/run.XXXXXX")
echo "Logs and sources: $work"
export LC_ALL=C
run_lisp() {
  local log=$1
  shift
  local args=()
  while [[ $# -gt 0 ]]; do
    case "$impl/$1" in
      clisp/--load) args+=(-i "$2");;
      clisp/--eval) args+=(-x "$2");;
      *) args+=("$1" "$2");;
    esac
    shift 2
  done
  "${lisp[@]}" "${args[@]}" >"$log" 2>&1 || { tail -20 "$log" >&2; return 1; }
}
measure() {
  printf '(let ((start (get-internal-real-time))) %s (format t "~&BENCH-TICKS ~D ~D~%%" (- (get-internal-real-time) start) internal-time-units-per-second))' "$1"
}
for trial in 1 2; do
  for impl in $impls; do
    tree="$work/$impl-$trial"
    mkdir "$tree"
    tar xf "$base/$release" --strip-components 1 -C "$tree"
    cd "$tree"
    patch -s -p1 < "$here/col.patch"
    export MAXIMA_USERDIR="$tree/user" MAXIMA_TEMPDIR="$tree/tmp"
    mkdir "$MAXIMA_USERDIR" "$MAXIMA_TEMPDIR"
    if [[ $impl == col ]]; then
      lisp=("$repo/build/col" --core "$repo/build/col.core" --non-interactive)
    elif [[ $impl == clisp ]]; then
      lisp=(clisp -Efile UTF-8 -Eterminal UTF-8 -C -ansi -norc -q -q)
    else
      lisp=(sbcl --noinform --no-sysinit --no-userinit --non-interactive)
    fi
    echo "$impl trial $trial"
    run_lisp configure.log --load configure.lisp --eval '(configure :interactive nil)'
    cd src
    run_lisp ../compile.log --load maxima-build.lisp --eval "$(measure '(maxima-compile)')"
    run_lisp ../suite.log --load maxima-build.lisp --eval '(maxima-load)' --eval '(in-package :maxima)' \
      --eval '(initialize-runtime-globals)' --eval "$(measure '($run_testsuite)')"
  done
done
case " $impls " in *" col "*)
  for ref in sbcl clisp; do
    case " $impls " in *" $ref "*) python3 "$here/report.py" "$work" "$ref";; esac
  done;;
esac
