#!/bin/bash
# Each trial starts a fresh process and retains the suite's own warmup/repeats.
set -eu -o pipefail
cd "$(dirname "$0")/../.."
out=${OUT:-benchmarks/clisp/raw/$(date +%Y%m%d-%H%M%S)}
mkdir -p "$out/fasl"
impls=${IMPLS:-"clisp col"}
case " $impls " in *" col "*) make all ;; esac
case " $impls " in *" clisp "*) clisp --version >"$out/clisp-version.txt";; esac
if [[ $# == 0 ]]; then
  set -- run-benchmarks cl-bench shootout adversarial round{1..10} maxima
fi
status=0
report=()
for suite do
  report+=(--suite "$suite")
  case $suite in
    maxima)
      MAXIMA_IMPLS="$impls" benchmarks/maxima/run.sh clisp | tee "$out/maxima.log"
      work=$(sed -n 's/^Logs and sources: //p' "$out/maxima.log")
      for impl in $impls; do
        for trial in 1 2; do
          dest="$out/maxima/$impl-$trial"
          mkdir -p "$dest"
          cp "$work/$impl-$trial/"{compile,suite}.log "$dest/"
        done
      done
      continue ;;
    round[1-9]|round10|round11|round12|round13|round14|round15|round16|round17) src=benchmarks/adversarial-rounds/$suite.lisp ;;
    run-benchmarks|cl-bench|shootout|adversarial) src=benchmarks/$suite.lisp ;;
    *) echo "Unknown suite: $suite" >&2; exit 2 ;;
  esac
  fas="$out/fasl/$suite.fas"
  case " $impls " in *" clisp "*)
    clisp -Efile UTF-8 -Eterminal UTF-8 -ansi -q -q -norc -c "$src" -o "$fas" >"$out/fasl/$suite.log" 2>&1 ;;
  esac
  cats=all
  case $suite in round5|round6|round7|round8|round9|round10|round11|round12|round13|round14|round15|round16|round17)
    cats=$(sed -En 's/^[[:space:]]*\([a-zA-Z0-9-]+ "([a-z0-9]+)\/.*/\1/p' "$src" | sort -u) ;;
  esac
  for cat in $cats; do
    filter=nil
    if [[ $cat != all ]]; then filter="\"$cat/\""; fi
    init="$out/fasl/$suite.$cat.lisp"
    echo "(defvar *adv-only* $filter)" >"$init"
    for trial in 1 2; do
      for impl in $impls; do
        log="$out/$suite.$cat.$impl.$trial.log"
        echo "$log"
        case $impl in
          clisp) cmd=(clisp -Efile UTF-8 -Eterminal UTF-8 -C -ansi -q -q -norc -i "$init" -i "$fas" -x '(values)');;
          col) cmd=(build/col --core build/col.core --non-interactive --load "$init" --load "$src");;
          sbcl) cmd=(sbcl --noinform --no-sysinit --no-userinit --non-interactive --load "$init" --load "$src");;
          *) echo "Unknown implementation: $impl" >&2; exit 2 ;;
        esac
        if ! "${cmd[@]}" >"$log" 2>&1; then
          echo "Failed: $log" >&2
          status=1
        fi
      done
    done
  done
done
case " $impls " in *" col "*)
  for ref in clisp sbcl; do
    case " $impls " in *" $ref "*)
      python3 benchmarks/clisp/report.py "$out" --ref "$ref" "${report[@]}" >"$out/$ref-summary.md" || status=1 ;;
    esac
  done ;;
esac
exit "$status"
