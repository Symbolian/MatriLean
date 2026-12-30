#!/usr/bin/env bash
# The benchmark (README.md, Benchmark): build, run every row on every system into
# bench/data/bench_<date>.jsonl, then write docs/Bench-Results.{html,md} from it.
#   MASSIMULT_ROOT=/path/to/Massimult MATRIMA_HOME=/path/to/an/endpoint ./bench.sh [leanbench run options]
# BENCH_OUT=bench/data/F.jsonl continues that file (its finished cells are kept);
# BENCH_INTERP=F.md appends F as the interpretation. A full run takes about 1.5 hours.
set -euo pipefail
cd "$(dirname "$0")"
export MASSIMULT_ROOT="${MASSIMULT_ROOT:-$(cd .. && pwd)}"
. ./measure-env.sh
measure_env "$MASSIMULT_ROOT"
lake build
f="${BENCH_OUT:-bench/data/bench_$(date +%Y%m%d_%H%M%S).jsonl}"
lake exe leanbench run --out "$f" "$@"
mkdir -p docs
lake exe leanbench report "$f" --html docs/Bench-Results.html --md docs/Bench-Results.md \
  ${BENCH_INTERP:+--interpretation "$BENCH_INTERP"}
