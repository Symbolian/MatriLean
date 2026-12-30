#!/usr/bin/env bash
# Collatz and Ramsey at sizes Lean's kernel can finish: the kernel (`decide +kernel`),
# Massimult (parallelised by the endpoint, profile lean-par, 1 and 8 workers) and Lean's compiled code (.lake/build/bin/props), side by
# side. Prints one Markdown table. Run from the repository root after `lake build`.
#   SIZES_C (Collatz bound n), SIZES_R (Ramsey colourings m), LIMIT (kernel seconds).
set -uo pipefail
cd "$(dirname "$0")"
. ./measure-env.sh
measure_env "${MASSIMULT_ROOT:-$(cd .. && pwd)}"
SIZES_C=${SIZES_C:-"250 500 1000 2000 4000"}
SIZES_R=${SIZES_R:-"256 1024 4096 16384"}
LIMIT=${LIMIT:-300}
W="$(mktemp -d)"; trap 'rm -rf "$W"' EXIT
mkdir -p out/scale

# The instances as constants, exported to LambdaBase.
{
  echo "import LeanLB"; echo "import Props"; echo "open Props"
  for n in $SIZES_C; do
    echo "def collatzL$n : Bool := collatzList $n"
    echo "#lbs_export collatzL$n \"out/scale/CollatzList$n.lbs\""
  done
  for m in $SIZES_R; do
    echo "def ramseyL$m : Bool := ramseyList $m"
    echo "#lbs_export ramseyL$m \"out/scale/RamseyList$m.lbs\""
  done
} > "$W/Scale.lean"
lake env lean "$W/Scale.lean" >/dev/null

kernel() { # expression -> ms, or timeout
  cat > "$W/K.lean" <<EOF
import Props
open Props
set_option maxRecDepth 100000
set_option profiler true in
set_option profiler.threshold 0 in
theorem t : $1 = true := by decide +kernel
EOF
  local out rc
  out=$(timeout "$LIMIT" lake env lean "$W/K.lean" 2>&1); rc=$?
  [ $rc = 124 ] && { echo "> ${LIMIT} s"; return; }
  local ms
  ms=$(sed -nE 's/^[[:space:]]*type checking ([0-9.]+)(m?s)$/\1 \2/p' <<<"$out" | awk '{print ($2=="s")?$1*1000:$1}' | head -1)
  echo "${ms:-ERR}"
}

massimult() { # file -> "1w 8w" in ms, profile lean-par, best of 3
  PROFILE=lean-par THREADS="1 8" REPS=3 ./run.sh "$1" | tail -1 | awk -F'|' '{print $6"|"$7}'
}

native() { ./.lake/build/bin/props "$1" "$2" | awk '{print $3}'; }

echo "| property | size | Lean kernel ms | Massimult 1 w ms | Massimult 8 w ms | Lean compiled ms |"
echo "|---|---:|---:|---:|---:|---:|"
for n in $SIZES_C; do
  echo "| Collatz | $n | $(kernel "collatzList $n") | $(massimult out/scale/CollatzList$n.lbs) | $(native collatz $n) |"
done
for m in $SIZES_R; do
  echo "| Ramsey | $m | $(kernel "ramseyList $m") | $(massimult out/scale/RamseyList$m.lbs) | $(native ramsey $m) |"
done
