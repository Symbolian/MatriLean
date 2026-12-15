#!/usr/bin/env bash
# Lean's kernel deciding the same properties: `theorem : P = true := by decide +kernel`
# (no elaborator reduction; the kernel alone evaluates P), one theorem per file. Prints
# `name ms` with the profiler's "type checking" time, or `timeout` after $LIMIT seconds
# (default 120). Run from the repository root after `lake build`.
set -uo pipefail
cd "$(dirname "$0")"
LIMIT=${LIMIT:-120}
W="$(mktemp -d)"; trap 'rm -rf "$W"' EXIT
for p in collatzListP collatzDCP ramseyListP ramseyDCP primesListP primesDCP sortP gcdListP gcdDCP; do
  cat > "$W/K.lean" <<EOF
import Props
open Props
set_option maxRecDepth 100000
set_option profiler true in
set_option profiler.threshold 0 in
theorem t : $p = true := by decide +kernel
EOF
  out=$(timeout "$LIMIT" lake env lean "$W/K.lean" 2>&1); rc=$?
  if [ $rc = 124 ]; then echo "$p timeout"; continue; fi
  ms=$(sed -nE 's/^[[:space:]]*type checking ([0-9.]+)(m?s)$/\1 \2/p' <<<"$out" | awk '{print ($2=="s")?$1*1000:$1}' | head -1)
  err=$(grep -m1 -Eo 'error.*' <<<"$out" | cut -c1-100)
  echo "$p ${ms:-ERR} ${err}"
done
