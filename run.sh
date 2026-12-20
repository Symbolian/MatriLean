#!/usr/bin/env bash
# Run LeanLB programs on Massimult's net machines and print one Markdown row each.
#
#   MASSIMULT_ROOT=/path/to/Massimult ./run.sh FILE.lbs...
#
# Value, rewrites and transport from the native machine at one worker; work, span and
# work/span from the oracle of Matrima_Ref (VYN_REF_SPAN) when SPAN=1; wall time on
# Matrima at each worker count of $THREADS (default "1 4 8"), the best of $REPS
# (default 3). Every run uses --optimize $MASK, default 1837056 (static self-calls, net
# unpack, the known case, the lets that remain as functions; 1869824 adds the auto-par
# pass, bit 32768): the default mask would fold a closed program at compile time.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="${MASSIMULT_ROOT:-$(cd "$HERE/.." && pwd)}"
LM="$ROOT/build/exec/LambdaMachine"
MASK=${MASK:-1837056}
REPS=${REPS:-3}
THREADS=${THREADS:-"1 4 8"}

run() { # file threads -> output
  "$LM" -l "$ROOT/" -n Matrima --oneTimeServer --threads "$2" --optimize $MASK "$1" <<<':e' 2>&1
}

hdr="| program | value | rewrites | transport |"
sep="|---|---:|---:|---:|"
[ "${SPAN:-0}" = 1 ] && { hdr="$hdr work | span | work/span |"; sep="$sep---:|---:|---:|"; }
for t in $THREADS; do hdr="$hdr $t w ms |"; sep="$sep---:|"; done
echo "$hdr"; echo "$sep"

for f in "$@"; do
  out=$(run "$f" 1)
  val=$(grep -Eo '^-?[0-9]+$' <<<"$out" | head -1 || true)
  [ -n "$val" ] || val="ERR: $(grep -Eo '(Eval|Type|Parse|Load)Error.*' <<<"$out" | head -1 | cut -c1-60)"
  rw=$(sed -nE 's/^Rewrites *: *([0-9.]+ ?[KMB]?).*/\1/p' <<<"$out" | head -1)
  tr=$(sed -nE 's/^Transport *: *([0-9.]+ ?[KMB]?).*/\1/p' <<<"$out" | head -1)
  row="| $(basename "$f" .lbs) | $val | ${rw:--} | ${tr:--} |"
  if [ "${SPAN:-0}" = 1 ]; then
    o=$(VYN_REF_SPAN=1 "$LM" -l "$ROOT/" -n Matrima_Ref --optimize $MASK "$f" <<<':e' 2>&1)
    w=$(sed -nE 's/.*steps=([0-9]+).*/\1/p' <<<"$o" | head -1)
    sp=$(sed -nE 's/.*span=([0-9]+).*/\1/p' <<<"$o" | head -1)
    par=$(sed -nE 's/.*parallelism=([0-9.]+).*/\1/p' <<<"$o" | head -1)
    row="$row ${w:--} | ${sp:--} | ${par:--} |"
  fi
  for t in $THREADS; do
    best=""
    for _ in $(seq "$REPS"); do
      ms=$(run "$f" "$t" | sed -nE 's/^Execution time *: *([0-9.]+) millisec.*/\1/p' | head -1)
      [ -n "$ms" ] || continue
      if [ -z "$best" ] || awk -v a="$ms" -v b="$best" 'BEGIN{exit !(a < b)}'; then best=$ms; fi
    done
    row="$row ${best:--} |"
  done
  echo "$row"
done
