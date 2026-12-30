#!/usr/bin/env bash
# Run LeanLB programs on Massimult's engine Matrima and print one Markdown row each.
#
#   MASSIMULT_ROOT=/path/to/Massimult MATRIMA_HOME=/path/to/an/endpoint ./run.sh FILE.lbs...
#
# The client is Massimult's `LambdaMachine`; engine Matrima is an endpoint of this machine
# (the program `$MATRIMA_HOME/bin/matrima-job`, or `matrima-job` on the search path): a
# measurement never goes through a service's queue. Value, rewrites and transport at one
# worker; wall time at each worker count of $THREADS (default "1 4 8"), the best of $REPS
# (default 3). Every run uses the endpoint's profile $PROFILE, default `lean` (the program
# as written; `lean-par` lets the endpoint parallelise it): the default profile would fold
# a closed program before it runs. With SPAN=1 and an endpoint that has the tool
# `bin/matrima-span`, also work, span and work/span.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="${MASSIMULT_ROOT:-$(cd "$HERE/.." && pwd)}"
LM="$ROOT/build/exec/LambdaMachine"
. "$HERE/measure-env.sh"
measure_env "$ROOT"
PROFILE=${PROFILE:-lean}
REPS=${REPS:-3}
THREADS=${THREADS:-"1 4 8"}
SPANTOOL=${MATRIMA_HOME:+$MATRIMA_HOME/bin/matrima-span}

run() { # file threads -> output
  "$LM" -l "$ROOT/" -n Matrima --threads "$2" --profile "$PROFILE" "$1" <<<':e' 2>&1
}

span=0; [ "${SPAN:-0}" = 1 ] && [ -n "$SPANTOOL" ] && [ -x "$SPANTOOL" ] && span=1
hdr="| program | value | rewrites | transport |"
sep="|---|---:|---:|---:|"
[ $span = 1 ] && { hdr="$hdr work | span | work/span |"; sep="$sep---:|---:|---:|"; }
for t in $THREADS; do hdr="$hdr $t w ms |"; sep="$sep---:|"; done
echo "$hdr"; echo "$sep"

for f in "$@"; do
  out=$(run "$f" 1)
  val=$(grep -Eo '^-?[0-9]+$' <<<"$out" | head -1 || true)
  [ -n "$val" ] || val="ERR: $(grep -Eo '(Eval|Type|Parse|Load)Error.*|the endpoint .*' <<<"$out" | head -1 | cut -c1-60)"
  rw=$(sed -nE 's/^Rewrites *: *([0-9.]+ ?[KMB]?).*/\1/p' <<<"$out" | head -1)
  tr=$(sed -nE 's/^Transport *: *([0-9.]+ ?[KMB]?).*/\1/p' <<<"$out" | head -1)
  row="| $(basename "$f" .lbs) | $val | ${rw:--} | ${tr:--} |"
  if [ $span = 1 ]; then
    # the tool prints: work span parallelism rewrites
    read -r w sp par _ < <("$SPANTOOL" "$f" "$PROFILE" 2> /dev/null || echo "- - -")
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
