# Sourced by the scripts that measure (run.sh, scale.sh, bench.sh).
#   measure_env ROOT    ROOT: the Massimult checkout
# Ends the script, status 2, where a run could not be a measurement of this machine: no
# client in ROOT, or `$MATRIMA_ENDPOINT` names a service (an https address, as the client
# reads it). A service has one queue for all its accounts, and it charges the run.
measure_env() {
  if [ ! -x "$1/build/exec/LambdaMachine" ]; then
    echo "$0: no client at $1/build/exec/LambdaMachine; MASSIMULT_ROOT names the built Massimult checkout (default: the parent directory)" >&2
    exit 2
  fi
  case "${MATRIMA_ENDPOINT:-}" in
    https://*)
      echo "$0: MATRIMA_ENDPOINT names a service, $MATRIMA_ENDPOINT; a measurement needs an endpoint program of this machine: unset the variable, or name the program in it" >&2
      exit 2 ;;
  esac
}
