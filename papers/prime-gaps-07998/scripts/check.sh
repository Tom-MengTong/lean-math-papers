#!/bin/sh
# Run in place from any working directory.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS
: "${LEAN_NUM_THREADS:=2}"
unset LEAN_PATH
mode="${1:-core}"
case "$mode" in
    core|replay|public|all|fresh) ;;
    *) echo 'Usage: sh scripts/check.sh [core|replay|public|all|fresh]' >&2; exit 2 ;;
esac
lean --version
lake build
lake env lean Audit.lean
if [ "$mode" = replay ] || [ "$mode" = all ]; then
    LEAN_NUM_THREADS=1 lake env leanchecker --verbose PrimeGaps07998
fi
if [ "$mode" = public ] || [ "$mode" = all ] || [ "$mode" = fresh ]; then
    set --
    case "$mode" in
        all) set -- --replay ;;
        fresh) set -- --fresh ;;
    esac
    python3 -B scripts/check_external.py "$@"
fi
