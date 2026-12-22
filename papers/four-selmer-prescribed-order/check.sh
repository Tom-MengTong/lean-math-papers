#!/usr/bin/env bash
# Run from a git checkout. Use an empty, newly created scratch directory.
set -euo pipefail
cd "$(dirname "$0")"
pkg=$PWD
export CTBASE
CTBASE=$(cd ../universal-cassels-relations && pwd)
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(cat lean-toolchain)
export MATHLIB="$CTBASE/arithmetic-lean/.lake/packages/mathlib"
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--prepared" ) ]]; then
    echo "usage: bash check.sh [--prepared]" >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/four-selmer.XXXXXXXX")
work=$(cd "$work" && pwd)
echo "Scratch directory $work"
if [[ $# -eq 0 ]]; then
    for dir in formalization arithmetic-lean; do
        (cd "$CTBASE/$dir" && lake exe cache get && lake build)
    done
fi
# Resolve Lake's relative paths before leaving its project directory.
lp=$(cd "$CTBASE/arithmetic-lean" && lake env python3 -c '
import os
print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
export LEAN_PATH="$lp"
if [[ -n "${CHECKOUTS:-}" ]]; then
    repos=$(cd "$CHECKOUTS" && pwd)
else
    repos="$work/repos"
    mkdir "$repos"
    (cd "$repos" && bash "$pkg/fetch.sh")
fi
python3 -B verification/prepare.py "$repos" "$work/generated"
python3 -B verification/base.py "$work/tau"
export LEAN_PATH="$work/tau:$CTBASE/formalization/.lake/build/lib/lean:$CTBASE/arithmetic-lean/.lake/build/lib/lean:$lp"
python3 -B verification/verify.py "$work/generated" "$work/build" --jobs "${JOBS:-2}"
bash verification/trace.sh "$work/build"
diff -u verification/entrypoints.txt "$work/build/logs/AllResults.log"
