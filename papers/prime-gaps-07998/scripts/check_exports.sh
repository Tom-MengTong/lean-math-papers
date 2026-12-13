#!/bin/sh
# Additional offline checks. First run scripts/check.sh public (or all).
# Put lean4export, con-leche and nanoda_bin on PATH. Never import the
# standalone statements into the proof or the proof into the statements.
# The separate Apply.lean client can import both, without any export tools.
set -eu
cd "$(dirname "$0")/.."
root="$PWD"
out="$root/.lake/export-check"
unset LEAN_PATH
export LEAN_NUM_THREADS=1
mode="${1:-all}"
case "$mode" in
    apply|export|compare|verify|all) ;;
    *) echo 'Usage: sh scripts/check_exports.sh [apply|export|compare|verify|all]' >&2; exit 2 ;;
esac

if [ "$mode" = apply ] || [ "$mode" = export ] || [ "$mode" = all ]; then
    ws="$root/.lake/public-inputs"
    test -s .lake/build/lib/lean/Integration/Verified.olean || {
        echo 'Build the complete proof with sh scripts/check.sh public first.' >&2
        exit 1
    }
    python3 -B scripts/check_external.py --prepare-only --workspace "$ws"
    mkdir -p "$out/Checks"
    lake env lean -o "$out/Checks/Statement.olean" Checks/Statement.lean
fi
if [ "$mode" = apply ] || [ "$mode" = all ]; then
    LEAN_PATH="$out:$ws/bridge/.lake/build/lib/lean" lake env lean Checks/Apply.lean
    echo 'Lean accepted all three direct applications to the standalone statements.'
fi
if [ "$mode" = export ] || [ "$mode" = all ]; then
    tool="$(command -v lean4export)" || { echo 'Place lean4export on PATH.' >&2; exit 1; }
    LEAN_PATH="$out" lake env "$tool" Checks.Statement -- \
        PaperStatement.consecutivePrimeGaps PaperStatement.primeInShortInterval \
        PaperStatement.eventuallyConsecutive > "$out/statement.ndjson.new"
    mv "$out/statement.ndjson.new" "$out/statement.ndjson"
    LEAN_PATH="$ws/bridge/.lake/build/lib/lean" lake env "$tool" Integration.Verified -- \
        PrimeGaps.consecutivePrimeGaps PrimeGaps.primeInShortInterval \
        PrimeGaps.eventuallyConsecutive PrimeGaps.gapProved > "$out/solution.ndjson.new"
    mv "$out/solution.ndjson.new" "$out/solution.ndjson"
    (cd "$out" && shasum -a 256 statement.ndjson solution.ndjson)
fi
if [ "$mode" = compare ] || [ "$mode" = all ]; then
    python3 -B Checks/compare.py "$out/statement.ndjson" "$out/solution.ndjson"
fi
if [ "$mode" = verify ] || [ "$mode" = all ]; then
    command -v con-leche >/dev/null && command -v nanoda_bin >/dev/null || {
        echo 'Place con-leche and nanoda_bin on PATH.' >&2
        exit 1
    }
    cd "$out"
    con-leche --verified --jobs=3 --progress=50000 solution.ndjson
    echo 'con-leche exit 0'
    nanoda_bin "$root/Checks/nanoda.json"
    echo 'nanoda_bin exit 0'
fi
