#!/usr/bin/env bash
# Build the library and check the assumptions printed for each exported result.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# > 1 )) || [[ "${1:-}" != "" && "$1" != "--bulk" && "$1" != "--replay" ]]; then
  echo "Usage: ./check.sh [--bulk|--replay]" >&2
  exit 2
fi
lake build
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean Audit.lean | tee "$out"
expected=$(grep -c '^#print axioms ' Audit.lean)
actual=$(grep -Ec "^'CasselsRelations[.].*' (does not depend on any axioms|depends on axioms: \\[propext(, (Classical[.]choice, )?Quot[.]sound)?\\])$" "$out")
if [[ "$expected" != "$actual" ]]; then
  echo "Unexpected dependencies in the $expected audit queries" >&2
  exit 1
fi
echo "Checked $actual axiom reports"
if [[ "${1:-}" == "--bulk" ]]; then
  # Load only external dependencies, then add local declarations through
  # Lean's kernel replay API in dependency order.
  lake env lean -j1 --run scripts/Replay.lean CasselsArithmetic
elif [[ "${1:-}" == "--replay" ]]; then
  # The root file just imports the modules. Use a separate process per
  # proof module to avoid a crash during combined replay on Lean 4.36.0.
  lake env bash -euc '
    for path in CasselsArithmetic/*.lean; do
      name=${path##*/}
      LEAN_NUM_THREADS=1 leanchecker --verbose "CasselsArithmetic.${name%.lean}"
    done
  '
fi
