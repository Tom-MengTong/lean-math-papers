#!/usr/bin/env bash
# Build the library and check the assumptions printed for each exported result.
set -euo pipefail
cd "$(dirname "$0")"
lake build
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean Audit.lean | tee "$out"
expected=$(grep -c '^#print axioms ' Audit.lean)
actual=$(grep -Ec "^'CasselsRelations[.].*' (does not depend on any axioms|depends on axioms: \\[propext, Classical.choice, Quot.sound\\])$" "$out")
if [[ "$expected" != "$actual" ]]; then
  echo "Unexpected dependencies in the $expected audit queries" >&2
  exit 1
fi
echo "Checked $actual axiom reports"
if [[ "${1:-}" == "--replay" ]]; then
  # The root file just imports the modules. Use a separate process per
  # proof module to avoid a crash during combined replay on Lean 4.36.0.
  lake env bash -euc '
    for path in CasselsRelations/*.lean; do
      name=${path##*/}
      LEAN_NUM_THREADS=1 leanchecker --verbose "CasselsRelations.${name%.lean}"
    done
  '
fi
