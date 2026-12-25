#!/usr/bin/env bash
# Run from the directory containing lakefile.toml.
set -euo pipefail
test -f LocalSigns.lean
if command -v sha256sum > /dev/null; then
  sha256sum -c verification/SHA256SUMS
else
  shasum -a 256 -c verification/SHA256SUMS
fi
lake build
mkdir -p .lake
lake env lean Audit.lean > .lake/local-signs-audit.txt
cmp AUDIT.txt .lake/local-signs-audit.txt
lake env lean verification/Probe.lean
lake env lean verification/AllAxioms.lean
lake env leanchecker --fresh LocalSigns
echo 'LocalSigns verification passed.'
