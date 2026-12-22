#!/usr/bin/env bash
# Use the same dependency path as verify.py. Pass its build directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$1"
test -f out/AllResults.olean
export LEAN_PATH="$PWD/out:$LEAN_PATH"
mapfile -t targets <"$here/targets.txt"
lean -j1 --run "$here/Routes.lean" AllResults "${targets[@]}" > routes.txt
python3 -B - "$here" <<'PY'
from pathlib import Path
import sys
root = Path(sys.argv[1])
file = Path('routes.txt')
targets = (root/'targets.txt').read_text().splitlines()
names = {l.split('\t')[0] for l in (root/'modules.tsv').read_text().splitlines()}
seen=[]
used={}
for line in file.read_text().splitlines():
    decl, num, count, *modules = line.split()
    seen.append(decl)
    used[decl] = set(modules)
    if not (0 < int(num) and 0 < int(count) == len(set(modules)) == len(modules)):
        raise ValueError(f'unexpected record for {decl}')
    if not set(modules) <= names:
        raise ValueError(f'out of scope for {decl}')
    print(decl,num,count)
if seen != targets:
    raise ValueError('target order or count differs')

# Check which modules the current proofs reach through their actual
# terms. A different valid proof could have a different dependency set.
links = {
    'Split.actual_entries': 'ZZEntries ZVCompare',
    'Pick.marked_replacement': 'ZZEntries ZZGeneral QBridge QSpecial QUniform',
    'Completions.gap_two': 'ZZEntries NHMatrix QBridge QSpecial QUniform',
    'PrimeSample.intro_theorem': 'ZZEntries QBridge QSpecial QUniform',
    'Signed.half_density': 'PYDensity PYParity',
    'Completions.single_level': 'PYUniform PYDensity PYEvent NHResults',
    'Pick.mixed_rank_and_replacement': 'RZResults ZZGeneral ZZEntries QSpecial',
    'Arc.Smooth.quadrics': 'QUniform QWeighted QWeightedGrid',
    'Pick.curve_variation': 'VLNorm VLVariation RZResults ZZEntries QSpecial'
}
for short, expected in links.items():
    missing = set(expected.split()) - used['FourSelmer.'+short]
    if missing:
        raise ValueError(f'{short}: dependencies changed at {sorted(missing)}')
for decl, deps in used.items():
    if 'PYUniform' in deps and decl != 'FourSelmer.Completions.single_level':
        raise ValueError(f'{decl} now reaches the module defining PerTuple')
PY
