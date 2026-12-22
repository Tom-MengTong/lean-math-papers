"""Generate only the pinned upstream sources required by the integrated proof.

The six input checkouts are read-only. Use their committed blobs for the
three conversion edits and all PNT modules, even after earlier experiments.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / 'bv-port'))
from render import patched

def hash_bytes(b):
    return sha256(b).hexdigest()

def run(root, script):
    subprocess.run([sys.executable, '-B', str(ROOT / script)], cwd=root, check=True)

def prepare(checkouts, dst):
    pins = {Path(r).name: c for r, c in
            (s.split() for s in (ROOT / 'sources.tsv').read_text().splitlines())}
    for r, c in pins.items():
        got = subprocess.check_output(
            ['git', '-C', checkouts/r, 'rev-parse', 'HEAD'], text=True).strip()
        if c != got:
            raise ValueError(f'unexpected revision of {r}')
    dst.mkdir()
    # Use the same bundler and source order as the individual tests.
    for r in ('QuadraticLargeSieve', 'weil-bounds-toolkit', 'bombieri-vinogradov'):
        (dst/r).symlink_to(checkouts/r, target_is_directory=True)
    for s in ('bundle.py', 'split.py', 'paper/crt.py', 'bridge.py', 'bv-port/render.py'):
        run(dst, s)
    for f in (dst/'bv-batches').glob('Block*.lean'):
        (dst/f.name).write_bytes(f.read_bytes())
    # The changes below are precisely mixed-rank/prepare-bv.sh.
    f = dst/'FromWeighted.lean'
    f.write_text(f.read_text()
        .replace('import BombieriVinogradov.Assembly.PrimeCountingConversion.Average\n',
                 'import Block19\n')
        .replace('import BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerGlobal\n',
                 'import Block10\n'))
    old = (checkouts/'oldorig').read_bytes()
    if hash_bytes(old) != '97be47e7235bf64079129748fa9ebfb9e9cb7e740202764233ab941715d6c1f8':
        raise ValueError('unexpected LinearCombinationPrime')
    (dst/'LegacyCombination.lean').write_bytes(old + b'\n')

    def committed(path):
        repo, name = path.split('/', 1)
        return subprocess.check_output(
            ['git', '-C', checkouts/repo, 'show', pins[repo]+':'+name]).decode()
    for m in ('PrimeCounting', 'Statement'):
        rel = 'BombieriVinogradov/Definitions/'+m+'.lean'
        (dst/rel).parent.mkdir(exist_ok=True, parents=True)
        (dst/rel).write_text(committed('bombieri-vinogradov/'+rel))
    edits = json.loads((ROOT/'bv-port/pnt.json').read_text())
    for line in (ROOT/'bv-port/pnt.tsv').read_text().splitlines():
        name, path, digest = line.split('\t')
        s = committed(path)
        # test.sh diagnose, bv and conversion, without the negative tests.
        if name == 'PrimeNumberTheoremAnd.Defs':
            s = s.replace('module\n', 'module\npublic import Mathlib.Analysis.SpecialFunctions.Log.Deriv\n', 1)
        if name.endswith('.ValueDistribution.LogCounting.Growth'):
            s = s.replace('Integrability.LogMeromorphic', 'Integrability.Log')
        if name.endswith('.Tactic.AdditiveCombination'):
            s = s.replace('import Mathlib.Tactic.LinearCombinationPrime', 'import LegacyCombination')
        if path in edits:
            s = patched(s, edits.pop(path))
        if hash_bytes(s.encode()) != digest:
            raise ValueError('unexpected converted file '+name)
        target = dst/(name.replace('.', '/')+'.lean')
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(s)
    if edits:
        raise ValueError('unused edits')
    verified = 0
    for line in (ROOT/'verification/modules.tsv').read_text().splitlines():
        name, path, digest = line.split('\t')
        if path.startswith('@/'):
            if hash_bytes((dst/path[2:]).read_bytes()) != digest:
                raise ValueError('source mismatch '+name)
            verified += 1
    print(f'Generated and checked {verified} upstream modules.')

if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: prepare.py CHECKOUTS NEW_GENERATED_DIR')
    prepare(*(Path(d).resolve() for d in sys.argv[1:]))
