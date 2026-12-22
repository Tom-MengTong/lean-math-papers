"""Check the pinned curve libraries and prepare a single TauCeti search root."""
import argparse
import os
from pathlib import Path
import re
import subprocess
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
REV = 'd91980bdc255e6e50506be147ad9bcb88eb9fcc0'
TREES = {
    'formalization/CasselsRelations': 'cf484b0643c1e439331695a1dd9361c84b2a97ad',
    'arithmetic-lean/CasselsArithmetic': 'b80b7ad79387ccd29fae41263c91b42151535d28',
}
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
REL = 'papers/universal-cassels-relations'
DEPS = re.compile(r'^(?:(?:public|meta|private|all) +)*import +(?:all +)?(TauCeti\.[\w.]+)',re.M)
PARTS = ['.olean','.olean.private','.olean.server','.ir']

def git(directory, *args):
    return subprocess.check_output(['git','-C',directory,*args],text=True).strip()

def paths():
    base = Path(os.environ['CTBASE']).resolve()
    arith = base/'arithmetic-lean'
    tau = arith/'.lake/packages/TauCeti'
    formal = base/'formalization/.lake/build/lib/lean'
    if git(Path(os.environ['MATHLIB']),'rev-parse','HEAD') != MATHLIB:
        raise ValueError('wrong mathlib revision')
    if git(tau,'rev-parse','HEAD') != REV:
        raise ValueError('wrong TauCeti revision')
    if 'version 4.36.0,' not in subprocess.check_output(['lean','--version'],text=True):
        raise ValueError('expected Lean 4.36.0')
    for directory, rels in [(tau,['TauCeti']), (base,
            ['arithmetic-lean/CasselsArithmetic','formalization/CasselsRelations'])]:
        for rel in rels:
            if git(directory,'status','--porcelain','--',rel):
                raise ValueError('modified sources at '+str(directory/rel))
            if directory == base and git(base,'rev-parse','HEAD:'+REL+'/'+rel) != TREES[rel]:
                raise ValueError('unexpected source tree '+rel)
    compiled = arith/'.lake/build/lib/lean'
    if not (compiled/'CasselsArithmetic/AbsolutePair.olean').is_file() or not (
            formal/'CasselsRelations/Symbols.olean').is_file():
        raise ValueError('build the two companion libraries first')
    return tau, tau/'.lake/build/lib/lean', formal, compiled

def stage(tau, lib, out, existing):
    def available(root, m):
        return (root/(m.replace('.','/')+'.olean')).is_file()
    # A reader may have compiled fewer unrelated TauCeti files than
    # the original workstation. Include every direct import, even ones
    # that happened to be in our base library before this experiment.
    wanted = set((HERE/'tau-extra.txt').read_text().split())
    for row in (HERE/'modules.tsv').read_text().splitlines():
        _, src, _ = row.split('\t')
        if not src.startswith('@/'):
            wanted.update(DEPS.findall((HERE.parent/src).read_text()))
    todo = set(wanted)
    if not existing:
        out.mkdir()
        for file in (lib/'TauCeti').rglob('*.olean'):
            dest = out/file.relative_to(lib)
            dest.parent.mkdir(exist_ok=True,parents=True)
            for suffix in PARTS:
                src = file.with_suffix(suffix)
                if src.is_file():
                    dest.with_suffix(suffix).symlink_to(src)
    deps = {}
    while todo:
        m = todo.pop()
        if m in deps or available(out,m):
            continue
        if existing:
            raise ValueError('missing module '+m)
        rel = Path(m.replace('.','/')+'.lean')
        s = (tau/rel).read_text()
        (out/rel).parent.mkdir(parents=True,exist_ok=True)
        (out/rel).write_text(s)
        deps[m] = {d for d in DEPS.findall(s) if not available(out,d)}
        todo.update(deps[m])
    env = dict(os.environ, LEAN_PATH=str(out)+os.pathsep+os.environ['LEAN_PATH'])
    for m in TopologicalSorter(deps).static_order():
        name = m.replace('.','/')
        print('building',m,flush=True)
        subprocess.run(['lean','-j2','-o',name+'.olean',name+'.lean'],cwd=out,check=True,env=env)
    missing = {m for m in wanted if not available(out,m)}
    if missing:
        raise ValueError('incomplete upstream build: '+str(sorted(missing)))
    print(f'{len(deps)} additional modules built')

def main():
    p = argparse.ArgumentParser()
    p.add_argument('search_root',type=Path)
    p.add_argument('--existing',action='store_true')
    a = p.parse_args()
    tau, lib, formal, compiled = paths()
    target = a.search_root.resolve()
    stage(tau,lib,target,a.existing)
    print('Put these three roots before mathlib and its packages, in order:')
    print(os.pathsep.join(str(f) for f in (target,formal,compiled)))

if __name__ == '__main__':
    main()
