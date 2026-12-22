"""Compile the manuscript proof from a fresh source tree, then replay its DAG."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
from graphlib import TopologicalSorter
import json
import os
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PIN = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
TARGET = 'AllResults'
IMPORT = re.compile(r'^(?:(?:public|meta|private|all) +)*import +(?:all +)?([\w.]+)', re.M)
ERRORS = re.compile(r"error:|error\(|uses .sorry.|sorryAx|Lean.ofReduceBool|Lean.trustCompiler")
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir')

def digest(data):
    return sha256(data).hexdigest()

def obj(root, name, suffix):
    return root/'out'/(name.replace('.', '/')+suffix)

def read_sources(generated):
    texts = {}
    hashes = {}
    local = set()
    for line in (HERE/'modules.tsv').read_text().splitlines():
        m, source, sha = line.split('\t')
        if m in texts:
            raise ValueError('duplicate module '+m)
        if source.startswith('@/'):
            f = generated/source[2:]
        else:
            local.add(m)
            f = ROOT/source
        b = f.read_bytes()
        if digest(b) != sha:
            raise ValueError('unexpected source '+str(f))
        texts[m] = b
        hashes[m] = sha
    return texts, hashes, local

def graph(texts):
    graph = {}
    external = set()
    for m, text in texts.items():
        imports = set(IMPORT.findall(text.decode()))
        deps = imports.intersection(texts)
        external.update(imports-deps)
        graph[m] = deps
    for m in external:
        if m.split('.')[0] not in {'Batteries','Mathlib','Lean','Std','Init','TauCeti','CasselsArithmetic','CasselsRelations'}:
            raise ValueError('undeclared dependency '+m)
    # A missing dependency here does not silently turn into an external library.
    order = list(TopologicalSorter(graph).static_order())
    longest = {m:1 for m in texts}
    for m in reversed(order):
        for d in graph[m]:
            longest[d] = max(longest[d], longest[m]+1)
    closure = {TARGET}
    for m in reversed(order):
        if m in closure:
            closure.update(graph[m])
    if closure != set(texts):
        raise ValueError('outside target closure '+str(sorted(set(texts)-closure)))
    return graph, order, longest, external

def artifacts(root, m):
    return {s:digest(obj(root,m,s).read_bytes()) for s in PARTS if obj(root,m,s).is_file()}

def read_ok(root, m, key):
    stamp = root/'state'/(m+'.json')
    if not stamp.is_file():
        return False
    state = json.loads(stamp.read_text())
    return (state['key'] == key and '.olean' in state['objects'] and
            state['objects'] == artifacts(root,m) and
            (root/'logs'/(m+'.log')).is_file() and
            state['log'] == digest((root/'logs'/(m+'.log')).read_bytes()))

def build(root, env, jobs, resume, version, texts, hashes, local, deps, order, longest):
    context = [version, PIN, env['LEAN_PATH']]
    keys = {}
    cached = set()
    for m in order:
        keys[m] = digest(json.dumps(context+[m,hashes[m]]+[keys[d] for d in sorted(deps[m])]).encode())
        path = root/(m.replace('.', '/')+'.lean')
        if resume and deps[m] <= cached and read_ok(root,m,keys[m]):
            if not path.is_file() or path.read_bytes() != texts[m]:
                raise ValueError('changed staged source '+str(path))
            cached.add(m)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(texts[m])
    print(f'{len(order)} modules, {len(cached)} cached, {jobs} concurrent compilers',flush=True)

    def task(m):
        path = m.replace('.', '/')
        target = obj(root,m,'.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        output = root/'logs'/(m+'.log')
        cmd = ['lean','-j2']
        if m not in local:
            cmd += ['-DmaxHeartbeats=900000']
        cmd += ['-o',str(target),path+'.lean']
        start = time.monotonic()
        with output.open('wb') as stream:
            p = subprocess.run(cmd,cwd=root,env=env,stdout=stream,stderr=subprocess.STDOUT)
        b = output.read_bytes()
        log = b.decode(errors='replace')
        if p.returncode or not target.is_file() or ERRORS.search(log):
            raise RuntimeError(f'compiler failed on {m} with exit {p.returncode}\n'+log[-2200:])
        state = {'key': keys[m], 'objects': artifacts(root,m), 'log':digest(b)}
        stamp = root/'state'/(m+'.json')
        stamp.write_text(json.dumps(state, sort_keys=True)+'\n')
        return int(time.monotonic()-start), log.count('warning:')

    remaining = set(order)-cached
    done = set(cached)
    ongoing = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while remaining or ongoing:
            ready = sorted((m for m in remaining if deps[m] <= done),
                           key=lambda m:(-longest[m],m))
            for m in ready[:jobs-len(ongoing)]:
                remaining.remove(m)
                ongoing[pool.submit(task,m)] = m
            if not ongoing:
                raise RuntimeError('no module ready')
            for future in wait(ongoing,return_when=FIRST_COMPLETED)[0]:
                m = ongoing.pop(future)
                seconds, warnings = future.result()
                done.add(m)
                print(f'{len(done):4}/{len(order)} {m} {seconds}s warnings={warnings}',flush=True)
    for m in order:
        if not read_ok(root,m,keys[m]):
            raise ValueError('missing or stale build '+m)

def replay(root, env, texts):
    log = root/'replay.txt'
    cmd = ['lean','-j1','--run',str(ROOT/'bv-port/ReplayInputs.lean'),TARGET]
    with log.open('wb') as out:
        r = subprocess.run(cmd,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    result = log.read_text()
    if r.returncode or not result.endswith(f'complete {len(texts)}\n'):
        raise RuntimeError(result[-1500:])
    names = re.findall(r'^replayed (\S+) \d+$',result,re.M)
    if set(names) != set(texts) or len(names) != len(texts):
        raise ValueError('replay module set mismatch')
    print(result.splitlines()[0], result.splitlines()[-1], sep='\n')

def axioms(root,env,texts):
    log = root/'axioms.txt'
    cmd = ['lean','-j1','--run',str(HERE/'Axioms.lean'),TARGET]
    with log.open('wb') as out:
        r = subprocess.run(cmd,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    result = log.read_text()
    if r.returncode or not result.endswith(f'checked {len(texts)}\n'):
        raise RuntimeError(result[-1500:])
    print(result.strip(),flush=True)

def main():
    p = ArgumentParser()
    p.add_argument('generated',type=Path)
    p.add_argument('scratch',type=Path)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--resume',action='store_true')
    p.add_argument('--graph',action='store_true')
    p.add_argument('--build-only',action='store_true')
    a = p.parse_args()
    texts, hashes, local = read_sources(a.generated.resolve())
    deps, order, longest, ext = graph(texts)
    print('graph',len(texts),'from project',len(local),'direct external imports',len(ext),flush=True)
    if a.graph:
        return
    root = a.scratch.resolve()
    if a.jobs < 1:
        raise ValueError('jobs must be positive')
    if not a.resume and root.exists():
        raise ValueError('use a new scratch path for the first run')
    if a.resume and not (root/'state').is_dir():
        raise ValueError('no previous build')
    version = subprocess.check_output(['lean','--version'], text=True).strip()
    print(version,flush=True)
    if 'version 4.36.0,' not in version:
        raise ValueError('expected Lean 4.36.0')
    head = subprocess.check_output(['git','-C',os.environ['MATHLIB'],'rev-parse','HEAD'],text=True).strip()
    if head != PIN:
        raise ValueError('unexpected mathlib revision')
    paths = [Path(k).resolve() for k in os.environ['LEAN_PATH'].split(os.pathsep) if k]
    if any((k/(m.replace('.','/')+'.olean')).is_file() for m in texts for k in paths):
        raise ValueError('LEAN_PATH contains previous build objects')
    for m in sorted(ext):
        if m.split('.')[0] not in {'Lean','Std','Init'} and not any(
                (k/(m.replace('.','/')+'.olean')).is_file() for k in paths):
            raise ValueError('external module unavailable '+m)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(k) for k in [root/'out']+paths))
    for d in ('logs','state','out'):
        (root/d).mkdir(parents=True,exist_ok=True)
    build(root,env,a.jobs,a.resume,version,texts,hashes,local,deps,order,longest)
    if not a.build_only:
        replay(root,env,texts)
        axioms(root,env,texts)

if __name__ == '__main__':
    main()
