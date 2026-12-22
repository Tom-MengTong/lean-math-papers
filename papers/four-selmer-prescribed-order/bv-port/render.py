"""Assemble the full pinned BV proof graph in a scratch checkout."""
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
BV = Path("bombieri-vinogradov")
IMPORT = re.compile(r"^import +([\w.]+)", re.M)
KEEP = {"BombieriVinogradov.Definitions.Statement", "BombieriVinogradov.Definitions.PrimeCounting"}


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()


def read(name):
    return (BV / (name.replace(".", "/") + ".lean")).read_text()


def bundles():
    graph = {}

    def local(name):
        return (name.startswith("BombieriVinogradov.") or name == "Solution") and name not in KEEP

    def visit(name):
        if name in graph or not local(name):
            return
        graph[name] = {x for x in IMPORT.findall(read(name))
                       if x.split(".")[0] in {"BombieriVinogradov", "PrimeNumberTheoremAnd",
                                               "Robin1984", "Architect"}}
        for dep in graph[name]:
            visit(dep)

    visit("Solution")

    @lru_cache(None)
    def external(m):
        return frozenset().union(*(external(x) if local(x) else [x] for x in graph[m]))

    @lru_cache(None)
    def dependencies(m):
        return frozenset().union(*(dependencies(x) | {x} for x in graph[m] if local(x)))

    ordered = sorted(graph, key=lambda m: (len(external(m)), sorted(external(m)),
                                            len(dependencies(m)), m))
    chunks = [[]]
    block = {}
    n = 0
    for m in ordered:
        if n > 1850 or (n > 200 and external(m) and not external(chunks[-1][-1])):
            chunks.append([])
            n = 0
        chunks[-1].append(m)
        n += len(read(m).splitlines())
        block[m] = f"Block{len(chunks):02}"
    for chunk in chunks:
        name = block[chunk[0]]
        imports = set()
        bodies = []
        for m in chunk:
            text = read(m)
            imports.update(block.get(x, x) for x in IMPORT.findall(text))
            text = re.sub(r"^import +.*$", "", text, flags=re.M)
            scopes = len(re.findall(r"^namespace\b", text, re.M))
            ends = len(re.findall(r"^end\b", text, re.M))
            sections = len(re.findall(r"^noncomputable section", text, re.M))
            assert ends in (scopes, scopes + sections)
            bodies.append(f"\n-- {m}\nsection\n{text}\n" + "end\n" * (1 + scopes + sections - ends))
        imports.discard(name)
        result = "".join(f"import {x}\n" for x in sorted(imports)) + "".join(bodies)
        yield name, chunk, result


def patched(text, info):
    if sha(text) != info["before"]:
        raise ValueError("unexpected input digest")
    lines = text.splitlines(keepends=True)
    for start, before, after in reversed(info["changes"]):
        if lines[start:start + len(before)] != before:
            raise ValueError(f"unexpected old text at line {start + 1}")
        lines[start:start + len(before)] = after
    result = "".join(lines)
    if sha(result) != info["after"]:
        raise ValueError("unexpected output digest")
    return result


def schur_trial(text):
    # Only the original SmoothMajorant file and the import list of its batch.
    lines = text.splitlines(keepends=True)
    if 'SmoothMajorant' not in lines[327]:
        raise ValueError('unexpected module boundary')
    for i in (436, 451):
        if lines[i - 1].strip() != 'congr 1':
            raise ValueError(f'unexpected congruence at line {i}')
        lines[i - 1] = lines[i - 1].replace('congr 1', 'apply congrArg (fun z : ℝ => (N:ℝ) * z)')
    result = ''.join(lines[:53] + lines[327:628])
    result += '#print axioms BombieriVinogradov.LargeSieve.fareyDoubledWindowEnergy\n'
    if sha(result) != "426d3f6dd04f34b5480fb7cffa6361c4c87869948c3b99a5a0451e09f6686b0d":
        raise ValueError('Schur trial digest mismatch')
    return result


def main():
    pins = (HERE.parent / "sources.tsv").read_text().splitlines()
    for line in pins:
        repo, rev = line.split()
        if Path(repo).name == BV.name:
            actual = subprocess.check_output(["git", "-C", BV, "rev-parse", "HEAD"], text=True)
            if actual.strip() != rev:
                raise ValueError("unexpected BV source revision")
    manifest = json.loads((HERE / "blocks.json").read_text())
    folder = Path("bv-batches")
    folder.mkdir(exist_ok=True)
    built = {}
    for name, chunk, text in bundles():
        if name == "Block11":
            (folder / "SchurTrial.lean").write_text(schur_trial(text))
        if name not in manifest:
            raise ValueError(f"untracked batch {name}")
        result = patched(text, manifest[name])
        if re.search(r"^\s*(?:axiom\b|.*\b(?:sorry|admit|native_decide)\b)", result, re.M):
            raise ValueError(f"inspect {name} for placeholders or trusted reductions")
        (folder / f"{name}.lean").write_text(result)
        built[name] = chunk
        print(name, len(chunk), sha(result))
    modules = [item for values in built.values() for item in values]
    if len(modules) != 818 or len(set(modules)) != 818 or "Solution" not in modules:
        raise ValueError("incomplete Solution graph")
    if built.keys() != manifest.keys():
        raise ValueError("missing batch")
    (folder / "modules.json").write_text(json.dumps(built, indent=2) + "\n")


if __name__ == "__main__":
    main()
