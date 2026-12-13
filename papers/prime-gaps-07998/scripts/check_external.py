#!/usr/bin/env python3
"""Rebuild the pinned Lean inputs and check the final prime gap theorems locally.

Run after 'lake build'. Pass --fetch to permit the two public Git downloads.
A pre-populated --workspace can be reused without overwriting either checkout.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
GIT = "/usr/bin/git" if sys.platform == "darwin" else "git"
REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
ZREV = "6bb031d7ecd6f25331359cd20e5d4333f389da9b"
MREV = "d13f23b723b8a846827a245b89c10fc7d3f11612"
LEAN_REV = "5045d0056413266e57c625dcd7c365b10e377c52"
SPARSE = ["lean/OAI/" + part for part in (
    "NumberTheory/ExtendedRiemannHypothesis", "NumberTheory/Transcendence",
    "LinearAlgebra/SpectralBooks", "Analysis/AffineBernstein", "Probability/Perceptron")]
# Proof syntax and renamed lemmas only. Both sides of each edit are pinned.
ADAPT = {
    "Analytic/RectangleLogDeriv.lean": (
        "6606f32e30fe5f7a5c0660e2c9ecb8bb041144e52b090fe880d2c0e4734f5755",
        "e106d2c8a3bb7f69b8e8d1ca3e64351eaea3deffb59195afb49a0b7fda7201e9",
        [(257, "rw [", "erw ["), (321, "rw [", "erw [")]),
    "FromPNTPlus/StrongPNTPrefix.lean": (
        "ce842f7e65f1764273f3ff331f4218a0ed94688f36e28c7e4b5bf1f05c5af180",
        "b5db2fe1c2507f7eb2e516216cd83adf5d2ac36d59a997d19ed3aceef152be12",
        [(364, "Finset.prod_le_prod", "Finset.prod_le_prod₀"),
         (469, "Finset.prod_le_prod", "Finset.prod_le_prod₀")]),
    "WeilEF/GammaRBracket.lean": (
        "3b9d237b07e090f4f25cd11a2b54a74ae0fd561779511b55dd2763691d427c24",
        "bcd59800c715c7ab39f9304db9c190d9129baaabb3492252d3656b19dbc3088c",
        [(82, "rw [", "erw [")]),
    "WeilEF/Landau.lean": (
        "f1f4ac5dffd80092c8e27481e3cd177b2c83937125130c16b1ee56d31c4d89fb",
        "cf0806ce29ba5ddfc69990a1235e57eb2013d362470e948062d30e273f6375d7",
        [(79, "logDeriv_prod", "logDeriv_fun_prod"),
         (165, "Finset.prod_le_prod", "Finset.prod_le_prod₀"),
         (200, "Finset.prod_le_one", "Finset.prod_le_one₀")]),
}


def ensure(ok, msg):
    if not ok:
        raise SystemExit(msg)


def run(cwd, *args, capture=False, env=None):
    out = subprocess.run(args, cwd=cwd, text=True, env=env,
                         stdout=subprocess.PIPE if capture else None)
    if out.returncode:
        if capture and out.stdout:
            print(out.stdout, file=sys.stderr)
        out.check_returncode()
    return out.stdout.strip() if capture else None


def git(cwd, *args):
    return run(cwd, GIT, *args, capture=True)


def checkout(folder, remote, rev, folders, fetch):
    if not folder.exists():
        ensure(fetch, f"Missing {folder}. Supply --fetch to download the pinned source.")
        print(f"Fetching {remote} at {rev}", flush=True)
        folder.mkdir(parents=True)
        git(folder, "init", "-q")
        git(folder, "remote", "add", "origin", remote)
        git(folder, "sparse-checkout", "init", "--cone")
        git(folder, "sparse-checkout", "set", *folders)
        git(folder, "fetch", "--depth=1", "--no-tags", "--filter=blob:none", "origin", rev)
        git(folder, "checkout", "--detach", rev)
    ensure(git(folder, "rev-parse", "HEAD") == rev, f"Unexpected revision in {folder}")
    ensure(not git(folder, "status", "--porcelain", "--untracked-files=all"),
           f"Dirty upstream checkout {folder}")
    for item in folders:
        ensure((folder / item).is_dir(), f"Missing sparse path {folder / item}")
    print(f"Checked {folder.name} at {rev}", flush=True)


def put(path, data):
    """Zero overwrite of existing sources, including compatibility copies."""
    if path.exists():
        ensure(not path.is_symlink() and path.read_bytes() == data,
               f"Conflicting local data at {path}. Use a fresh --workspace.")
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as output:
        output.write(data)


def link(path, target):
    if path.exists() or path.is_symlink():
        ensure(path.resolve() == target.resolve(), f"Different source at {path}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.symlink_to(os.path.relpath(target, path.parent), target_is_directory=True)


def adapted_copy(source, dest):
    edits = set()
    files = set()
    for original in sorted(source.rglob("*.lean")):
        ensure(not original.is_symlink(), f"Unexpected symlink {original}")
        name = original.relative_to(source).as_posix()
        data = original.read_bytes()
        if name in ADAPT:
            pre, post, changes = ADAPT[name]
            ensure(hashlib.sha256(data).hexdigest() == pre, f"Source digest mismatch {name}")
            lines = data.decode().splitlines(keepends=True)
            for line, old, new in changes:
                lines[line - 1] = lines[line - 1].replace(old, new, 1)
            data = "".join(lines).encode()
            ensure(hashlib.sha256(data).hexdigest() == post, f"Patched digest mismatch {name}")
            edits.add(name)
        put(dest / name, data)
        files.add(name)
    ensure(edits == set(ADAPT), "Some expected files were not processed")
    ensure({p.relative_to(dest).as_posix() for p in dest.rglob("*.lean")} == files,
           "Extra Lean files in compatibility copy")
    nchanges = sum(len(changes) for _, _, changes in ADAPT.values())
    print(f"Checked {len(files)} Zeta23 sources, {nchanges} edits in {len(edits)} files.",
          flush=True)


def prepare(root, fetch):
    ensure(LEAN_REV in run(ROOT, "lean", "--version", capture=True), "Unexpected Lean version")
    packages = ROOT / ".lake/packages"
    manifest = (ROOT / "lake-manifest.json").read_bytes()
    spec = json.loads(manifest)
    ensure(spec["name"] == "primegaps07998", "Unexpected local package")
    ensure(any(p["name"] == "mathlib" and p["rev"] == MREV for p in spec["packages"]),
           "Unexpected Mathlib pin")
    for dep in spec["packages"]:
        folder = packages / dep["name"]
        ensure(git(folder, "rev-parse", "HEAD") == dep["rev"],
               f"Unexpected revision for {dep['name']}")
        ensure(not git(folder, "status", "--porcelain", "--untracked-files=all"),
               f"Modified dependency {dep['name']}")
    print(f"Checked all {len(spec['packages'])} pinned Lake dependencies.", flush=True)
    checkout(root / "OAI", "https://github.com/openai/math.git", REV, SPARSE, fetch)
    checkout(root / "formal-math", "https://github.com/anthropics/formal-math.git",
             ZREV, ["zeta23"], fetch)
    bridge = root / "bridge"
    put(bridge / "lakefile.toml", (ROOT / "Integration/bridge.toml").read_bytes())
    put(bridge / "lean-toolchain", (ROOT / "lean-toolchain").read_bytes())
    put(bridge / "lake-manifest.json",
        manifest.replace(b'"name": "primegaps07998"', b'"name": "localbridge"'))
    link(bridge / ".lake/packages", packages)
    link(bridge / "OAI", root / "OAI/lean/OAI")
    adapted_copy(root / "formal-math/zeta23/Zeta23", bridge / "Zeta23")
    return bridge


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=ROOT / ".lake/public-inputs")
    parser.add_argument("--fetch", action="store_true")
    steps = parser.add_mutually_exclusive_group()
    steps.add_argument("--prepare-only", action="store_true")
    steps.add_argument("--replay", action="store_true", help="replay the four integration modules")
    steps.add_argument("--fresh", action="store_true", help="replay the final module and imports from scratch")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    os.environ.pop("LEAN_PATH", None)
    bridge = prepare(args.workspace.resolve(), args.fetch)
    if args.prepare_only:
        print("Preparation only. No Lean compilation was run.")
        return
    run(ROOT, "lake", "build", "PrimeGaps07998.Reduction", "PrimeGaps07998.SampleEstimate",
        "PrimeGaps07998.CrossProof", "PrimeGaps07998.ResidualProof", "PrimeGaps07998.Vertical",
        "PrimeGaps07998.WingProof", "PrimeGaps07998.ShortPrimes",
        "PrimeGaps07998.InsertionProof", "PrimeGaps07998.UnitReduction",
        "PrimeGaps07998.UnitProved",
        "PrimeGaps07998.OuterReduction", "PrimeGaps07998.OuterProved")
    run(bridge, "lake", "build", "Zeta23.WeilEF.Main", "Zeta23.Statement.SeamClosed")
    run(bridge, "lake", "build", "OAI.NumberTheory.ExtendedRiemannHypothesis.Main")
    output = ROOT / ".lake/build/lib/lean/Integration"
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(bridge / ".lake/build/lib/lean"))
    for module in ("WeilUnderRH", "Gamma", "Digamma", "Verified"):
        report = run(ROOT, "lake", "env", "lean", "-o", str(output / f"{module}.olean"),
                     f"Integration/{module}.lean", env=env, capture=True)
        if report:
            print(report, flush=True)
        if module == "Verified":
            for name in ("ordinaryRH", "realWeil", "reductionWithPublicInputs",
                         "reductionWithPolygon", "reductionWithMoving", "reductionAfterCross",
                         "reductionWithSamples", "reductionAfterWitness", "reductionAfterSmoothing",
                         "residualProved", "reductionAfterResidual", "positiveFormula",
                         "outerBoundOfShort", "reductionAfterWings", "reductionToShortIntervals",
                         "reductionToSignedFloors", "reductionWithLinearSieve",
                         "reductionToTail", "reductionToTailAndSieve",
                         "reductionToUnit", "reductionToUnitAndSieve",
                         "outerProved", "reductionToUnitOnly",
                         "gapProved", "consecutivePrimeGaps", "primeInShortInterval",
                         "eventuallyConsecutive"):
                match = re.search(r"'PrimeGaps\." + name + r"' depends on axioms:\s*\[([^\]]*)\]",
                                  report)
                ensure(match and set(map(str.strip, match.group(1).split(","))) ==
                       {"propext", "Classical.choice", "Quot.sound"}, f"Check axioms for {name}")
    print("All four final declarations use only propext, Classical.choice and Quot.sound.", flush=True)
    if args.replay or args.fresh:
        target = ("--fresh", "Integration.Verified") if args.fresh else ("Integration",)
        run(ROOT, "lake", "env", "leanchecker", "--verbose", *target,
            env=dict(env, LEAN_NUM_THREADS="1"))
        print("Kernel replay passed:", *target, flush=True)


if __name__ == "__main__":
    main()
