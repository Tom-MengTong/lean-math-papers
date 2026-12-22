"""Generate the two source closures in dependency order for these pins only."""
from pathlib import Path
import re


def bundle(root, entry, name, decl):
    seen = set()
    bodies = []
    imports = set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        s = (Path(root) / (m.replace(".", "/") + ".lean")).read_text()
        for dep in re.findall(r"^import (\S+)", s, re.M):
            if dep.startswith("Mathlib."):
                imports.add(dep)
            elif dep == "Mathlib":
                imports.add("Mathlib.Tactic")
            else:
                visit(dep)
        s = re.sub(r"^import .*$", "", s, flags=re.M)
        if name == "Sieve" and re.search(r"^noncomputable section$", s, re.M):
            s += "\nend\n"
        bodies.append(f"\n-- {m}\nsection\n{s}\nend\n")

    visit(entry)
    full = "".join("import " + i + "\n" for i in sorted(imports))
    full += "".join(bodies) + "\n#print axioms " + decl + "\n"
    Path(name + ".lean").write_text(full)
    print(name, len(bodies), len(full.splitlines()))


bundle("QuadraticLargeSieve", "QuadraticLargeSieve", "Sieve",
       "QuadraticLargeSieve.quadratic_large_sieve")
bundle("weil-bounds-toolkit/source", "rml.weil.contracts", "Weil",
       "RML.ExpSum.Weil.squarefreeUnitNumerator_bound")
