"""Keep the prime bound and its dependencies. Omit the subsequent CRT results."""
from pathlib import Path

source = Path("Weil.lean")
src = source.read_text()
for var in ("i", "k"):
    old = f"| h {var} ih =>"
    assert src.count(old) == 1
    src = src.replace(old, f"| ind {var} ih =>")
cuts = [
    "rml.carlitz.dickson_finite_algebra",
    "rml.carlitz.newton_index",
    "rml.stepanov.finite_sum",
    "rml.weil.crt_and_completion",
]
idx = [0] + [src.index("-- " + x + "\n") for x in cuts]
names = ["WeilA", "WeilB", "WeilC", "WeilPrime"]
for i, name in enumerate(names):
    body = src[idx[i]:idx[i + 1]]
    if i:
        body = "import " + names[i - 1] + "\n" + body
    Path(name + ".lean").write_text(body)
source.unlink()
