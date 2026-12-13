#!/usr/bin/env python3
"""Compare the public integer nodes to the Lean literals. Run no archive code."""
import hashlib
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile

DIGEST = "0eda2ed55200ba21e7cde5828585a0d9a21b9dc00ea92075a5f9d724e6f962bb"
if len(sys.argv) != 2:
    raise SystemExit("Supply the public v2 supplement ZIP as the only argument")
with ZipFile(sys.argv[1]) as archive:
    raw = archive.read("certificates/witness-gap.json")
if hashlib.sha256(raw).hexdigest() != DIGEST:
    raise SystemExit("Unexpected witness digest")
data = json.loads(raw)
nodes = data["coefficients"]
if (data["m"], data["scale"], data["A"]) != (65, 10**12, "36/11") or \
        len(nodes) != 325 or not all(type(x) is int for x in nodes):
    raise SystemExit("Unexpected data format")
text = (Path(__file__).resolve().parents[1] / "PrimeGaps07998/Nodes.lean").read_text()
entry = re.search(r"def nodes : List ℤ :=\s*(\[[0-9,\s-]*\])", text)
if not entry or json.loads(entry.group(1)) != nodes:
    raise SystemExit("Lean list differs from the fixed attachment")
print(f"{len(nodes)} matching integer nodes, SHA-256 {DIGEST}")
