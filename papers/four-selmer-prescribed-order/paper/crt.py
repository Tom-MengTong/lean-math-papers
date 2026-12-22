from pathlib import Path
source = Path("weil-bounds-toolkit/source/rml/weil/crt_and_completion.lean").read_text()
piece = source[source.index("namespace RML.ExpSum.Weil"):source.index("theorem kloostermanUnitSum_prod_primes_le")]
Path("UnitCRT.lean").write_text("import WeilPrime\n\n" + piece +
    "end RML.ExpSum.Weil\n\n#print axioms RML.ExpSum.Weil.norm_kloostermanUnitSum_crt\n")
