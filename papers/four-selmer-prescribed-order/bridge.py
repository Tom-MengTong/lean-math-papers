"""Make the one deep input to the upstream conversion an explicit parameter."""
from pathlib import Path

src = Path("bombieri-vinogradov/BombieriVinogradov/Assembly/PrimeCountingConversion/Main.lean")
s = src.read_text()
changes = {
    "import BombieriVinogradov.Assembly.WeightedBombieriVinogradov.Main\n": "",
    "theorem weighted_to_prime_counting : Statement := by": """theorem fromWeighted
    (weighted : ∀ theta < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ),
      ∃ C > (0 : ℝ), ∀ {X : ℝ}, 3 ≤ X →
        WeightedBombieriVinogradov.averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) ≤
          C * (X / (Real.log X) ^ A)) : Statement := by""",
    "WeightedBombieriVinogradov.weighted_bombieri_vinogradov": "weighted",
}
for old, new in changes.items():
    assert s.count(old) == 1
    s = s.replace(old, new)
s += "\n#print axioms BombieriVinogradov.PrimeCountingConversion.fromWeighted\n"
Path("FromWeighted.lean").write_text(s)
