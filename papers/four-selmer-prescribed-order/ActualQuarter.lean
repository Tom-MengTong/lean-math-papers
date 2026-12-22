import BombieriVinogradov.Definitions.Statement
import Mathlib.Tactic.NormNum

open Finset Nat Real

/-- This adapter takes BV as an explicit hypothesis. -/
theorem atQuarter (h : BombieriVinogradov) :
    ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
      ∑ q ∈ Icc (1 : ℕ) ⌊x ^ (1 / 4 : ℝ)⌋₊,
        ⨆ a : (ZMod q)ˣ,
          |((Real.primeCountingZMod x q a : ℝ) - pi x / q.totient : ℝ)| ≤
            c * x / x.log ^ A :=
  h (1 / 4) (by norm_num)

#print axioms atQuarter
