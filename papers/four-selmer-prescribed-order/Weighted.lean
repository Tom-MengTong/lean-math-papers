import Joint
import FromWeighted

open BombieriVinogradov Finset Real

/-- Check that the upstream conversion actually feeds our interval estimate. -/
theorem intervalFromWeighted
    (weighted : ∀ theta < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ),
      ∃ C > (0 : ℝ), ∀ {X : ℝ}, 3 ≤ X →
        WeightedBombieriVinogradov.averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) ≤
          C * (X / (Real.log X) ^ A))
    (A : ℝ) (hA : 1 ≤ A) :
    ∃ c > (0 : ℝ), ∀ x y : ℝ, 3 ≤ x → 3 ≤ y → ∀ s : Finset ℕ,
      s ⊆ Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊ → s ⊆ Icc 1 ⌊y ^ (1 / 4 : ℝ)⌋₊ →
      (∑ q ∈ s, ⨆ a : (ZMod q)ˣ,
        |((Real.primeCountingZMod x q a : ℝ) - Real.primeCountingZMod y q a) -
          (pi x - pi y) / q.totient|) ≤ c * x / x.log ^ A + c * y / y.log ^ A :=
  intervalInput (PrimeCountingConversion.fromWeighted weighted) A hA

#check intervalFromWeighted
#print axioms intervalFromWeighted
