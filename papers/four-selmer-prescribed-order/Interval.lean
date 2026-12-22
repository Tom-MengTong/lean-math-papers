import ActualQuarter
import Mathlib.Tactic.Ring

open Finset Real BombieriVinogradov

noncomputable def classError (x : ℝ) (q : ℕ) (a : (ZMod q)ˣ) : ℝ :=
  Real.primeCountingZMod x q a - pi x / q.totient

private theorem majorant (x : ℝ) (q : ℕ) (hq : 1 ≤ q) (a : (ZMod q)ˣ) :
    |classError x q a| ≤ maxPrimeDiscrepancy x q := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  exact le_ciSup (Set.finite_range (primeDiscrepancy x q)).bddAbove a

private theorem restrictModuli (x : ℝ) (s : Finset ℕ)
    (hs : s ⊆ Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊) :
    ∑ q ∈ s, maxPrimeDiscrepancy x q ≤ averagePrimeDiscrepancy x (1 / 4) := by
  apply sum_le_sum_of_subset_of_nonneg hs
  intro q hq _
  exact (abs_nonneg _).trans (majorant x q (mem_Icc.mp hq).1 1)

/-- Any common finite set of moduli, including a subset of multiples of a fixed M.
The centering term is the difference of the two prime counts divided by φ(q). -/
theorem intervalInput (h : BombieriVinogradov) (A : ℝ) (hA : 1 ≤ A) :
    ∃ c > (0 : ℝ), ∀ x y : ℝ, 3 ≤ x → 3 ≤ y → ∀ s : Finset ℕ,
      s ⊆ Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊ → s ⊆ Icc 1 ⌊y ^ (1 / 4 : ℝ)⌋₊ →
      (∑ q ∈ s, ⨆ a : (ZMod q)ˣ,
        |((Real.primeCountingZMod x q a : ℝ) - Real.primeCountingZMod y q a) -
          (pi x - pi y) / q.totient|) ≤ c * x / x.log ^ A + c * y / y.log ^ A := by
  obtain ⟨c, hc, H⟩ := atQuarter h A hA
  refine ⟨c, hc, ?_⟩
  intro x y hx hy s sx sy
  refine le_trans ?_ (add_le_add ((restrictModuli x s sx).trans (H x hx))
    ((restrictModuli y s sy).trans (H y hy)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ciSup_le fun a => ?_
  have hp := (mem_Icc.mp (sx hq)).1
  refine le_trans ?_ (add_le_add (majorant x q hp a) (majorant y q hp a))
  have hh := abs_sub_le (classError x q a) 0 (classError y q a)
  rw [sub_zero, zero_sub, abs_neg] at hh
  refine le_trans (le_of_eq ?_) hh
  unfold classError
  rw [sub_div]
  congr 1
  ring

#print axioms intervalInput
