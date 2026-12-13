import PrimeGaps07998.RatioBuckets

/-! Sum the reciprocal of every nonzero determinant. The divisor
multiplicity cancels against the exact denominator after reduction. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Real Finset
variable {S : Finset Pair} {x : Pair} {R : ℝ}

theorem index_harmonic (hx : 0 < x.1) (hy : ∀ y ∈ S, y.1 ≤ 2*x.1) (hr : 1 ≤ R)
    (hd : ∀ y ∈ S, 0 < dist x y ∧ dist x y ≤ R) :
    (∑ y ∈ S, (dist x y)⁻¹) ≤ 6*(1+log R) := by
  have hg : 0 < (g x:ℝ) := by exact_mod_cast g_pos hx
  have hh := index_sum hx hy hd (fun k => (k:ℝ)⁻¹) (fun _ => by positivity)
  have hsub : Icc 1 ⌊R/g x⌋₊ ⊆ Icc 1 ⌊R⌋₊ :=
    Icc_subset_Icc_right (Nat.floor_mono (div_le_self (by linarith)
      (by exact_mod_cast (show 1 ≤ g x from g_pos hx))))
  have hi : (∑ k ∈ Icc 1 ⌊R/g x⌋₊, (k:ℝ)⁻¹) ≤ 1+log R := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (by intros;positivity)).trans ?_
    have ht : 0 < (⌊R⌋₊:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hr)
    have he := (harmonic_le_one_add_log ⌊R⌋₊).trans
      (add_le_add_right (log_le_log ht (Nat.floor_le (by linarith))) 1)
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at he
    simpa only [Rat.cast_inv,Rat.cast_natCast] using he
  simp only [dist_eq,mul_inv,← mul_sum]
  apply (mul_le_mul_iff_of_pos_left hg).mp
  rw [← mul_assoc,mul_inv_cancel₀ hg.ne',one_mul]
  exact hh.trans ((mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 6*g x)).trans_eq (by ring))
end PrimeGaps.Ratios
