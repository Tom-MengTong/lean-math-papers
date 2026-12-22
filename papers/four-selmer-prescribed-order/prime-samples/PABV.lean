import PABudget
import Block30

/-! The already ported Bombieri--Vinogradov theorem controls the
full finite error. Keep both endpoints in the same progression. -/
open Finset Real Filter
namespace FourSelmer.PrimeSample
noncomputable section

lemma error_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      errorSum x ≤ c*x / log (x/2)^2 := by
  obtain ⟨c,hc,H⟩ := intervalInput BombieriVinogradov.bombieriVinogradov (2:ℕ) (by norm_num)
  refine ⟨2*c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (6:ℝ)] with x hx
  have hy : 3 ≤ x/2 := by linarith
  have hy' : x/2 ≤ x := by linarith
  have h0 : 0 < x/2 := by linarith
  have h1 : 0 < log (x/2) := log_pos (by linarith)
  have h2 := Real.log_le_log h0 hy'
  have h3 : 0 < x := by linarith
  have m : moduli x ⊆ Icc 1 ⌊x^(1/4:ℝ)⌋₊ :=
    Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow h0.le hy' (by norm_num)))
  have u := H x (x/2) (by linarith) hy (moduli x) m Subset.rfl
  rw [Real.rpow_natCast,Real.rpow_natCast] at u
  refine u.trans ?_
  calc
    _ ≤ c*x/log (x/2)^2 + c*x/log (x/2)^2 := by gcongr
    _ = _ := by ring

#print axioms error_bound
end
end FourSelmer.PrimeSample
