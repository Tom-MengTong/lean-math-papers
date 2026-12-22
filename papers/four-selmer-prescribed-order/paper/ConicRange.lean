import ConicScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A single threshold for the upper size of the modulus and the
reciprocal lower bounds on both side lengths. -/
open Real Filter
namespace FourSelmer.Conic
noncomputable section

theorem height_limit {κ X u : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hx : 2000 ≤ u) (hlog : log X = 1000*u) :
    √(⌊√(κ*log X)⌋₊:ℝ) ≤ 3*u := by
  have h0 : 0 ≤ u := by linarith
  have hk1 : κ ≤ 1 := by norm_num at hu; linarith
  have hy : √(κ*log X) ≤ u := by
    rw [Real.sqrt_le_iff,hlog]
    exact ⟨h0, (mul_le_mul_of_nonneg_right hk1 (by positivity)).trans (by nlinarith)⟩
  have hh := (Nat.floor_le (sqrt_nonneg _)).trans hy
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hh.trans (by nlinarith)⟩

theorem box_uniform {κ : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (C : ℝ) (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ (m R H J : ℕ) [NeZero m] [NeZero R],
      Squarefree m → (m:ℝ) ≤ C*√X →
      (m.primeFactors.card:ℝ) ≤ √(⌊√(κ*log X)⌋₊:ℝ) →
      (R:ℝ) ≤ X^(1/625:ℝ) → √X ≤ C*H → √X ≤ C*J →
      discrepancy m R H J ≤ ((H:ℝ)*J/m) * X^(-(1/5):ℝ) := by
  filter_upwards [eventually_ge_atTop (exp (1000*(2000+C)))] with X hx
  intro m R H J _ _ hs hm hd hr hh hj
  have hxp : 0 < X := (exp_pos _).trans_le hx
  let u := log X/1000
  have hl : log X = 1000*u := by unfold u; ring
  have h0 := (le_log_iff_exp_le hxp).mpr hx
  have h1 : 2000 ≤ u := by linarith
  have h2 : C ≤ exp (3*u) := by linarith [add_one_le_exp (3*u)]
  have he : √X = exp (500*u) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hxp]
    exact congrArg exp (by linarith)
  have hm' : (m:ℝ) ≤ exp (503*u) := by
    refine hm.trans ((mul_le_mul_of_nonneg_right h2 (sqrt_nonneg X)).trans_eq ?_)
    rw [he,← exp_add]
    exact congrArg exp (by ring)
  have hf (a : ℕ) (ha : √X ≤ C*a) : exp (497*u) ≤ a := by
    apply le_of_mul_le_mul_left _ (exp_pos (3*u))
    rw [← exp_add, show 3*u+497*u=500*u by ring,← he]
    exact ha.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  have hr' : (R:ℝ) ≤ exp (3*u) := by
    rw [Real.rpow_def_of_pos hxp] at hr
    exact hr.trans (exp_le_exp.mpr (by linarith))
  have hd' := hd.trans (height_limit hk hu h1 hl)
  rw [Real.rpow_def_of_pos hxp,show log X*(-(1/5)) = -200*u by linarith]
  exact saving hs h1 hm' hr' hd' (hf H hh) (hf J hj)

#print axioms height_limit
#print axioms box_uniform
end
end FourSelmer.Conic
