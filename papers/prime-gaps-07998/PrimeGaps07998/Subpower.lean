import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Polynomial factors of log M are absorbed only after all indices are
summed. The degree and exponent gap are fixed before taking the limit. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Filter Real

theorem power_absorb (d : ℕ) {a b ε : ℝ} (hab : a < b) (he : 0 < ε) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * L^d * exp (a*L) ≤ ε * exp (b*L) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_exp_mul_div_rpow_atTop d (b-a) (sub_pos.mpr hab)).eventually
      (eventually_ge_atTop (C/ε))] with L hl h
  rw [rpow_natCast,div_le_div_iff₀ he (by positivity)] at h
  have hmul := mul_le_mul_of_nonneg_right h (exp_pos (a*L)).le
  rw [mul_right_comm (exp _) ε,← exp_add,show (b-a)*L+a*L=b*L by ring,mul_comm _ ε] at hmul
  exact hmul

theorem power_absorb_log (d : ℕ) {a ε : ℝ} (ha : a < 1) (he : 0 < ε) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * L^d * exp (a*L) ≤ ε * exp L/L := by
  filter_upwards [eventually_gt_atTop (0:ℝ), power_absorb (d+1) ha he C] with L hl h
  rw [one_mul,pow_succ] at h
  rw [le_div_iff₀ hl]
  linarith only [h]

end PrimeGaps
