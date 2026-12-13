import PrimeGaps07998.TagBounds

/-! A real quotient regime, uniform in the tags. All exponents are
kept in log coordinates. No restriction on the fractional endpoints. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Filter Real

structure Regime (L y z D : ℝ) : Prop where
  large : 100 ≤ L
  low : exp L ^ 2 / 2 ≤ y
  ord : y ≤ z
  high : z ≤ 2 * exp L ^ 2
  width : z-y ≤ exp L
  dlow : exp (4/5 * L) ≤ D
  dhigh : D ≤ exp (β*L)
  thin : exp L * D ≤ y

theorem regime_eventually :
    ∀ᶠ L : ℝ in atTop, ∀ y z t : ℝ, exp L ^ 2 / 2 ≤ y → y ≤ z → z ≤ 2 * exp L ^ 2 →
      z-y ≤ exp L → 4/5 ≤ t → t ≤ β → Regime L y z (exp (t*L)) := by
  filter_upwards [eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop (log 2 / (1-β))] with L hl hL
  intro y z t hy ho hz hw ht hh
  have hp : 0 < L := by linarith
  refine ⟨hl,hy,ho,hz,hw,exp_le_exp.mpr (by gcongr),exp_le_exp.mpr (by gcongr),?_⟩
  have hi := (div_le_iff₀ (show 0 < 1-β by norm_num [β])).mp hL
  refine le_trans ?_ hy
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),sq,← Real.exp_add,← Real.exp_add]
  conv_lhs => rhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

namespace Regime
variable {L y z D : ℝ} (h : Regime L y z D)
include h

theorem pos : 0 < L := by linarith [h.large]
theorem y_pos : 0 < y := lt_of_lt_of_le (by positivity) h.low
theorem d_pos : 0 < D := (exp_pos _).trans_le h.dlow
theorem d_one : 1 ≤ D :=
  (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) h.pos.le)).trans h.dlow
theorem length : 0 ≤ z-y := sub_nonneg.mpr h.ord

theorem q_le {q : ℕ} (hq : q ∈ Icc 1 (cutoff L H)) : (q:ℝ) ≤ D :=
  ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Icc.mp hq).2).trans
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num [H]) h.pos.le)).trans h.dlow)

theorem n_le : (cutoff L β:ℝ) ≤ exp L :=
  (Nat.floor_le (exp_pos _).le).trans
    (exp_le_exp.mpr (mul_le_of_le_one_left h.pos.le (by norm_num [β])))

theorem y_lower {B : ℕ} (hb : B ∈ Icc 1 (cutoff L β)) : 1 ≤ y / (B * D) := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast (mem_Icc.mp hb).1
  rw [le_div_iff₀ (mul_pos hp h.d_pos),one_mul]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (mem_Icc.mp hb).2).trans h.n_le)
    h.d_pos.le).trans h.thin

theorem width_ratio : (z-y)/y ≤ 2/exp L := by
  rw [div_le_div_iff₀ h.y_pos (exp_pos _)]
  nlinarith only [h.low,mul_le_mul_of_nonneg_right h.width (exp_pos L).le]

theorem short_ratio : exp L / D ≤ exp (L/5) := by
  refine (div_le_div_of_nonneg_left (exp_pos L).le (exp_pos _) h.dlow).trans_eq ?_
  rw [← exp_sub]
  congr 1
  ring

theorem upper_log : z/D ≤ exp (3*L) := by
  have hl : 2 ≤ exp L := by linarith [Real.add_one_le_exp L,h.large]
  refine (div_le_self (h.y_pos.le.trans h.ord) h.d_one).trans (h.high.trans ?_)
  rw [show 3*L=L+(L+L) by ring,exp_add,exp_add,sq]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

end Regime
end PrimeGaps.Sharp
