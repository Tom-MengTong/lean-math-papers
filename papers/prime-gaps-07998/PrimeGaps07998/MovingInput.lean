import PrimeGaps07998.StaticLink

/-! Three further entries are now theorems. The variables J and M are
nested in the original order. -/
noncomputable section
open Filter
namespace PrimeGaps

open Columns in
structure MovingEntries (L : ℝ) (J : ℕ) (ε : ℝ) : Prop where
  AV : (∫ y in (0 : ℝ)..b, ∫ u in (0 : ℝ)..y, (1 - β + 2 * u - y)) - ε ≤ rowPair L J A V
  AE : slab (fun u => 1 - β + u) - ε ≤ rowPair L J A E
  VV : rowPair L J V V ≤ (∫ u in (0 : ℝ)..b, u) + ε
  VE : rowPair L J V E ≤ -slab (fun u => b - u) + ε
  VW : mixedVW (cutoff L H) L - ε ≤ rowPair L J V W
  EE : rowPair L J E E ≤ dE + 2 * slab (fun u => max (17 / 100 - u) 0) + ε
  EW : -δ * dE - ε ≤ rowPair L J E W

def MovingInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ᶠ M : ℝ in atTop, MovingEntries (Real.log M) J ε

theorem Pair.decay {L : ℝ} (hl : 0 < L) : Real.exp (-0.089 * L) ≤ 12/L := by
  rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hl]
  linarith only [Real.add_one_le_exp (0.089 * L),hl]

theorem Pair.errQ_upper {L : ℝ} (hl : 0 < L) : errQ L + 121/L ≤ 1000/L := by
  unfold errQ
  rw [show (1000:ℝ)/L = 16 * (12/L) + 640/L + 121/L + 47/L by ring]
  exact (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left (decay hl)
    (by norm_num : (0:ℝ) ≤ 16)) _) _).trans (le_add_of_nonneg_right (by positivity))

theorem MovingEntries.toCore {L ε : ℝ} {J : ℕ} (hm : MovingEntries L J ε)
    (hL : 10^9 ≤ L) (he : 1000/L ≤ ε) : CoreEntries L J ε := by
  have hl : 0 < L := by linarith
  have he' := (Pair.errQ_upper hl).trans he
  refine ⟨(Pair.AA hL).trans (add_le_add_right he' _),hm.AV,hm.AE,?_,hm.VV,hm.VE,hm.VW,
    hm.EE,hm.EW,(Pair.WW hL).trans (add_le_add_right ?_ _)⟩
  · have ha := (abs_le.mp (Pair.AW (by linarith : 100 ≤ L))).2
    rw [sub_le_iff_le_add'] at ha
    exact ha.trans (add_le_add_right ((le_add_of_nonneg_right (by positivity)).trans he') _)
  · exact (add_le_add_right (div_le_div_of_nonneg_right (by norm_num : (84:ℝ) ≤ 121)
      hl.le) _).trans he'

theorem MovingInput.toCross (h : MovingInput) : CrossInput := by
  intro ε he
  filter_upwards [h ε he] with J hJ
  filter_upwards [hJ,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10^9)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000/ε))] with M hm hL hp
  apply hm.toCore hL
  exact (div_le_iff₀ (by linarith : 0 < Real.log M)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ he).mp hp)

end PrimeGaps
