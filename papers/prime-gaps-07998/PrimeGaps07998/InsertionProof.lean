import PrimeGaps07998.PartialSummation
import PrimeGaps07998.ShiftForm
import PrimeGaps07998.ShortSupport

/-! The two signed prefix sums suffice for the physical insertion. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Filter MeasureTheory PositiveSide

theorem variation_bound {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hl : 0 < logM x) (ht : 1 ≤ bandwidth a x)
    (N : ℕ) (f : Column) {C : ℝ}
    (hb : ∀ u ∈ strip, |remove N f (sharpWeight a x u)| ≤ C) :
    Real.sqrt x * |remove N f (combined w a x)| ≤ variation w * C := by
  have he := (summation hw ha hx hl (zero_lt_one.trans_le ht) N f).2
  have h : ‖∫ u in strip, slope w (bandwidth a x) u * remove N f (sharpWeight a x u)‖ ≤
      ∫ u in strip, bound w u * C := by
    refine norm_integral_le_of_norm_le ((bound_int hw).mul_const C) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet strip from measurableSet_Ioc)] with u hu
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (slope_bound w ht hu) (hb u hu) (abs_nonneg _)
      ((abs_nonneg _).trans (slope_bound w ht hu))
  rwa [he,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (Real.sqrt_nonneg x),
    integral_mul_const] at h

theorem physical_of_short (hs : ShortPairs) : PhysicalInsertion := by
  intro w hw a ha J hj ε he
  have hv := variation_pos w
  let η := ε/(variation w + 1)
  have hη : 0 < η := by unfold η; positivity
  have hcut : variation w * η ≤ ε := by
    rw [show η = ε/(variation w + 1) from rfl,← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),logM_atTop.eventually (eventually_gt_atTop 0),
    (bandwidth_grows ha).eventually (eventually_ge_atTop 14),
    extended_interval hs hj (show 0 < 20*a by positivity) hη] with x hx hl ht hb
  have ht' : 1 ≤ bandwidth a x := by linarith
  rw [signed_eq hw hx (zero_lt_one.trans_le ht')]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hx)
  calc
    _ ≤ variation w * (η * logM x * Real.sqrt x) := by
      apply variation_bound hw ha hx hl ht'
      intro u hu
      obtain ⟨h1,h2,h3,h4⟩ := on_strip hx ht hu
      exact hb _ _ h1 h2 h3 h4
    _ = Real.sqrt x * (logM x * (variation w * η)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut hl.le)
      (Real.sqrt_nonneg _)

end PrimeGaps.Sharp
