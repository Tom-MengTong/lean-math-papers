import PrimeGaps07998.AngularWeight

/-! The only large-height input here is the public vertical Stirling
bound on Re ψ on a single line. The compact interval is treated separately. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Complex Set
open scoped Real

def VerticalPsi : Prop :=
  ∀ u : ℝ, 1/2 ≤ |u| →
    |(digamma (↑((1:ℝ)/4) + I * u)).re - Real.log (|u|)| ≤ 5 / u^2

theorem weight_at_half (t : ℝ) :
    gammaWeight t = (digamma (↑((1:ℝ)/4) + I * ↑(t/2))).re - Real.log π := by
  unfold gammaWeight
  rw [ofReal_div,ofReal_div,ofReal_one,ofReal_ofNat,ofReal_ofNat,mul_div_assoc]

theorem ratio_log {T t : ℝ} (ht : 1 ≤ |t|) (hT : 1 ≤ T) :
    |Real.log (|t/2|)| ≤ Real.log T + |Real.log 2| + (t/T)^2 := by
  have ht' : 0 < |t| := zero_lt_one.trans_le ht
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hh := Real.log_le_sub_one_of_pos (div_pos ht' hT')
  rw [Real.log_div ht'.ne' hT'.ne'] at hh
  have he := sq_nonneg (|t|/T-1/2)
  have he' : |t|/T - 1 ≤ (|t|/T)^2 := by nlinarith only [he]
  rw [div_pow,sq_abs,← div_pow] at he'
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),Real.log_div ht'.ne' (by norm_num)]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Real.log_nonneg ht)]
  linarith

theorem gamma_control (hc : Continuous gammaWeight) (hv : VerticalPsi) : GammaControl := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨hc,|B|+20+|Real.log 2|+|Real.log π|,by positivity,?_⟩
  intro T hT t
  unfold qWeight
  rcases le_total |t| 1 with ht | ht
  · have hb := hB t (abs_le.mp ht)
    rw [Real.norm_eq_abs] at hb
    linarith only [hb,le_abs_self B,abs_nonneg (Real.log 2),abs_nonneg (Real.log π),
      Real.log_nonneg hT,sq_nonneg (t/T)]
  · have hh : 1/2 ≤ |t/2| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
    have hm : (1/2:ℝ)^2 ≤ (t/2)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh 2
    have hp : 5/(t/2)^2 ≤ 20 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hs := (hv _ hh).trans hp
    have hg := abs_sub_abs_le_abs_sub (digamma (↑((1:ℝ)/4) + I * ↑(t/2))).re (Real.log |t/2|)
    rw [weight_at_half]
    exact (abs_sub _ _).trans (by linarith only [hs,hg,ratio_log ht hT,abs_nonneg B])

end PrimeGaps
