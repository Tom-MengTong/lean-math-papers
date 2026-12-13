import PrimeGaps07998.SmoothSpectrum

/-! The compact test is fixed when T increases. Both poles have a
common O(1/T) bound before the logarithmic translations. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open MeasureTheory Complex Filter

def poleEnvelope (m : ℝ → ℂ) (x : ℝ) := ‖m x‖ * Real.exp |x|
def poleCost (m : ℝ → ℂ) := ∫ x, poleEnvelope m x

theorem poleCost_pos (m : ℝ → ℂ) : 0 ≤ poleCost m :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem Test.pole_int {m : ℝ → ℂ} (hm : Test m) {T : ℝ} (ht : 0 < T) :
    Integrable (fun x => poleEnvelope m (T*x)) := by
  have hc : Continuous (fun x => poleEnvelope m (T*x)) :=
    (hm.diff.continuous.norm.mul (Real.continuous_exp.comp continuous_abs)).comp
      (continuous_const.mul continuous_id)
  have hs : HasCompactSupport (poleEnvelope m) := hm.supp.norm.mul_right
  exact hc.integrable_of_hasCompactSupport (hs.comp_homeomorph (Homeomorph.mulLeft₀ T ht.ne'))

theorem Test.pole_bound {m : ℝ → ℂ} (hm : Test m) {T : ℝ} (ht : 1 ≤ T)
    {s : ℂ} (hs : ‖s‖ ≤ 1) : ‖transform (dilate m T) s‖ ≤ poleCost m / T := by
  have hT : 0 < T := zero_lt_one.trans_le ht
  unfold transform
  calc
    _ ≤ ∫ x : ℝ, ‖dilate m T x * exp (I*s*x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, poleEnvelope m (T*x) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hm.pole_int hT)
      filter_upwards with x
      rw [norm_mul,norm_exp,dilate,poleEnvelope]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      refine (re_le_norm _).trans ?_
      rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hT]
      exact mul_le_mul_of_nonneg_right (hs.trans ht) (abs_nonneg _)
    _ = _ := by
      rw [Measure.integral_comp_mul_left (poleEnvelope m),abs_of_pos (inv_pos.mpr hT),
        smul_eq_mul,poleCost,div_eq_inv_mul]

theorem exp_shift {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    Real.exp (shiftLog d e / 2) = Real.sqrt d / Real.sqrt e := by
  have h : (0:ℝ) < e := by exact_mod_cast he
  rw [shiftLog,Real.exp_half,Real.exp_sub,
    Real.exp_log (show (0:ℝ) < d by exact_mod_cast hd),Real.exp_log h,Real.sqrt_div (by positivity)]

theorem pole_translate {d e : ℕ} (hd : 0 < d) (he : 0 < e) (k : ℝ → ℂ) :
    ‖transform (translate k (shiftLog d e)) (I/2)‖ =
      ‖transform k (I/2)‖ * (Real.sqrt d / Real.sqrt e) ∧
    ‖transform (translate k (shiftLog d e)) (-I/2)‖ =
      ‖transform k (-I/2)‖ * (Real.sqrt e / Real.sqrt d) := by
  have hp : -I * (I/2) = (1:ℂ)/2 := by
    rw [← mul_div_assoc,neg_mul,I_mul_I,neg_neg]
  have hn : -I * (-I/2) = -(1:ℂ)/2 := by
    rw [← mul_div_assoc,neg_mul_neg,I_mul_I]
  have hw : -shiftLog d e = shiftLog e d := by simp [shiftLog]
  simp only [transform_translate,norm_mul,norm_exp,hp,hn]
  rw [show ((1:ℂ)/2 * ↑(shiftLog d e)).re = shiftLog d e/2 by simp; ring,
    show ((-1:ℂ)/2 * ↑(shiftLog d e)).re = shiftLog e d/2 by rw [← hw]; simp; ring,
    exp_shift hd he,exp_shift he hd]
  exact ⟨rfl,rfl⟩

end PrimeGaps
