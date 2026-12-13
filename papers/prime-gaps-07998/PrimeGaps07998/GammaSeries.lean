import PrimeGaps07998.AngularWeight

/-! Subtract the value of each Cauchy kernel at height zero before any
interchange. The resulting series is nonnegative, so its exact sum
gives an integrable majorant after multiplication by the Fourier norm. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.PositiveSide
open Complex MeasureTheory Filter

def poisson (a t : ℝ) := a / (a^2+(t/2)^2)
def gap (a t : ℝ) := poisson a 0 - poisson a t
def index (n : ℕ) := (n:ℝ) + 1/4
theorem pos (n : ℕ) : 0 < index n := by unfold index; positivity

def GammaSeries : Prop := ∀ t : ℝ, HasSum (fun n : ℕ => gap (index n) t)
  (gammaWeight t - gammaWeight 0)

theorem gap_nonneg {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ gap a t := by
  unfold gap poisson
  simp only [zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left ha.le (by positivity)
    (le_add_of_nonneg_right (sq_nonneg _)))

theorem gap_cont {a : ℝ} (ha : 0 < a) : Continuous (gap a) := by
  unfold gap poisson
  exact continuous_const.sub (continuous_const.div (by fun_prop) (fun _ => by positivity))

theorem gap_weight {k : ℝ → ℂ} (hk : Test k) (hg : GammaControl) :
    Integrable (weighted k (fun t => gammaWeight t - gammaWeight 0)) := by
  obtain ⟨hc,C,_,hb⟩ := hg
  have hi := hk.weighted_int hc (hb 1 le_rfl)
  apply (hi.sub (hk.rt_integ.mul_const (gammaWeight 0:ℂ))).congr
  filter_upwards with t
  simp only [weighted,ofReal_sub,mul_sub,Pi.sub_apply]

theorem angular_series {k : ℝ → ℂ} (hk : Test k) (h0 : k 0 = 0) (hg : GammaControl)
    (hs : GammaSeries) : HasSum (fun n => angular k (gap (index n))) (arch k) := by
  let W := fun t => gammaWeight t - gammaWeight 0
  let B := fun (n : ℕ) (t : ℝ) => ‖rt k t‖ * gap (index n) t
  have he (t : ℝ) : HasSum (fun n => B n t) (‖rt k t‖ * W t) :=
    (hs t).mul_left _
  have hu : Integrable (fun t => ∑' n, B n t) := by
    apply (gap_weight hk hg).norm.congr
    filter_upwards with t
    rw [(he t).tsum_eq, weighted,norm_mul,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ W t by
        rw [show W t = _ from (hs t).tsum_eq.symm]
        exact tsum_nonneg fun n => gap_nonneg (pos n) _)]
  have hh : HasSum (fun n => ∫ t, weighted k (gap (index n)) t) (∫ t, weighted k W t) := by
    refine hasSum_integral_of_dominated_convergence (F := fun n => weighted k (gap (index n)))
      B (fun n => hk.rt_integ.aestronglyMeasurable.mul
        (continuous_ofReal.comp (gap_cont (pos n))).aestronglyMeasurable) ?_
      (Eventually.of_forall fun t => (he t).summable) hu ?_
    · intro n
      filter_upwards with t
      simp only [weighted,B,norm_mul,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (gap_nonneg (pos n) _),le_refl]
    · filter_upwards with t
      exact ((hs t).map ofRealCLM continuous_ofReal).mul_left _
  have hv : angular k W = arch k := by
    obtain ⟨hc,_,_,hb⟩ := hg
    rw [← angular_gamma,angular,angular]
    have hv : weighted k W = weighted k gammaWeight -
        fun t => rt k t * (gammaWeight 0:ℂ) := by
      funext t
      simp only [weighted,W,ofReal_sub,mul_sub,Pi.sub_apply]
    simp only [hv,Pi.sub_apply]
    rw [integral_sub (hk.weighted_int hc (hb 1 le_rfl)) (hk.rt_integ.mul_const _),
      integral_mul_const,mul_sub,← mul_assoc,hk.inverse,h0,zero_mul,sub_zero]
  rw [← hv]
  exact hh.mul_left _

end PrimeGaps.PositiveSide
