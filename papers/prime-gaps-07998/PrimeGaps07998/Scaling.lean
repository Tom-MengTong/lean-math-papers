import PrimeGaps07998.Spectral
import PrimeGaps07998.Cross
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! SPECTRUM normalization. Compact support is kept fixed before x→∞.
The translation uses the actual physical centre x exp(1/T). -/
noncomputable section
open Filter MeasureTheory Complex
open scoped Real
namespace PrimeGaps

def freq (w : ℝ → ℝ) (u : ℝ) : ℂ := w u
def data (w : ℝ → ℝ) : TestData where
  value := ∫ u : ℝ, w u
  wing := ∫ u in {v : ℝ | 1 < |v|}, max (w u) 0
  norm := ∫ t : ℝ, ‖transform (freq w) (↑(2 * π * t) : ℂ)‖

theorem data_norm_nonneg (w : ℝ → ℝ) : 0 ≤ (data w).norm :=
  integral_nonneg fun _ => norm_nonneg _

theorem data_wing_nonneg (w : ℝ → ℝ) : 0 ≤ (data w).wing :=
  integral_nonneg fun _ => le_max_right _ _

def logM (x : ℝ) := Real.log (Real.sqrt x)
def bandwidth (a x : ℝ) := Real.sqrt x / (a * logM x)
def center (a x : ℝ) := x * Real.exp (1 / bandwidth a x)
def dilate (k : ℝ → ℂ) (T u : ℝ) := k (T * u)
def window (w : ℝ → ℝ) (a x : ℝ) :=
  translate (dilate (freq w) (bandwidth a x)) (-Real.log (center a x))

theorem transform_dilate (k : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    transform (dilate k T) t = (↑T⁻¹ : ℂ) * transform k (↑(t / T) : ℂ) := by
  have he := Measure.integral_comp_mul_left
    (fun u : ℝ => k u * exp (I * (↑(t / T) : ℂ) * u)) T
  rw [abs_of_pos (inv_pos.mpr hT), real_smul] at he
  unfold transform
  refine Eq.trans ?_ he
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change k (T * u) * exp (I * (t : ℂ) * u) = _
  dsimp only
  rw [ofReal_mul,ofReal_div]
  have h : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  congr 2
  field_simp

theorem norm_window (w : ℝ → ℝ) {a x : ℝ} (ht : 0 < bandwidth a x) (t : ℝ) :
    ‖transform (window w a x) t‖ =
      (bandwidth a x)⁻¹ * ‖transform (freq w) (↑(t / bandwidth a x) : ℂ)‖ := by
  rw [window, transform_translate, transform_dilate _ ht, norm_mul,norm_mul,
    Complex.norm_exp]
  simp [abs_of_pos ht]

theorem logM_atTop : Tendsto logM atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_sqrt_atTop

theorem bandwidth_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hl : 0 < logM x) :
    0 < bandwidth a x :=
  div_pos (Real.sqrt_pos.mpr hx) (mul_pos ha hl)

theorem bandwidth_dominates {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, r * (↑(cutoff (logM x) β) + 1 : ℝ) ≤ bandwidth a x := by
  have h := (tendsto_exp_mul_div_rpow_atTop 1 (1 - β) (by norm_num [β])).comp logM_atTop
  filter_upwards [eventually_gt_atTop 0, logM_atTop.eventually (eventually_gt_atTop 0),
    h.eventually (eventually_ge_atTop (2 * r * a))] with x hx hl he
  simp only [Function.comp_apply,Real.rpow_one] at he
  have eb := Real.one_le_exp (mul_nonneg (by norm_num [β] : 0 ≤ β) hl.le)
  have hh := Nat.floor_le (Real.exp_pos (β * logM x)).le
  have hp := mul_le_mul_of_nonneg_right ((le_div_iff₀ hl).mp he)
    (Real.exp_pos (β * logM x)).le
  rw [← Real.exp_add,show (1 - β) * logM x + β * logM x = logM x by ring] at hp
  rw [show Real.exp (logM x) = Real.sqrt x from Real.exp_log (Real.sqrt_pos.mpr hx)] at hp
  rw [bandwidth, le_div_iff₀ (mul_pos ha hl)]
  apply le_trans _ hp
  have hu : (cutoff (logM x) β : ℝ) + 1 ≤ 2 * Real.exp (β * logM x) := by
    unfold cutoff
    linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hr.le)
    (mul_pos ha hl).le).trans_eq (by ring)

theorem narrow_eventually {m : ℝ → ℂ} (hm : HasCompactSupport m) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, Narrow (cutoff (logM x) β) (dilate m (bandwidth a x)) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hm.isCompact.isBounded
  have h : 0 < |r| + 1 := by positivity
  filter_upwards [bandwidth_dominates ha h, eventually_gt_atTop 0,
    logM_atTop.eventually (eventually_gt_atTop 0)] with x hx hx0 hl
  intro u hu
  by_contra hn
  have hs := hr (subset_tsupport m (show bandwidth a x * u ∈ Function.support m from hn))
  have ht := bandwidth_pos ha hx0 hl
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_pos ht] at hs
  have hlo : |r| + 1 ≤ bandwidth a x / (↑(cutoff (logM x) β) + 1 : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr hx
  have hb := mul_le_mul_of_nonneg_left hu ht.le
  rw [← mul_div_assoc, mul_one] at hb
  linarith only [hs,hlo,hb,le_abs_self r]

theorem dilate_smooth {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) (T : ℝ) :
    ContDiff ℝ 2 (dilate m T) := hm.comp (contDiff_const.mul contDiff_id)

theorem dilate_compact {m : ℝ → ℂ} (hm : HasCompactSupport m) {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (dilate m T) :=
  hm.comp_homeomorph (Homeomorph.mulLeft₀ T hT.ne')

theorem window_smooth {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (a x : ℝ) :
    ContDiff ℝ 2 (window w a x) :=
  (dilate_smooth (ofRealCLM.contDiff.comp hw) _).comp (contDiff_id.add contDiff_const)

theorem window_compact {w : ℝ → ℝ} (hw : HasCompactSupport w) {a x : ℝ}
    (h : 0 < bandwidth a x) : HasCompactSupport (window w a x) :=
  (dilate_compact (hw.comp_left (g := fun u : ℝ => (u : ℂ)) ofReal_zero) h).comp_homeomorph
    (Homeomorph.addRight (-Real.log (center a x)))

end PrimeGaps
