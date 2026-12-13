import PrimeGaps07998.PoleLimit
import PrimeGaps07998.PowerBoxes

/-! Sliding intervals have exactly the same length in log coordinates.
The factor 1+δ leaves room for varying √y across the entire support. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Wings
open Filter
open scoped Topology

def coord (a x : ℝ) (n : ℕ) := bandwidth a x * (Real.log n - Real.log x) - 1
def start (a x u : ℝ) := x * Real.exp ((u+1)/bandwidth a x)
def step (a δ x : ℝ) := 1 / ((1+δ)*a*logM x)

theorem pos_step {a δ x : ℝ} (ha : 0 < a) (hd : 0 < δ) (hl : 0 < logM x) :
    0 < step a δ x := by unfold step; positivity

theorem step_zero {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    Tendsto (step a δ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (logM_atTop.const_mul_atTop (by positivity))

theorem coord_eq {a x : ℝ} (hx : 0 < x) (ht : 0 < bandwidth a x) (n : ℕ) :
    coord a x n = bandwidth a x * (Real.log n + -Real.log (center a x)) := by
  rw [coord,center_log hx,logM,Real.log_sqrt hx.le]
  field_simp
  ring

theorem start_log {a x u : ℝ} (hx : 0 < x) :
    Real.log (start a x u) = Real.log x + (u+1)/bandwidth a x := by
  rw [start,Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp]

theorem box_log_gap {y : ℝ} (hy : 0 < y) :
    1/(Real.sqrt y+1) ≤ Real.log (y + Real.sqrt y) - Real.log y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  rw [← Real.log_div (by positivity) hy.ne']
  refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
  field_simp
  nlinarith [Real.sq_sqrt hy.le]

theorem fits_box {a δ x u : ℝ} (ha : 0 < a) (hd : 0 < δ) (hx : 0 < x) (hl : 0 < logM x)
    (hb : Real.sqrt (start a x u) + 1 ≤ (1+δ) * Real.sqrt x)
    {n : ℕ} (hn : 0 < n) (h1 : u < coord a x n) (h2 : coord a x n ≤ u + step a δ x) :
    Box (start a x u) n := by
  have ht := bandwidth_pos ha hx hl
  have hs := Real.sqrt_pos.mpr hx
  have hy : 0 < start a x u := mul_pos hx (Real.exp_pos _)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : step a δ x / bandwidth a x = 1 / ((1+δ) * Real.sqrt x) := by
    unfold step bandwidth
    field_simp
  have hgap := ((one_div_le_one_div_of_le (by positivity) hb).trans (box_log_gap hy))
  unfold coord at h1 h2
  constructor
  · rw [← Real.log_lt_log_iff hy hn',start_log hx,← lt_sub_iff_add_lt',div_lt_iff₀ ht]
    linarith
  · rw [← Real.log_le_log_iff hn' (by positivity)]
    refine le_trans ?_ (show Real.log (start a x u) + 1/((1+δ) * Real.sqrt x) ≤ _ by
      linarith only [hgap])
    rw [start_log hx,← hq,add_assoc,← add_div,← sub_le_iff_le_add',le_div_iff₀ ht]
    linarith

theorem fits_all {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) (Y : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, |u| ≤ 7 →
      Y ≤ start a x u ∧ Real.sqrt (start a x u) + 1 ≤ (1+δ) * Real.sqrt x := by
  have he : Tendsto (fun x => Real.exp (4 / bandwidth a x)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (4:ℝ))).div_atTop (bandwidth_grows ha))
  filter_upwards [eventually_gt_atTop 0,(bandwidth_grows ha).eventually (eventually_ge_atTop 6),
    eventually_ge_atTop (Y / Real.exp (-1)),he.eventually_le_const
      (show 1 < 1+δ/2 by linarith), Real.tendsto_sqrt_atTop.eventually
      (eventually_ge_atTop (2/δ))] with x hx ht hY he' hδ u hu
  have ht' : 0 < bandwidth a x := by linarith
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  constructor
  · apply le_trans ((div_le_iff₀ (Real.exp_pos _)).mp hY)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((le_div_iff₀ ht').mpr (by linarith))) hx.le
  · rw [start,Real.sqrt_mul hx.le,← Real.exp_half]
    have h : Real.exp ((u+1)/bandwidth a x/2) ≤ 1+δ/2 := by
      refine le_trans (Real.exp_le_exp.mpr ?_) he'
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith) ht'.le
    linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x),(div_le_iff₀ hd).mp hδ]

end PrimeGaps.Wings
