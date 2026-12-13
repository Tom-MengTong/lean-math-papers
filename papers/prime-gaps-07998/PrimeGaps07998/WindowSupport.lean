import PrimeGaps07998.TailPairs
import PrimeGaps07998.RoundTest

/-! The actual translated support stays to the right of 1 simultaneously
for all ordered pairs d,e ≤ ⌊M^β⌋. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open MeasureTheory Filter Complex
open PositiveSide

theorem center_log {a x : ℝ} (hx : 0 < x) :
    Real.log (center a x) = 2 * logM x + 1 / bandwidth a x := by
  rw [center, Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp,logM,Real.log_sqrt hx.le]
  ring

theorem RegularTest.freq_test {w : ℝ → ℝ} (hw : RegularTest w) : Test (freq w) :=
  ⟨ofRealCLM.contDiff.comp hw.smooth,hw.compact.comp_left (g := fun u : ℝ => (u : ℂ)) ofReal_zero⟩

theorem RegularTest.win {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ}
    (ht : 0 < bandwidth a x) : Test (window w a x) :=
  (hw.freq_test.scale ht).shift _

theorem mass_window (w : ℝ → ℝ) {a x : ℝ} (ht : 0 < bandwidth a x) :
    L1 (window w a x) = L1 (freq w) / bandwidth a x := by
  rw [window,L1_shift,L1_scale _ ht]

theorem support_above {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ}
    (hx : 0 < x) (hL : 4000000 ≤ logM x) (ht : 1 ≤ bandwidth a x) :
    Away (window w a x) (floorLog (outerN x)) := by
  have hN : 0 < outerN x := cutoff_pos (by linarith) (by norm_num [β])
  have hN' : (outerN x:ℝ) ≤ Real.exp (β*logM x) := Nat.floor_le (Real.exp_pos _).le
  have hb := Real.log_le_log (by exact_mod_cast hN) hN'
  rw [Real.log_exp] at hb
  have hl : floorLog (outerN x) + 6 ≤ 2*logM x := by
    unfold floorLog
    norm_num [β] at hb
    linarith
  intro u hu
  have h : u + -Real.log (center a x) ≤ -6 := by
    rw [center_log hx]
    linarith [one_div_nonneg.mpr (zero_le_one.trans ht)]
  unfold window translate dilate freq
  rw [hw.vanishes,ofReal_zero]
  apply le_trans _ (neg_le_abs _)
  linarith [mul_le_mul_of_nonneg_left h (zero_le_one.trans ht)]

theorem outer_fit {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ bandwidth a x ∧ (outerN x:ℝ) ≤ bandwidth a x := by
  filter_upwards [bandwidth_dominates ha zero_lt_one] with x hx
  rw [one_mul] at hx
  exact ⟨(le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hx,
    (le_add_of_nonneg_right zero_le_one).trans hx⟩

theorem window_above {w : ℝ → ℝ} (hw : RegularTest w) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, Test (window w a x) ∧ Away (window w a x) 1 ∧
      Away (window w a x) (floorLog (outerN x)) := by
  filter_upwards [eventually_gt_atTop 0,logM_atTop.eventually (eventually_ge_atTop 4000000),
    outer_fit ha] with x hx hl hf
  have hr := support_above hw hx hl hf.1
  exact ⟨hw.win (zero_lt_one.trans_le hf.1),fun u hu => hr u (hu.trans_le
    (le_add_of_nonneg_right (by positivity))),hr⟩

end PrimeGaps
