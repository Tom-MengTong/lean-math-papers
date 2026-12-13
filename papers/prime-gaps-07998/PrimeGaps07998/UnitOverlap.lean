import PrimeGaps07998.StripWeight
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Averaging the location of the cells. The exact overlap is triangular.
The width costs one power, including both partial end cells. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips.Overlap
open Set MeasureTheory
open scoped ComplexConjugate

def bar (d : ℝ) (z : ℂ) := (Icc d (d+1)).indicator (fun _ => z)
def pair (d t : ℝ) (z u : ℂ) (x : ℝ) := bar d z x * conj (bar t u x)

theorem bar_int (d : ℝ) (z : ℂ) : Integrable (bar d z) := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

theorem bar_eq (d : ℝ) (z : ℂ) : (∫ x, bar d z x) = z := by
  rw [bar,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,add_sub_cancel_left,
    max_eq_left zero_le_one,one_smul]

theorem pair_eq (d t : ℝ) (z u : ℂ) :
    pair d t z u = (Icc (max d t) (min (d+1) (t+1))).indicator (fun _ => z*conj u) := by
  rw [← Icc_inter_Icc]
  funext x
  by_cases hd : x ∈ Icc d (d+1) <;> by_cases ht : x ∈ Icc t (t+1) <;>
    simp [bar,pair,indicator,hd,ht]

theorem pair_int (d t : ℝ) (z u : ℂ) : Integrable (pair d t z u) := by
  rw [pair_eq]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

theorem pair_value (d t : ℝ) (z u : ℂ) :
    (∫ x, pair d t z u x) = z*conj u*(max (1-|d-t|) 0:ℝ) := by
  rw [pair_eq,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,
    Complex.real_smul,mul_comm]
  have he : min (d+1) (t+1)-max d t = 1-|d-t| := by
    rcases le_total d t with h|h
    · rw [min_eq_left (by linarith),max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    · rw [min_eq_right (by linarith),max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  rw [he]

theorem cauchy {F : ℝ → ℂ} {L : ℝ} (hl : 0 < L) (hf : Integrable F)
    (hh : Integrable (fun x => ‖F x‖^2)) (hs : ∀ x, x ∉ Icc 0 L → F x = 0) :
    ‖∫ x, F x‖^2 ≤ L * ∫ x, ‖F x‖^2 := by
  let a := ‖∫ x, F x‖
  have hp : 0 ≤ a := norm_nonneg _
  let g := (Icc (0:ℝ) L).indicator (fun _ => a^2/L)
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have he : (∫ x, g x) = a^2 := by
    unfold g
    rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,sub_zero,
      max_eq_left hl.le,smul_eq_mul,mul_div_cancel₀ _ hl.ne']
  have ht : (fun x => (2*a)*‖F x‖) ≤ (fun x => L*‖F x‖^2 + g x) := by
    intro x
    by_cases h : x ∈ Icc 0 L
    · simp only [g,indicator_of_mem h]
      rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ hl]
      linarith only [sq_nonneg (L*‖F x‖-a)]
    · simp [g,h,hs x h]
  have hv := integral_mono (hf.norm.const_mul (2*a)) ((hh.const_mul L).add hg) ht
  simp only [Pi.add_apply] at hv
  rw [integral_add (hh.const_mul L) hg,integral_const_mul,integral_const_mul,he] at hv
  change a^2 ≤ _
  have ha : a ≤ ∫ x, ‖F x‖ := norm_integral_le_integral_norm F
  linarith only [hv,mul_le_mul_of_nonneg_left ha hp]

end PrimeGaps.Strips.Overlap
