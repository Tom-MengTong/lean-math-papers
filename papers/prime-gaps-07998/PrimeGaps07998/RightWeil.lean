import PrimeGaps07998.ArchTail

/-! Formula (S). The j=0 geometric term cancels exactly one pole.
The remaining density and the positive von Mangoldt series both have
coefficient minus one. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.PositiveSide
open MeasureTheory Filter Complex
open scoped ArithmeticFunction

def mainTerm (k : ℝ → ℂ) := ∫ u : ℝ, k u * (Real.exp (u/2):ℂ)
def tail (k : ℝ → ℂ) := ∫ u : ℝ, k u * (density u:ℂ)
def primeSum (k : ℝ → ℂ) :=
  ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n)

theorem pole_plus (k : ℝ → ℂ) : transform k (-I/2) = mainTerm k := by
  apply integral_congr_ae
  filter_upwards with u
  rw [ofReal_exp,ofReal_div,ofReal_ofNat]
  congr 2
  rw [← mul_div_assoc,mul_neg,I_mul_I]
  ring

theorem pole_minus (k : ℝ → ℂ) : transform k (I/2) = ∫ u, piece k 0 u := by
  apply integral_congr_ae
  filter_upwards with u
  rw [piece,ofReal_exp,← mul_div_assoc,I_mul_I]
  congr 2
  simp only [index,Nat.cast_zero]
  push_cast
  ring

theorem arch_right {k : ℝ → ℂ} {y : ℝ} (hk : Test k) (hy : 1 ≤ y) (hr : Away k y)
    (hc : GammaControl) (hs : GammaSeries) : arch k = -tail k - transform k (I/2) := by
  have hh := angular_series hk (hr.right hy 0 le_rfl) hc hs
  have h1 : HasSum (fun n => -(∫ u, piece k n u)) (arch k) :=
    hh.congr_fun (fun n => (gap_inv hk (hr.right hy) (pos n)).symm)
  have ht := (hasSum_nat_add_iff' 1).mpr h1
  rw [Finset.sum_range_one] at ht
  have he := ht.unique (tail_sum hk hy hr).neg
  rw [pole_minus]
  unfold tail
  rw [sub_neg_eq_add] at he
  exact eq_sub_iff_add_eq.mpr he

theorem formula {k : ℝ → ℂ} {y : ℝ} (hk : Test k) (hy : 1 ≤ y) (hr : Away k y)
    (hc : GammaControl) (hs : GammaSeries) :
    weilRHS k = mainTerm k - primeSum k - tail k := by
  have hneg (n : ℕ) : k (-Real.log n) = 0 :=
    hr.right hy _ (neg_nonpos.mpr (Real.log_natCast_nonneg _))
  rw [show weilRHS k = transform k (I/2) + transform k (-I/2) - primeSum k + arch k by
    simp only [weilRHS,hneg,add_zero,primeSum,arch]]
  rw [pole_plus,arch_right hk hy hr hc hs]
  ring

def L1 (k : ℝ → ℂ) : ℝ := ∫ u, ‖k u‖

theorem tail_bound {k : ℝ → ℂ} {y : ℝ} (hk : Test k) (hy : 1 ≤ y) (hr : Away k y) :
    ‖tail k‖ ≤ L1 k * (2 * Real.exp (-(5/2)*y)) := by
  unfold tail L1
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hk.integ.norm.mul_const _) ?_)
  filter_upwards with u
  by_cases hu : u < y
  · simp [hr u hu]
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (density_bound hy (le_of_not_gt hu)) (norm_nonneg _)

end PrimeGaps.PositiveSide
