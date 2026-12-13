import PrimeGaps07998.Rotation

/-! Uniform error for one mode. The bound scales with j^12 before
summation, avoiding a worst-frequency charge on the central knot. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier.Cert
open Finset
open scoped Real

def approxCos (i j : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ range 12, (cosInt (phase i j n):ℝ)/T * (step j*y)^n / (Nat.factorial n:ℝ)

theorem table_error (h : PhaseBatch 0 512) (i j : ℕ) (hj : j ≤ 324)
    {y : ℝ} (hy : |y| ≤ D) :
    |localPoly (angle i j) (step j*y) 12 - approxCos i j y| ≤ 150/10^15 := by
  have h5 : |step j*y| ≤ 5 := (step_bound hy j).trans
    (by linarith [show (j:ℝ) ≤ 324 by exact_mod_cast hj])
  rw [localPoly,approxCos,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ range 12, (1/10^15:ℝ) *
        (|step j*y|^n / (Nat.factorial n:ℝ)) := by
      apply sum_le_sum
      intro n _
      rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial n)),abs_sub_comm,
        ← mul_div_assoc (1/10^15:ℝ)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (rotation_bound h i j n) (pow_nonneg (abs_nonneg (step j*y)) n))
        (Nat.cast_nonneg (α := ℝ) (Nat.factorial n))
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [bounded_coeff h5]

theorem approx_error (h : PhaseBatch 0 512) (i j : ℕ) (hj : j ≤ 324)
    {y : ℝ} (hy : |y| ≤ D) :
    |Real.cos (2*π*arg i y*j) - approxCos i j y| ≤
      (j:ℝ)^12 / (80^12*L) + 1/10^12 := by
  have hb := local_error (angle i j) (step j*y) 11
  change |_ - localPoly _ _ 12| ≤ |step j*y|^12 / L at hb
  have hr := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (step_bound hy j) 12) posL.le
  rw [div_pow,div_div] at hr
  refine (abs_sub_le _ (Real.cos (angle i j + step j*y)) _).trans
    (add_le_add (shift_error hy i j hj) ((abs_sub_le _ (localPoly (angle i j) (step j*y) 12) _).trans
      (add_le_add (hb.trans hr) (table_error h i j hj hy))) |>.trans ?_)
  linarith

end PrimeGaps.Fourier.Cert
