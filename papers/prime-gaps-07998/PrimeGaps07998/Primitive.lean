import PrimeGaps07998.CheckPoly

/-! Exact primitive on sign-certified intervals. The integer L cancels
all twelve denominators, including the one from the highest degree. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier.Cert
open Finset MeasureTheory Set

theorem anti_eq (b : ℕ → ℤ) (a c : ℤ) :
    (L:ℝ) * (∫ y in (a:ℝ)..c, pval b y) = (anti b c:ℝ) - (anti b a:ℝ) := by
  have hi : ∀ n ∈ range 12, IntervalIntegrable (fun y : ℝ => (b n:ℝ)*y^n) volume a c :=
    fun n _ => (show Continuous (fun y : ℝ => (b n:ℝ)*y^n) by fun_prop).intervalIntegrable _ _
  unfold pval anti
  rw [intervalIntegral.integral_finsetSum hi,mul_sum,isum_eq,isum_eq,Int.cast_sum,Int.cast_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hd : n+1 ∣ L := Nat.dvd_factorial (by omega) (mem_range.mp hn)
  have hz : (0:ℝ) < ↑(n+1:ℕ) := by positivity
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Nat.cast_div hd hz.ne',
    Nat.cast_add,Nat.cast_one]
  field_simp

def charge (b : ℕ → ℤ) (x : ℤ) (d : ℕ) : ℝ :=
  (L:ℝ) * ∫ y in ((x:ℝ)-d)..((x:ℝ)+d), |pval b y|

theorem cell_deviation (b : ℕ → ℤ) (x : ℤ) (d : ℕ) (hx : |(x:ℝ)| + d ≤ D)
    {y : ℝ} (hy : y ∈ Icc ((x:ℝ)-d) ((x:ℝ)+d)) :
    |pval b y - (val b x:ℝ)| ≤ (d:ℝ) * slope b := by
  have hr : |y-x| ≤ (d:ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2]
  have hv : |y| ≤ (D:ℝ) := by
    rw [show y = y - x + x by ring]
    exact (abs_add_le _ _).trans (by linarith)
  rw [val_eq,mul_comm (d:ℝ)]
  exact (variation b hv (by linarith [Nat.cast_nonneg (α := ℝ) d] : |(x:ℝ)| ≤ D)).trans
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

theorem coarse_bound (b : ℕ → ℤ) (x : ℤ) (d : ℕ) (hx : |(x:ℝ)| + d ≤ D) :
    charge b x d ≤ (coarse b x d:ℝ) := by
  have hi := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [Nat.cast_nonneg (α := ℝ) d] : (x:ℝ) - d ≤ x + d)
    ((pval_cont b).abs.intervalIntegrable _ _)
    (intervalIntegrable_const (c := |(val b x:ℝ)| + (d:ℝ) * slope b)) (fun y hy => by
      have h := abs_sub_le (pval b y) (val b x:ℝ) 0
      simp only [sub_zero] at h
      linarith only [h,cell_deviation b x d hx hy])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  refine (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) L)).trans ?_
  unfold coarse
  push_cast
  rw [Nat.cast_natAbs,Int.cast_abs]
  apply le_of_eq
  ring

end PrimeGaps.Fourier.Cert
