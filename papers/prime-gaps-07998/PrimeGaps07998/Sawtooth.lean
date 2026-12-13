import PrimeGaps07998.JumpKernel
import PrimeGaps07998.SharpSplit

/-! Both real endpoints use exactly the same Fejér polynomial. The
integer endpoint convention agrees with the original quotient hit count. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Osc

theorem nat_period (k d : ℕ) (t : ℝ) : e (k*(t-d)) = e (k*t) := by
  rw [mul_sub,show (k:ℝ)*d = ((k*d:ℤ):ℝ) by push_cast;rfl,e_period]

theorem positive_error {J : ℕ} (hj : 0 < J) {t : ℝ} (ht : 0 ≤ t) :
    |poly J t - (t-⌊t⌋₊-1/2)| ≤ charge J t := by
  have h := major hj (sub_nonneg.mpr (Nat.floor_le ht))
    (by linarith [Nat.lt_floor_add_one t])
  simpa only [error,poly,charge,jump,F,geom,nat_period] using h

theorem paired_error {J : ℕ} (hj : 0 < J) {Y Z : ℝ} (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
    |Sharp.saw Y Z + (poly J Z - poly J Y)| ≤ charge J Y + charge J Z := by
  rw [show Sharp.saw Y Z + (poly J Z - poly J Y) =
    (poly J Z - (Z-⌊Z⌋₊-1/2)) - (poly J Y - (Y-⌊Y⌋₊-1/2)) by
    unfold Sharp.saw Sharp.hits;ring,abs_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (positive_error hj hy) (positive_error hj hz))

def delta (J : ℕ) (Y Z : ℝ) :=
  ∑ k ∈ Icc 1 J, (coeff J k:ℂ) * (e (k*Z) - e (k*Y))

theorem real_mul_im (a : ℝ) (z : ℂ) : ((a:ℂ) * z).im = a*z.im := by
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]

theorem delta_im (J : ℕ) (Y Z : ℝ) :
    (delta J Y Z).im = poly J Z - poly J Y := by
  simp only [delta,Complex.im_sum,real_mul_im,Complex.sub_im,poly]
  simp only [mul_sub,sum_sub_distrib]

theorem real_total {ι : Type*} (s : Finset ι) {J : ℕ} (hj : 0 < J) (Y Z v : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ Y i ∧ 0 ≤ Z i) :
    |∑ i ∈ s, v i * Sharp.saw (Y i) (Z i)| ≤
      ‖∑ i ∈ s, (v i:ℂ) * delta J (Y i) (Z i)‖ +
      ∑ i ∈ s, |v i| * (charge J (Y i) + charge J (Z i)) := by
  let S := ∑ i ∈ s, (v i:ℂ) * delta J (Y i) (Z i)
  let A := ∑ i ∈ s, v i * Sharp.saw (Y i) (Z i)
  have he : |A + S.im| ≤ ∑ i ∈ s, |v i| * (charge J (Y i) + charge J (Z i)) := by
    unfold A S
    rw [Complex.im_sum,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [real_mul_im,delta_im,← mul_add,abs_mul]
    exact mul_le_mul_of_nonneg_left (paired_error hj (hp i hi).1 (hp i hi).2) (abs_nonneg _)
  have ht := abs_sub S.im (A+S.im)
  rw [show S.im - (A+S.im) = -A by ring,abs_neg] at ht
  exact ht.trans (add_le_add (Complex.abs_im_le_norm _) he)

end PrimeGaps.Fejer
