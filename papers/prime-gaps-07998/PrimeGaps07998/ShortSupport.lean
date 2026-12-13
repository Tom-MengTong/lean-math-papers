import PrimeGaps07998.EmptyCore
import PrimeGaps07998.ContinuousMain

/-! A fixed compact strip in the logarithmic coordinate is covered by
O_a(log M) ordinary intervals of length M. No changes to the test. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Wings

theorem on_strip {a x : ℝ} (hx : 0 < x) (ht : 14 ≤ bandwidth a x)
    {u : ℝ} (hu : u ∈ strip) :
    x/2 ≤ start a x (-6) ∧ start a x (-6) ≤ start a x u ∧ start a x u ≤ 2*x ∧
    start a x u - start a x (-6) ≤ (20*a)*logM x*Real.sqrt x := by
  have hT : 0 < bandwidth a x := by linarith
  have hA := show -6 < u from hu.1
  have hB := show u ≤ 6 from hu.2
  have hh : (7:ℝ)/bandwidth a x ≤ 1-1/2 := by
    rw [div_le_iff₀ hT]; linarith
  have h0 : -5 / bandwidth a x + 1 ≤ Real.exp ((-6+1) / bandwidth a x) := by
    convert Real.add_one_le_exp ((-6+1)/bandwidth a x) using 2
    norm_num
  have h1 : Real.exp ((u+1) / bandwidth a x) ≤ 1 + ((2:ℝ)/1)*(7/bandwidth a x) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hT.le)).trans
      (exp_core (by positivity) one_pos (by norm_num) hh)
  have he : x / bandwidth a x = Real.sqrt x * (a*logM x) := by
    have hs := Real.sqrt_pos.mpr hx
    rw [bandwidth,div_div_eq_mul_div,div_eq_iff hs.ne']
    nlinarith only [congrArg (fun r => r * (a*logM x)) (Real.sq_sqrt hx.le)]
  unfold start
  refine ⟨?_,mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hT.le)) hx.le,?_,?_⟩
  · have hs : -(1/2:ℝ) ≤ -5 / bandwidth a x := by rw [le_div_iff₀ hT]; linarith
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  · rw [mul_comm 2 x]
    exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  · rw [← mul_sub]
    calc
      _ ≤ x * (20 / bandwidth a x) := by
        apply mul_le_mul_of_nonneg_left _ hx.le
        have hp : (0:ℝ) ≤ 1/bandwidth a x := by positivity
        refine (sub_le_sub h1 h0).trans ?_
        simp only [div_eq_mul_inv] at hp ⊢
        linarith
      _ = 20 * (x / bandwidth a x) := by ring
      _ = _ := by rw [he]; ring

end PrimeGaps.Sharp
