import LabelScale
open Real
namespace FourSelmer.NormGrid
noncomputable section
variable {X Y K : ℝ} {Q : Finset ℕ} {h : ℕ} {F : Quad}

namespace Quad
structure Bounds (F : Quad) (X : ℝ) (h : ℕ) : Prop where
  D : (F.D:ℝ) ≤ cap h 321
  P : (F.P:ℝ) ≤ cap h 81 * √X
  pos : 2 ≤ F.P
  logP : log (2*(F.P:ℝ)) ≤ cap h 2

lemma Bounds.high (H : F.Bounds X h) (hx : 0 ≤ X) :
    (F.P:ℝ)^(151/100:ℝ) ≤ cap h 162 * X^(151/200:ℝ) := by
  have hc := cap_pos h 81
  have h1 : 1 ≤ cap h 81 := one_le_exp_iff.mpr (by positivity)
  have hv : cap h 81 ^ (151/100:ℝ) ≤ cap h 162 := by
    refine (rpow_le_rpow_of_exponent_le h1 (show (151/100:ℝ) ≤ 2 by norm_num)).trans_eq ?_
    rw [rpow_two,cap_pow]; norm_num
  refine (rpow_le_rpow (Nat.cast_nonneg F.P) H.P (show (0:ℝ) ≤ 151/100 by norm_num)).trans ?_
  rw [mul_rpow hc.le (sqrt_nonneg _),Real.sqrt_eq_rpow,←rpow_mul hx,
    show (1/2:ℝ)*(151/100)=151/200 by norm_num]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

lemma Bounds.target_bound (H : F.Bounds X h) (hx : 0 ≤ X) (hk : K ≤ cap h 1) :
    F.target K X ≤ cap h 2410 * X^(787/1000:ℝ) := by
  have ha := H.high hx
  have hd := H.D
  have hc := cap_pos h 1
  have hc' := cap_pos h 321
  have hc'' := cap_pos h 162
  unfold target
  calc
    _ ≤ cap h 1 * cap h 321 ^ 7 * (cap h 162 * X^(151/200:ℝ)) * X^(4/125:ℝ) := by gcongr
    _ = (cap h 1 * cap h 321 ^ 7 * cap h 162) * (X^(151/200:ℝ) * X^(4/125:ℝ)) := by ring
    _ = _ := by
      rw [cap_pow,cap_mul,cap_mul,← rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
      norm_num

lemma Bounds.main_bound (H : F.Bounds X h) (hx : 0 ≤ X) (hk : K ≤ cap h 1) :
    F.main K ≤ cap h 807 * X := by
  have hd := H.D
  have hP := H.P
  have hl := H.logP
  have hP' : (2:ℝ) ≤ F.P := by exact_mod_cast H.pos
  have hl' : 0 ≤ log (2*(F.P:ℝ)) := Real.log_nonneg (by linarith)
  have hc := cap_pos h 1
  have hc' := cap_pos h 321
  have hc'' := cap_pos h 81
  unfold main
  calc
    _ ≤ cap h 1 * cap h 321 ^ 2 * (cap h 81 * √X)^2 * cap h 2 := by gcongr
    _ = (cap h 1 * cap h 321 ^ 2 * cap h 81 ^ 2 * cap h 2) * X := by
      rw [mul_pow,Real.sq_sqrt hx]; ring
    _ = _ := by simp only [cap_pow,cap_mul]; norm_num

lemma err_unit (F : Quad) (hx : 1 ≤ X) (hp : 0 ≤ K) : F.err K 1 ≤ F.target K X := by
  simp only [err,target,Nat.cast_one,mul_one]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx (by norm_num))

#print axioms Bounds.target_bound
#print axioms Bounds.main_bound
end Quad
end
end FourSelmer.NormGrid
