import RZTail
import RZRank

/-! The local endpoint correction contributes only a polynomial
prefactor, absorbed in the square-root exponential. -/
open Finset Real
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag.Window

lemma pay (h : ℕ) :
    2 * ((2*(h:ℝ)+1)*exp (-√(h:ℝ))) ≤ 34 * exp (-√(h:ℝ)/2) := by
  have b := Real.pow_div_factorial_le_exp (√(h:ℝ)/2) (by positivity) 2
  rw [div_pow,sq_sqrt (by positivity)] at b
  norm_num [Nat.factorial] at b
  have c := Real.add_one_le_exp (√(h:ℝ)/2)
  have k : 2*(2*(h:ℝ)+1) ≤ 34 * exp (√(h:ℝ)/2) := by
    linarith [Real.sqrt_nonneg (h:ℝ)]
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right k (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,←exp_add]
  congr 2
  ring

lemma pay_low {h : ℕ} (hh : 65536 ≤ h) : exp (-(h:ℝ)/128) ≤ exp (-√(h:ℝ)/2) := by
  have t : (65536:ℝ) ≤ h := by exact_mod_cast hh
  have j : √(h:ℝ) ≤ (h:ℝ)/64 := Real.sqrt_le_iff.mpr ⟨by positivity,by
    nlinarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) h)]⟩
  exact Real.exp_le_exp.mpr (by linarith)

theorem band {Y h : ℕ} {S : Finset ℕ} {E : Mask}
    (p : 0 < h) (n : S.card = 2*h) (d : DenseMask S E) :
    ((far Y h S E).card : ℝ) ≤ 34 * exp (-√(h:ℝ)/2) * (Y + (modulus S:ℝ)) :=
  (tails Y p n d).trans (mul_le_mul_of_nonneg_right (pay h) (by positivity))

#print axioms band
#print axioms pay_low
end FourSelmer.Diag.Window
