import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The last local comparison in §8. Keep both exceptional roots.
Bits use the convention that a vanishing character is not positive. -/
open Finset
namespace FourSelmer.Signs
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {l k : F}

theorem affine_sum (ho : ringChar F ≠ 2) (hl : l ≠ 0) (k : F) :
    ∑ x : F, quadraticChar F (l*x+k) = 0 := by
  exact ((Equiv.mulLeft₀ l hl).trans (Equiv.addRight k)).sum_comp (quadraticChar F)
    |>.trans (quadraticChar_sum_zero ho)

theorem product_sum (ho : ringChar F ≠ 2) (l : F) (hk : k ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (l*x+k) = -quadraticChar F l := by
  classical
  have he : ∑ x : F, quadraticChar F (l+k*x⁻¹) = 0 := by
    have h := Equiv.sum_comp (Equiv.inv F) (fun x : F => quadraticChar F (k*x+l))
    simpa only [Equiv.inv_apply, add_comm l] using h.trans (affine_sum ho hk l)
  have hx (x : F) : quadraticChar F x * quadraticChar F (l*x+k) =
      quadraticChar F (l+k*x⁻¹) - (if x=0 then quadraticChar F l else 0) := by
    by_cases h : x = 0
    · simp [h]
    rw [ite_eq_right h,sub_zero,← map_mul,show x*(l*x+k) = x^2*(l+k*x⁻¹) by field_simp,
      map_mul,quadraticChar_sq_one' h,one_mul]
  simp_rw [hx]
  rw [sum_sub_distrib,he]
  simp

def sign (x : F) : ℤ := if quadraticChar F x = 1 then 1 else -1

theorem sign_formula (x : F) :
    sign x = quadraticChar F x - (if x = 0 then 1 else 0) := by
  by_cases h : x = 0
  · simp [h,sign]
  rcases quadraticChar_dichotomy h with hh | hh <;> simp [sign,h,hh]

theorem sign_sum (ho : ringChar F ≠ 2) : (∑ x : F, sign x) = -1 := by
  classical
  simp only [sign_formula,sum_sub_distrib,quadraticChar_sum_zero ho]
  simp

theorem sign_product_sum (ho : ringChar F ≠ 2) (hl : l ≠ 0) (hk : k ≠ 0) :
    ∑ x : F, sign x * sign (l*x+k) =
      -quadraticChar F l - quadraticChar F k - quadraticChar F (-k/l) := by
  classical
  have hz (x : F) : l*x+k=0 ↔ x = -k/l := by
    rw [eq_div_iff hl,mul_comm x,← eq_neg_iff_add_eq_zero]
  have hn : -k/l ≠ 0 := div_ne_zero (neg_ne_zero.mpr hk) hl
  have h1 (x : F) : sign x * sign (l*x+k) =
      quadraticChar F x * quadraticChar F (l*x+k) -
      (if x=0 then quadraticChar F k else 0) -
      (if x = -k/l then quadraticChar F (-k/l) else 0) := by
    simp only [sign_formula,hz]
    by_cases h : x=0
    · simp [h,Ne.symm hn]
    by_cases h' : x= -k/l
    · simp only [ite_eq_right h,ite_eq_left h',sub_zero]; rw [h']; ring
    · simp [h,h']
  simp_rw [h1]
  rw [sum_sub_distrib,sum_sub_distrib,product_sum ho l hk]
  simp

#print axioms product_sum
#print axioms sign_product_sum
end
end FourSelmer.Signs
