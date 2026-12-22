import FamilyModel
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace FourSelmer.Family
open WeierstrassCurve.Affine
open WeierstrassCurve.Affine.Point
variable {d P M : ℚ}

lemma yzero {x y : ℚ} (h : (curve d P M).toAffine.Nonsingular x y)
    (ht : (2 : ℕ) • (Point.some x y h) = 0) :
    y = 0 ∧ (x = 0 ∨ x = -(2*d*P) ∨ x = 2*d*M) := by
  have hn : y = (curve d P M).toAffine.negY x y := by
    by_contra he
    rw [two_smul,add_self_of_Y_ne he] at ht
    cases ht
  have hy : y = 0 := by simp [negY,curve] at hn; linarith
  refine ⟨hy,?_⟩
  have hx := ((curve d P M).toAffine.equation_iff x y).mp h.1
  rw [cubic,hy] at hx
  simpa [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc] using hx.symm

lemma positive_double (n0 : ¬ IsSquare (-4*d^2*P*M))
    {x y : ℚ} (h : (curve d P M).toAffine.Nonsingular x y) (hne : y ≠ (curve d P M).toAffine.negY x y) :
    ∃ z : ℚ, 0 < z^2 ∧ ((2:ℕ) • (Point.some x y h)).xRep 0 = z^2 := by
  have hy : y ≠ 0 := by intro he; apply hne; simp [he,negY,curve]
  have hx := ((curve d P M).toAffine.equation_iff x y).mp h.1
  have hden : 4*x^3 + (curve d P M).toAffine.b₂*x^2 + 2*(curve d P M).toAffine.b₄*x + (curve d P M).toAffine.b₆ = (2*y)^2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, curve] at hx ⊢
    linear_combination -4 * hx
  have hnum : x^4 - (curve d P M).toAffine.b₄*x^2 - 2*(curve d P M).toAffine.b₆*x - (curve d P M).toAffine.b₈ = (x^2+4*d^2*P*M)^2 := by
    simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve]
    ring
  have nz : x^2+4*d^2*P*M ≠ 0 := by
    intro hzero
    exact n0 ⟨x,by linear_combination -hzero⟩
  refine ⟨(x^2+4*d^2*P*M)/(2*y),sq_pos_of_ne_zero (div_ne_zero nz
    (mul_ne_zero (by norm_num) hy)),?_⟩
  rw [two_smul,xRep_add_self_of_Y_ne h hne,hden,hnum,div_pow]
  rfl

lemma no_half (n0 : ¬ IsSquare (-4*d^2*P*M))
    (np : ¬ IsSquare (-(2*d*P))) (ns : ¬ IsSquare (2*d*M)) (t q : (curve d P M).toAffine.Point)
    (ht : (2:ℕ) • t = 0) (hq : (2:ℕ) • q = t) : t = 0 := by
  cases t with
  | zero => rfl
  | some a b hab =>
    obtain ⟨_,ha⟩ := yzero hab ht
    cases q with
    | zero => exact hq.symm
    | some x y h =>
      by_cases he : y = (curve d P M).toAffine.negY x y
      · rw [two_smul, add_self_of_Y_eq he] at hq
        exact hq.symm
      obtain ⟨z,hz,heq⟩ := positive_double n0 h he
      rw [hq] at heq
      change a = z^2 at heq
      rcases ha with ha|ha|ha
      · linarith
      · exact (np ⟨z,by rw [← ha,heq,sq]⟩).elim
      · exact (ns ⟨z,by rw [← ha,heq,sq]⟩).elim
end FourSelmer.Family
