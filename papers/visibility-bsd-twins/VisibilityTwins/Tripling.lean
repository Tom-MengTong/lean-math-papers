module

public import VisibilityTwins.Curves

@[expose] public section

/-! The division test proved from the actual mathlib group law. -/
namespace VisibilityTwins
open WeierstrassCurve Affine Affine.Point

def psi {R : Type*} [CommRing R] (a b x : R) :=
  3*x^4 + 4*a*x^3 + 6*b*x^2 - b^2

variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]
variable {a b x y : k}

lemma triple_iff {G : Type*} [AddCommGroup G] (P : G) :
    (3:ℕ) • P = 0 ↔ P + P = -P := by
  rw [show (3:ℕ) = 2+1 by rfl, add_smul, two_smul, one_smul, add_eq_zero_iff_eq_neg]

omit [CharZero k] [DecidableEq k] in
lemma psi_eq (h : (C a b).Equation x y) :
    psi a b x = 4*y^2*(3*x+a) - (3*x^2+2*a*x+b)^2 := by
  rw [equation] at h
  rw [psi, h]
  ring

theorem triple_some (h : (C a b).Nonsingular x y) :
    (3:ℕ) • some x y h = 0 ↔ psi a b x = 0 := by
  rw [triple_iff, psi_eq h.1]
  by_cases hy : y = (C a b).negY x y
  · rw [add_self_of_Y_eq hy, zero_eq_neg]
    have hv := ((C a b).nonsingular_iff x y).mp h
    have hne : 3*x^2+2*a*x+b ≠ 0 := by
      have hxx := hv.2.resolve_right (not_not.mpr hy)
      simpa [C, ne_comm] using hxx
    have hy0 : y = 0 := by
      rw [negY_eq] at hy
      linear_combination hy / 2
    simp [some_ne_zero, hy0, hne]
  · have hyy : y ≠ 0 := by
      intro hzero
      apply hy
      rw [negY_eq, hzero, _root_.neg_zero]
    rw [add_self_of_Y_ne hy, neg_some, some.injEq, slope_of_Y_ne rfl hy]
    rw [negY_eq]
    let l := (3*x^2+2*a*x+b)/(2*y)
    have hs : (3*x^2+2*(C a b).a₂*x+(C a b).a₄-(C a b).a₁*y)/(y - -y) = l := by
      simp only [C,l,zero_mul,sub_zero,sub_neg_eq_add,two_mul]
    rw [hs]
    have he : (C a b).addX x x l = x ↔
        4*y^2*(3*x+a) - (3*x^2+2*a*x+b)^2 = 0 := by
      simp only [addX,C,l,zero_mul,add_zero]
      field_simp
      constructor <;> intro hh <;> linear_combination -hh
    constructor
    · exact fun hh => he.mp hh.1
    · intro hh
      refine ⟨he.mpr hh,?_⟩
      rw [addY, negAddY, he.mpr hh]
      simp [C]

end VisibilityTwins
