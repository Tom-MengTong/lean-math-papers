module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The three curves of the paper as mathlib Weierstrass models. -/
namespace VisibilityTwins

open WeierstrassCurve

variable {K : Type*} [CommRing K]

/-- The model y² = x(x² + ax + b). -/
def C (a b : K) : Affine K := ⟨0,a,0,b,0⟩

def E (D : K) := C (25350*D) (2471625*D^2)
def Twin (D : K) := C (-50700*D) (632736000*D^2)
def Aux (D : K) := C (-199290*D) (9930136905*D^2)

lemma equation (a b x y : K) :
    (C a b).Equation x y ↔ y^2 = x*(x^2+a*x+b) := by
  rw [Affine.equation_iff]
  simp only [C, zero_mul, add_zero]
  ring_nf

lemma negY_eq (a b x y : K) : (C a b).negY x y = -y := by
  simp [C, Affine.negY]

lemma disc (a b : K) : (C a b).Δ = 16*b^2*(a^2-4*b) := by
  simp only [Δ,b₂,b₄,b₆,b₈,C]
  ring

lemma coeff (a b : K) : (C a b).c₄ = 16*(a^2 - 3*b) := by
  simp only [c₄,b₂,b₄,C]
  ring

/-- The discriminants here refer to the displayed equations, before minimizing. -/
theorem model_discs (D : K) :
    (E D).Δ = 2^12*(3^6*5^9*13^9*D^6) ∧
    (Twin D).Δ = 2^24*(3^6*5^9*13^9*D^6) ∧
    (Aux D).Δ = -(2^12*3^9*5^3*13^3*257^6*D^6) := by
  simp only [E,Twin,Aux,disc]
  exact ⟨by ring, by ring, by ring⟩

theorem j_identities (D : K) :
    (E D).c₄^3 = 257^3*(E D).Δ ∧ (Twin D).c₄^3 = 17^3*(Twin D).Δ := by
  simp only [E,Twin,coeff,disc]
  exact ⟨by ring, by ring⟩

section
variable {k : Type*} [Field k] [CharZero k] {D : k}

lemma E_smooth (h : D ≠ 0) : (E D).Δ ≠ 0 := by
  rw [(model_discs D).1]
  exact by norm_num; exact h

lemma twin_smooth (h : D ≠ 0) : (Twin D).Δ ≠ 0 := by
  rw [(model_discs D).2.1]
  exact by norm_num; exact h

lemma aux_smooth (h : D ≠ 0) : (Aux D).Δ ≠ 0 := by
  rw [(model_discs D).2.2]
  exact by norm_num; exact h

end
end VisibilityTwins
