module

public import CasselsArithmetic.Models
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

section Pair
variable {G : Type} [AddCommGroup G] (P : G) (h : P+P = 0)

def pairSub : AddSubgroup G where
  carrier := {x | x = 0 ∨ x = P}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl|rfl) (rfl|rfl) <;> simp [h]
  neg_mem' := by
    rintro x (rfl|rfl) <;> simp [neg_eq_of_add_eq_zero_left h]

def boolEquiv (ne : P ≠ 0) : Bool ≃ pairSub P h :=
  Equiv.ofBijective (fun b : Bool => if b then ⟨0,Or.inl rfl⟩ else ⟨P,Or.inr rfl⟩) (by
    constructor
    · intro a b eq
      have e := congrArg Subtype.val eq
      cases a <;> cases b
      · rfl
      · exact (ne e).elim
      · exact (ne e.symm).elim
      · rfl
    · rintro ⟨x,hx⟩
      rcases hx with rfl|rfl
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩)

theorem sum_pair (ne : P ≠ 0) [Fintype (pairSub P h)] {R : Type} [AddCommMonoid R]
    (f : G → R) : (∑ Q : pairSub P h, f Q.val) = f 0 + f P := by
  rw [← Equiv.sum_comp (boolEquiv P h ne),Fintype.sum_bool]
  rfl
end Pair

variable (a b : ℚ) [(model a b).IsElliptic]

theorem at_zero : ((model a b)⁄ℚ).toAffine.Nonsingular 0 0 := by
  apply equation_iff_nonsingular.mp
  rw [equation_iff]
  simp [model]

def marked : ((model a b)⁄ℚ).toAffine.Point := .some 0 0 (at_zero a b)

theorem marked_ne : marked a b ≠ 0 := Point.some_ne_zero _

theorem marked_twice : marked a b + marked a b = 0 := by
  apply Point.add_self_of_Y_eq
  simp [negY,model]

def subgroup := pairSub (marked a b) (marked_twice a b)
instance : Finite (subgroup a b) :=
  Finite.of_equiv Bool (boolEquiv _ _ (marked_ne a b))

theorem card_subgroup : Nat.card (subgroup a b) = 2 :=
  (Nat.card_congr (boolEquiv _ _ (marked_ne a b))).symm.trans (by simp)

def quotientModel : WeierstrassCurve ℚ := ⟨0,a,0,-4*b,-4*a*b⟩
def shift (a : ℚ) : VariableChange ℚ := ⟨1,-a,0,0⟩

omit [(model a b).IsElliptic] in
theorem shifted : shift a • quotientModel a b = partner a b := by
  ext <;> simp [shift,quotientModel,partner,model,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆] <;> ring

section
variable {L : Type} [Field L] (u v x y : L)
theorem translated (hx : x ≠ 0) (e : y^2 = x^3 + u*x^2 + v*x) :
    (y/x)^2 - u - x = v/x ∧ - (y/x * (v/x - x) + y) = -v*y/x^2 := by
  constructor
  · field_simp
    linear_combination e
  · field_simp
    ring

theorem velu_equation (hx : x ≠ 0) (e : y^2 = x^3 + u*x^2 + v*x) :
    (y + -v*y/x^2)^2 = (x + v/x)^3 + u*(x + v/x)^2 + (-4*v)*(x+v/x) + -4*u*v := by
  field_simp
  linear_combination (x^2 - v)^2 * e

end
end
end CasselsRelations.Arith
