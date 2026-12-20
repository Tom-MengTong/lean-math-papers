module

public import CasselsArithmetic.XAction
public import CasselsArithmetic.QuarticShape

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quartic
variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {E : WeierstrassCurve F}
  (a : E.a₁ = 0) (b : E.a₃ = 0)
local notation "Pt" => E.toAffine.Point
local notation "NS" => E.toAffine.Nonsingular
set_option maxHeartbeats 1500000

def abscissa (E : WeierstrassCurve F) : E.toAffine.Point → F
  | .zero => 0
  | .some x _ _ => x

def plus (d c x y : F) := (x-d)^2 + 2*c*(y+c*x)

def weight (E : WeierstrassCurve F) : E.toAffine.Point → E.toAffine.Point → F
  | .some r s h, .some x y _ =>
    if s = 0 then XWeight.den E r x ^ 2 else
    let t := abscissa E (Point.some r s h + Point.some r s h)
    if x = r ∧ y = -s then 4 * (r-t)*s^2
    else plus (r-t) (s/(r-t)) (x-t) y
  | _, _ => 1

omit [CharZero F] in
theorem origin (P : Pt) : weight E P 0 = 1 := by cases P <;> rfl

omit [CharZero F] in
theorem trivial (P : Pt) : weight E 0 P = 1 := by cases P <;> rfl

omit [CharZero F] in
theorem fourth {x : Pt} (h : (4:ℕ) • x = 0) : x+x+(x+x) = 0 := by
  rw [← two_nsmul,← two_nsmul,smul_smul]
  exact h

include a b in
theorem twice {x : Pt} (h : x+x = 0) (p : Pt) :
    weight E x p = XWeight.weight E x p ^ 2 := by
  rcases XWeight.torsion_cases a b _ h with rfl | ⟨u,hu,rfl⟩
  · cases p <;> simp [weight,XWeight.weight]
  · cases p <;> simp [weight,XWeight.weight]

end Quartic
end
end CasselsRelations.Arith
