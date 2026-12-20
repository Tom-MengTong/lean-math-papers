module

public import CasselsArithmetic.QuarticSlope
public import CasselsArithmetic.QuarticCenter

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

include a b
omit [CharZero F] in
theorem affine {r s t x y d c : F} (ht : NS t 0) (p : NS x y)
    (k : c^2 = 3*t+E.a₂ + 2*d) (v : XWeight.slopeD E t = d^2)
    (er : r-t = d) (es : s = d*c) (nx : x ≠ r) :
    let m := E.toAffine.slope r x s y
    let X := E.toAffine.addX r x m - t
    let Y := E.toAffine.addY r x s m
    plus d c (x-t) y * X = d*((x-t)-d)^2 ∧
    plus d c (x-t) y * Y = d*c*((x-t)^2-d^2) ∧
    plus d c (x-t) y * X^2 = d^2*plus d c (x-t) (-y) := by
  intro m X Y
  apply translate (curve a b ht v k p) (by rw [← er];exact mt sub_left_inj.mp nx) (m:=m)
  · rw [← es,← er]
    dsimp [m]
    rw [slope_of_X_ne nx.symm]
    field_simp
    ring
  · dsimp only [X,addX]
    rw [a,k]
    linear_combination -er
  · dsimp only [X,Y,addY,negY,negAddY]
    rw [a,b,es,← er]
    ring

def action (E : WeierstrassCurve F) (t d c R S V Q : F) :=
  let g := R+S*d+Q*d^2
  shape E t (d^2*g-V*d^3*c) (-2*d*g+2*c^2*(R+Q*d^2))
    (2*c*(R-Q*d^2)) (g+V*d*c)

omit a b [DecidableEq F] [CharZero F] in
theorem action_some (t d c R S V Q : F) {x y : F} (p : NS x y) :
    action E t d c R S V Q (.some x y p) =
    R*plus d c (x-t) y + S*(d*((x-t)-d)^2) +
      V*(d*c*((x-t)^2-d^2)) + Q*(d^2*plus d c (x-t) (-y)) := by
  unfold action shape plus
  ring

end Quartic
end
end CasselsRelations.Arith
