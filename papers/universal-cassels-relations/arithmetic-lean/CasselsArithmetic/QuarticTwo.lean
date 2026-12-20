module

public import CasselsArithmetic.QuarticWeight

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

include a b in
theorem order_two {U : Pt} (hU : U+U=0) : Preserves U (weight E U) := by
  rcases XWeight.torsion_cases a b U hU with rfl|⟨t,ht,rfl⟩
  · simpa only [show weight E 0 = fun _ => 1 from funext trivial] using
      (identity (E:=E))
  intro f hf
  obtain ⟨r,s,v,d,rfl⟩ := at_center t hf
  let ν := XWeight.slopeD E t
  have k : (fun P => weight E (.some t 0 ht) P *
      shape E t r s v d (.some t 0 ht + P)) =
      shape E t (d*ν^2) (s*ν) (-v*ν) r := by
    funext P
    rw [twice a b hU]
    rcases P with _|⟨x,y,p⟩
    · rw [← Point.zero_def,add_zero]
      simp only [shape,XWeight.weight]
      ring
    by_cases ex : x = t
    · subst x
      obtain rfl := XWeight.root_y b a ht p
      rw [hU]
      simp only [XWeight.weight,XWeight.den,ite_true,shape,ν]
      ring
    rw [Point.add_of_X_ne (Ne.symm ex)]
    let m := E.toAffine.slope t x 0 y
    let X := E.toAffine.addX t x m - t
    have e : X*(x-t) = ν := XWeight.translate a b ht p (Ne.symm ex)
    have g : m*(x-t) = y := by
      unfold m
      rw [slope_of_X_ne (Ne.symm ex)]
      field_simp
      ring
    have q : E.toAffine.addY t x 0 m = -m*X := by
      unfold X
      rw [addY,negY,negAddY,a,b]
      ring
    simp only [shape,XWeight.weight,XWeight.den,ite_eq_right ex]
    rw [q]
    change (x-t)^2*(r+s*X+v*(-m*X)+d*X^2) = _
    rw [← e,← g]
    ring
  rw [k]
  exact of_shape _ _ _ _ _

end Quartic
end
end CasselsRelations.Arith
