module

public import CasselsArithmetic.XDenominator

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace XWeight
variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {E : WeierstrassCurve F}
  (a : E.a₁ = 0) (b : E.a₃ = 0)
local notation "Pt" => E.toAffine.Point
local notation "NS" => E.toAffine.Nonsingular

omit [CharZero F] [DecidableEq F] in
theorem root_y {u y : F} (b : E.a₃ = 0) (a : E.a₁ = 0)
    (p : NS u 0) (q : NS u y) : y = 0 := by
  have f := p.1
  have g := q.1
  rw [equation_iff] at f g
  rw [a,b] at g
  exact sq_eq_zero_iff.mp (by linear_combination g - f)

omit [CharZero F] in
theorem den_step {u v x z : F} (p : NS u 0) (q : NS v 0) (ne : u ≠ v)
    (nx : v ≠ x) (t : (z-v)*(x-v) = slopeD E v) :
    den E u v * den E (-E.a₂-u-v) x = den E u z * den E v x := by
  let w := -E.a₂-u-v
  have r : slopeD E v = (v-u)*(v-w) := (third q p ne.symm).trans (by unfold w;ring)
  have l : (z-u)*(x-v) = (v-u)*(x-w) := by linear_combination t + r
  change den E u v * den E w x = _
  simp only [den,ite_eq_right ne.symm,ite_eq_right nx.symm]
  by_cases e : x = w
  · subst x
    have zu := sub_eq_zero.mp ((mul_eq_zero.mp (show (z-u)*(w-v) = 0 by rw [l];ring)).resolve_right
      (sub_ne_zero.mpr nx.symm))
    rw [ite_eq_left rfl,ite_eq_left zu,third p q ne]
    have eq : slopeD E w = (w-u)*(w-v) := by
      unfold slopeD at *
      unfold w at *
      linear_combination r
    rw [eq];unfold w;ring
  · have zu : z ≠ u := fun k => (mul_ne_zero (sub_ne_zero.mpr ne.symm) (sub_ne_zero.mpr e))
      (by rw [← l,k];ring)
    rw [ite_eq_right e,ite_eq_right zu,l]

include a b in
theorem law (T S P : Pt) (hT : T + T = 0) (hS : S + S = 0) :
    weight E T S * weight E (T+S) P = weight E T (S+P) * weight E S P := by
  rcases torsion_cases a b T hT with rfl|⟨u,p,rfl⟩
  · rw [zero_add];simp [weight]
  rcases torsion_cases a b S hS with rfl|⟨v,q,rfl⟩
  · rw [zero_add,add_zero];simp [weight]
  rcases P with _|⟨x,y,h⟩
  · change _ * weight E _ 0 = weight E _ (_+0) * _
    rw [add_zero];cases (Point.some u 0 p + Point.some v 0 q) <;> rfl
  by_cases ex : v = x
  · subst x
    obtain rfl := root_y b a q h
    rw [hS]
    by_cases ev : u = v
    · subst u
      rw [hS];simp [weight]
    rw [Point.add_of_X_ne ev]
    have c : E.toAffine.addX u v (E.toAffine.slope u v 0 0) = -E.a₂-u-v := by
      rw [slope_of_X_ne ev,addX,a];ring
    simp only [weight,c]
    unfold den
    rw [ite_eq_right (Ne.symm ev),ite_eq_left rfl]
    have nv : v ≠ -E.a₂-u-v := by
      intro e
      apply simple a b q
      rw [third q p (Ne.symm ev)]
      have : v - (-E.a₂-v-u) = 0 := by linear_combination e
      rw [this,mul_zero]
    rw [ite_eq_right nv,one_mul,third q p (Ne.symm ev)];ring
  have t := translate a b q h ex
  rw [Point.add_of_X_ne ex]
  by_cases e : u = v
  · subst u
    rw [hS]
    have nz : E.toAffine.addX v x (E.toAffine.slope v x 0 y) ≠ v := by
      intro w
      apply simple a b q
      rw [← t,w,sub_self,zero_mul]
    simp only [weight]
    unfold den
    rw [ite_eq_left rfl,ite_eq_right nz,ite_eq_right (Ne.symm ex),mul_one]
    exact t.symm
  rw [Point.add_of_X_ne e]
  have c : E.toAffine.addX u v (E.toAffine.slope u v 0 0) = -E.a₂-u-v := by
    rw [slope_of_X_ne e,addX,a];ring
  simp only [weight,c]
  exact den_step p q e ex t

end XWeight

end
end CasselsRelations.Arith
