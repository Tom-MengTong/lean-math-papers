module

public import CasselsArithmetic.ThetaFactor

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

def slopeD (E : WeierstrassCurve F) (x : F) := 3*x^2+2*E.a₂*x+E.a₄
def den (E : WeierstrassCurve F) (u x : F) := if x = u then slopeD E u else x-u
def weight (E : WeierstrassCurve F) : E.toAffine.Point → E.toAffine.Point → F
  | .some u _ _, .some x _ _ => den E u x
  | _, _ => 1

omit [CharZero F] in
theorem weight_neg (T P : Pt) : weight E T (-P) = weight E T P := by
  rcases P with _|⟨x,y,h⟩
  · rw [show - (Point.zero : Pt) = 0 from neg_zero]; rfl
  · rw [Point.neg_some]; cases T <;> rfl

include a b
theorem torsion_cases (T : Pt) (h : T + T = 0) :
    T = 0 ∨ ∃ u : F, ∃ H : NS u 0, T = .some u 0 H := by
  rcases T with _|⟨x,y,H⟩
  · exact .inl rfl
  have z : y = 0 := by
    by_contra n
    have ne : y ≠ E.toAffine.negY x y := by
      simp only [negY,a,b,zero_mul,sub_zero];intro e;apply n;exact (mul_eq_zero.mp (show (2:F)*y = 0 by linear_combination e)).resolve_left (by norm_num)
    rw [Point.add_self_of_Y_ne ne] at h
    exact Point.some_ne_zero _ h
  subst y
  exact .inr ⟨x,H,rfl⟩

omit [CharZero F] [DecidableEq F] in
theorem simple {u : F} (p : NS u 0) : slopeD E u ≠ 0 := by
  have t := (nonsingular_iff _ _).mp p
  simp only [a,b,zero_mul,neg_zero,sub_zero,ne_eq,not_true_eq_false,or_false] at t
  exact Ne.symm t.2

theorem nonzero (T P : Pt) (h : T + T = 0) : weight E T P ≠ 0 := by
  rcases torsion_cases a b T h with rfl|⟨u,H,rfl⟩
  · cases P <;> exact one_ne_zero
  rcases P with _|⟨x,y,e⟩
  · exact one_ne_zero
  change den E u x ≠ 0
  unfold den
  split
  · exact simple a b H
  · exact sub_ne_zero.mpr ‹_›

omit [CharZero F] in
theorem translate {u x y : F} (p : NS u 0) (h : NS x y) (ne : u ≠ x) :
    (E.toAffine.addX u x (E.toAffine.slope u x 0 y) - u) * (x-u) = slopeD E u := by
  have z := p.1
  have f := h.1
  rw [equation_iff] at z f
  simp only [a,b,zero_mul,add_zero] at z f
  rw [slope_of_X_ne ne,addX,a,zero_mul,slopeD]
  field_simp
  linear_combination (x-u)*(f - z)

omit a b [CharZero F] [DecidableEq F] in
theorem third {u v : F} (p : NS u 0) (q : NS v 0) (ne : u ≠ v) :
    slopeD E u = (u-v)*(u-(-E.a₂-u-v)) := by
  have z := p.1
  have f := q.1
  rw [equation_iff] at z f
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  unfold slopeD
  linear_combination f - z

end XWeight

end
end CasselsRelations.Arith
