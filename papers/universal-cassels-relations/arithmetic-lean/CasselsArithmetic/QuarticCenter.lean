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

include a b
omit [CharZero F] [DecidableEq F] in
theorem centered {t x y : F} (ht : NS t 0) (p : NS x y) :
    y^2 = (x-t)^3 + (3*t+E.a₂)*(x-t)^2 + XWeight.slopeD E t*(x-t) := by
  have e := ht.1
  have f := p.1
  rw [equation_iff] at e f
  rw [a,b] at f
  unfold XWeight.slopeD
  linear_combination f - e

theorem four_params {r s : F} (h : NS r s) (hs : s ≠ 0)
    (e : Point.some r s h + Point.some r s h +
      (Point.some r s h + Point.some r s h) = 0) :
    ∃ t : F, ∃ ht : NS t 0,
      Point.some r s h + Point.some r s h = Point.some t 0 ht ∧
      r ≠ t ∧ XWeight.slopeD E t = (r-t)^2 ∧
      (s/(r-t))^2 = (3*t+E.a₂) + 2*(r-t) := by
  rcases XWeight.torsion_cases a b _ e with zz | ⟨t,ht,d⟩
  · rcases XWeight.torsion_cases a b _ zz with n | ⟨_,_,n⟩
    · exact (Point.some_ne_zero _ n).elim
    · exact (hs (Point.some.inj n).2).elim
  have ne : r ≠ t := by
    rintro rfl
    exact hs (XWeight.root_y b a ht h)
  have v : XWeight.slopeD E t = (r-t)^2 := by
    have p : Point.some t 0 ht + Point.some r s h = -Point.some r s h := by
      rw [← d,← add_eq_zero_iff_eq_neg]
      rwa [add_assoc (_+_)]
    rw [Point.add_of_X_ne ne.symm, Point.neg_some] at p
    have f := XWeight.translate a b ht h ne.symm
    rw [(Point.some.inj p).1] at f
    exact f.symm.trans (sq _).symm
  refine ⟨t,ht,d,ne,v,?_⟩
  have c := centered a b ht h
  rw [v] at c
  rw [div_pow, div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr ne))]
  linear_combination c

omit [CharZero F] [DecidableEq F] in
theorem curve {t d c x y : F} (ht : NS t 0)
    (w : XWeight.slopeD E t = d^2) (k : c^2 = (3*t+E.a₂) + 2*d)
    (p : NS x y) :
    y^2 = (x-t)*((x-t)-d)^2 + c^2*(x-t)^2 := by
  have z := centered a b ht p
  rw [w] at z
  linear_combination z - (x-t)^2*k

end Quartic
end
end CasselsRelations.Arith
