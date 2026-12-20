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

def splitTwo (E : WeierstrassCurve F) (u : E.toAffine.Point) :=
  if u=0 then 1 else - XWeight.weight E u u

include a b
theorem split_nz {u : Pt} (hu : u+u=0) : splitTwo E u ≠ 0 := by
  unfold splitTwo
  split
  · exact one_ne_zero
  · exact neg_ne_zero.mpr (XWeight.nonzero a b _ _ hu)

theorem skew {u v : Pt} (hu : u+u=0) (hv : v+v=0)
    (p : u ≠ 0) (q : v ≠ 0) (e : u ≠ v) :
    XWeight.weight E u v = - XWeight.weight E v u := by
  rcases XWeight.torsion_cases a b u hu with rfl|⟨t,ht,rfl⟩
  · exact (p rfl).elim
  rcases XWeight.torsion_cases a b v hv with rfl|⟨s,hs,rfl⟩
  · exact (q rfl).elim
  have ne : t ≠ s := by rintro rfl;exact e rfl
  simp [XWeight.weight,XWeight.den,ne,ne.symm]

theorem split_eq {u v : Pt} (hu : u+u=0) (hv : v+v=0) :
    weight E u v * splitTwo E (u+v) = splitTwo E u * splitTwo E v := by
  by_cases p : u = 0
  · subst u;rw [trivial,zero_add,show splitTwo E 0 = 1 by simp [splitTwo]]
  by_cases q : v = 0
  · subst v;rw [origin,add_zero,show splitTwo E 0 = 1 by simp [splitTwo],mul_one,one_mul]
  rw [twice a b hu]
  by_cases e : u = v
  · subst u
    rw [hv]
    simp [splitTwo,q,sq]
  have ne : u+v ≠ 0 := by
    intro h
    exact e ((eq_neg_of_add_eq_zero_left h).trans (neg_eq_of_add_eq_zero_left hv))
  have h := XWeight.law a b u v (u+v) hu hv
  rw [show v+(u+v)=u by rw [add_left_comm,hv,add_zero]] at h
  have k := XWeight.law a b v v u hv hv
  rw [hv,show XWeight.weight E 0 u = 1 from rfl,mul_one,add_comm v u] at k
  unfold splitTwo
  rw [ite_eq_right p,ite_eq_right q,ite_eq_right ne,neg_mul_neg,sq,mul_neg,mul_assoc,h,
    mul_left_comm (XWeight.weight E u v),skew a b hu hv p q e,neg_mul,mul_neg,neg_neg,
    mul_comm (XWeight.weight E v u),← k]

end Quartic
end
end CasselsRelations.Arith
