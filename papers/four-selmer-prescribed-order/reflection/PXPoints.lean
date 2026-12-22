import PXArithmetic

/-! Reflection at the real place, and invariance of the first
projection under change of the local twist representative. -/
noncomputable section
open Module LinearMap TauCeti CasselsRelations.Arith WeierstrassCurve WeierstrassCurve.Affine
open FourSelmer.Flip
namespace FourSelmer.Signed
open Patch
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
  {X : WeierstrassCurve K} [X.IsElliptic] {e a b : K} (r : Roots X e a b)
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 130000

omit [CharZero K] in
lemma Roots.first : (r.coord (.some e 0 r.point):K) = a*b := by
  rw [r.coord_at,ite_eq_left rfl]

omit [CharZero K] in
lemma Roots.second : (r.coord (.some (e+a) 0 r.swap.point):K) = a := by
  rw [r.coord_at,ite_eq_right (by simpa using r.left)]
  ring

omit [CharZero K] in
lemma Roots.second_y : (r.swap.coord (.some e 0 r.point):K) = -a := by
  rw [r.swap.coord_at,ite_eq_right (by simpa using r.left)]
  ring

lemma Roots.scale {Y : WeierstrassCurve K} [Y.IsElliptic] {f c d : K}
    (s : Roots Y f c d) {u : K} (n : u ≠ 0) (i : c = a*u^2) (j : d = b*u^2)
    (P : X.toAffine.Point) :
    ∃ Q : Y.toAffine.Point, value (r.coord P) = value (s.coord Q) := by
  rcases P with _|⟨x,y,h⟩
  · exact ⟨0,by rw [← WeierstrassCurve.Affine.Point.zero_def,r.coord_zero,s.coord_zero]⟩
  let z := (x-e)*u^2+f
  have eq : Y.toAffine.Nonsingular z (y*u^3) := by
    rw [←equation_iff_nonsingular,s.eqn,mul_pow,(r.eqn x y).mp h.1,i,j]
    unfold z
    ring
  refine ⟨.some z _ eq,(value_eq_square _ _).mpr ?_⟩
  have t : z=f ↔ x=e := by simp [z,n,sub_eq_zero]
  rw [r.coord_at,s.coord_at,i,j]
  by_cases p : x = e
  · rw [ite_eq_left p,ite_eq_left (t.mpr p)]
    exact ⟨a*b*u^2,by ring⟩
  rw [ite_eq_right p,ite_eq_right (mt t.mp p)]
  unfold z
  exact ⟨(x-e)*u,by ring⟩

theorem equal_project {Y : WeierstrassCurve K} [Y.IsElliptic] {f c d : K}
    {D : Flat X} {E : Flat Y} {s : Roots Y f c d} {r : Roots X e a b}
    (h : Aligned D r) (k : Aligned E s)
    {u : K} (n : u ≠ 0) (i : c = a*u^2) (j : d = b*u^2) :
    image (U:=ScalarH K) (localImage D) = image (U:=ScalarH K) (localImage E) := by
  ext z
  rw [h.fst,k.fst]
  constructor
  · rintro ⟨P,rfl⟩
    obtain ⟨Q,q⟩ := r.scale s n i j P
    exact ⟨Q,q.symm⟩
  rintro ⟨P,rfl⟩
  obtain ⟨Q,q⟩ := s.scale r (inv_ne_zero n) (by rw [i,inv_pow];field_simp)
    (by rw [j,inv_pow];field_simp) P
  exact ⟨Q,q.symm⟩

#print axioms equal_project
end FourSelmer.Signed
