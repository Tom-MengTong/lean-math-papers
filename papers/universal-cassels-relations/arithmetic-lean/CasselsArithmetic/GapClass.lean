module

public import CasselsArithmetic.RootGap

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}
variable {u : ℚ_[p]} (e : u^2 = 5) (odd : 2 < p) (np : p ≠ 5) (out : ¬ p ∣ D)
  (c : Certified r o.d) (s : Admissible o D) (al : Aligned o L f D) (cv : covered o r)

variable [(Xcurve r D).IsElliptic] (h : Good r D)

omit [(Xcurve r D).IsElliptic] in
include e odd np out in
theorem gap_norm : EvenVal (targetX r D u-targetX r D (-u)) :=
  ⟨(r.W:R),(split_sizes e odd np out r).2.2.1⟩

include e odd np out c s cv h in
theorem second_unit (P : XP r D R) :
    UnitClass (readP r D e (ordMap (Xcurve r D) R P)) := by
  unfold readP tests ordMap
  rw [explicitCoeff1_twoTorsionCharacter_kummerMap]
  apply (unit_value _).mpr
  cases P with
  | zero =>
    rw [← Point.zero_def,twoDescentUnit_zero,Units.val_one];exact ⟨1,by simp⟩
  | some x y t =>
    have a := split_sizes e odd np out r
    have b := gap_norm (r := r) e odd np out
    have sm : targetX r D u + targetX r D (-u) = -((-2 * coeffA r D:ℚ):R) := by
      unfold targetX;push_cast;ring
    have pr : targetX r D u * targetX r D (-u) = (coeffT r D:R) := by
      linear_combination targetX r D u * sm - target_root r D u e
    by_cases f : x = targetX r D u
    · rw [coe_twoDescentUnit_some_of_eq _ _ _ _ f,evalEval_polynomialX]
      change EvenVal (-(algebraMap ℚ R 0 * 0 - (3 * targetX r D u ^2 +
        2 * ((-2*coeffA r D:ℚ):R) * targetX r D u + (coeffT r D:R))))
      rw [map_zero,zero_mul,zero_sub,neg_neg,← pr,show ((-2*coeffA r D:ℚ):R) =
        -(targetX r D u + targetX r D (-u)) by rw [sm,neg_neg]]
      convert a.2.1.mul b using 1
      ring
    rw [coe_twoDescentUnit_some_of_ne _ _ _ _ f]
    by_cases z : x = 0
    · rw [z,zero_sub];exact a.2.1.congr (norm_neg _).symm
    have even : EvenVal x := by
      apply (outside_admissible h c s cv odd np out x).2
      obtain ⟨v,l,w⟩ := project_x (a := -2*coeffA r D) (b := coeffT r D) t z
        (z := x) (k := 1) (by simp)
      exact ⟨v,l,_,w⟩
    exact gap_odd odd a.1 b (node_test e odd np out c s cv) z even (cubic_point t sm pr)

omit [(Xcurve r D).IsElliptic] in
include odd np out c s cv h in
theorem unit_hits {z : ScalarH R} (a : UnitClass z) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    (∃ P : EP r D R, project P = z) ∧ (∃ P : XP r D R, project P = z) := by
  dsimp only
  obtain ⟨w,rfl,b⟩ := a
  obtain ⟨v,t,l,m⟩ := b.normal w.ne_zero
  obtain ⟨⟨a,ha,P,hP⟩,⟨b,hb,Q,hQ⟩⟩ := odd_hits_admissible h c s cv odd np (fun w => out w.1) l
  obtain ⟨d,f,k⟩ := value_factor m
  rw [show a = d from Units.ext (ha.trans f.symm)] at hP
  rw [show b = d from Units.ext (hb.trans f.symm)] at hQ
  exact ⟨⟨P,hP.trans k.symm⟩,⟨Q,hQ.trans k.symm⟩⟩

include odd np out c s cv h in
theorem unit_plane_admissible (z : XH r D R) :
    z ∈ (ordMap (Xcurve r D) R).range ↔
      UnitClass (fstRead r D R z) ∧ UnitClass (readP r D e z) := by
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  constructor
  · rintro ⟨P,rfl⟩
    refine ⟨?_,second_unit e odd np out c s cv h P⟩
    let v := ((Xcurve r D)⁄R).twoDescentUnit marked_smooth marked_y P
    have b : project P = value v := project_value P
    exact ⟨v,b,(outside_admissible h c s cv odd np out _).2 ⟨v,rfl,P,b⟩⟩
  rintro ⟨a,b⟩
  obtain ⟨P,t⟩ := (unit_hits odd np out c s cv h a).2
  exact (fiber_at h e z P t.symm).mpr
    (unit_hits odd np out c s cv h (b.sub (second_unit e odd np out c s cv h P))).1

include odd np out c al cv h in
theorem unit_plane (z : XH r D R) :
    z ∈ (ordMap (Xcurve r D) R).range ↔
      UnitClass (fstRead r D R z) ∧ UnitClass (readP r D e z) :=
  unit_plane_admissible e odd np out c al.admissible cv h z

end
end CasselsRelations.Arith
