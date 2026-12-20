module

public import CasselsArithmetic.BlockReference

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open TauCeti ContCohomology WeierstrassCurve
variable {I : Type} [Fintype I] {o : Old I} {n D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ} {s : Row} {τ : Places} {G : Alt n}

/-- The radical criterion applied to the very matrix in Plane.Common. -/
theorem lift_iff (c : Certified s o.d) (w : covered o s)
    (al : Aligned o L q D) (p : Plane.Common o L q D τ G)
    (h : Good s D) (x : Vec n) :
    let _ : (Xcurve s D).IsElliptic := h.elliptic.2
    G.val x = 0 ↔ admitsLift L q (liftSpace s D τ) x := by
  obtain ⟨_,z⟩ := (p s c w).2
  let _ : (Xcurve s D).IsElliptic := h.elliptic.2
  let _ : (model (coeffA s D) (coeffB s D)).IsElliptic := h.elliptic.1
  obtain ⟨ψ,d,ξ,l,i,t,b,e,_⟩ := z
  obtain ⟨u,hu,fv⟩ := t x
  have k := (tateMatrix_kernel ψ τ d (real_full h ψ d) l b).mp
    (aligned_exact ψ τ d h c al w) x
  rw [e,obstruction_test h ψ τ d ξ i,fv] at k
  refine k.trans ⟨fun m => ⟨u,hu,m⟩,?_⟩
  rintro ⟨v,hv,g⟩
  rwa [show u = v from Units.ext (hu.trans hv.symm)]

variable {h : Good s D} [(Xcurve s D).IsElliptic]
    [(model (coeffA s D) (coeffB s D)).IsElliptic] (z : Chart s D τ L q h)

def Chart.proj := (explicitCoeff1 _ _ (Arith.reindex (W := Xcurve s D) z.degree
  (markedTest s D)) continuous_of_discreteTopology).comp
    ((Xcurve s D).selmerGroup (L := Loc) τ z.ψ.dual.degree).subtype

theorem Chart.lift (c : Certified s o.d) (w : covered o s)
    (al : Aligned o L q D) (p : Plane.Common o L q D τ G)
    (x : Vec n) (hx : G.val x = 0) :
    ∃ y, ∃ u : ℚˣ, (u:ℚ) = targetRep q L x ∧ z.proj y = value u := by
  obtain ⟨u,hu,hv⟩ := (lift_iff c w al p h x).mp hx
  obtain ⟨y,hy⟩ := (lift_reindex (r := s) (D := D) τ z.degree _).mp hv
  exact ⟨y,u,hu,hy⟩

theorem selmer_two {V : WeierstrassCurve ℚ} [V.IsElliptic] {m : ℕ} (e : m = 2)
    (x : V.selmerGroup (L := Loc) τ m) : x + x = 0 := by
  subst m
  apply Subtype.ext
  rw [AddSubgroup.coe_add,AddSubgroup.coe_zero]
  obtain ⟨u,r⟩ := QuotientAddGroup.mk'_surjective _ x.val
  rw [← r,← map_add]
  have eq : u+u = 0 := by
    apply Subtype.ext
    ext1 σ
    change u.val σ + u.val σ = 0
    rw [← two_smul ℕ]
    exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp (u.val σ).property)
  rw [eq,map_zero]

end Blocks42
end
end CasselsRelations.Arith
