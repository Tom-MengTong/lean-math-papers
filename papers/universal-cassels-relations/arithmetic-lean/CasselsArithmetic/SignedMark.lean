module

public import CasselsArithmetic.SignedTransport

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (ι : SeparableClosure K →ₐ[K] SeparableClosure L)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
omit [(E r B).IsElliptic] in
include h in
theorem second_mark {u : L} (hu : u^2 = 5) :
    ∃ v : Lˣ, (v:L) = -sourceX r D u ∧ towerRead ι r D hu (mark r D K) = value v := by
  unfold mark localT towerRead extensionTest ordMap
  rw [AddMonoidHom.comp_apply,((E r D)⁄K).torsionRes_kummerMap ι,Affine.pointMap_some,
    tests,explicitCoeff1_twoTorsionCharacter_kummerMap]
  have ne : algebraMap K L 0 ≠ sourceX r D u := by rw [map_zero];exact (h.roots_ne hu).1.symm
  refine ⟨_,?_,rfl⟩
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _ ne,map_zero,zero_sub]

include h in
theorem compare_read {m : ℕ} (e : B = D*m)
    {u : L} (hu : u^2 = 5) {j : Closure} (hj : j^2 = 5)
    (tag : ι (τ j) = algebraMap L (SeparableClosure L) u) :
    towerRead ι r B hu (carry h k hg τ (mark r D K)) =
      towerRead ι r B hu (mark r B K) ↔ IsSquare (m:L) := by
  rw [tower_carry h k hg τ ι hu hj tag]
  obtain ⟨v,l,x⟩ := second_mark h ι hu
  obtain ⟨w,f,t⟩ := second_mark k ι hu
  rw [x,t,value_eq_square,l,f]
  have eq : -sourceX r D u * -sourceX r B u = (sourceX r D u)^2 * (m:L) := by
    rw [e];unfold sourceX coeffA;push_cast;ring
  rw [eq,cancel_square _ (h.roots_ne hu).1]

omit [Algebra K L] [DecidableEq L] [CharZero L] in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
theorem moves_up {m : ℕ} (e : B = D*m)
    (eq : carry h k hg τ (mark r D K) = mark r B K) :
    IsSquare (m:SplitField (τ g)) := by
  let S := SplitField (τ g)
  let u : S := ⟨τ g,IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have hu : u^2 = 5 := by
    apply Subtype.ext
    change (τ g)^2 = 5
    rw [← map_pow,hg,map_ofNat]
  let ι := (separableClosureAlgEquiv K S S.val).toAlgHom
  have tu : ι (τ g) = algebraMap S (SeparableClosure S) u :=
    (separableClosureAlgEquiv_apply K S S.val (τ g)).trans
      (separableClosureRingEquiv_symm_apply_eq_algebraMap K S S.val u)
  have cmp := compare_read h k hg ι τ e hu hg tu
  exact cmp.mp (by rw [eq])

end Signed
end
end CasselsRelations.Arith
