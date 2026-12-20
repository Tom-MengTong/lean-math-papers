module

public import CasselsArithmetic.MiddlePatchProjection
public import CasselsArithmetic.MiddlePatchImage

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MiddlePatch
open Primes CasselsRelations.Frame Plane LiftFour Filter
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "Sq" => W.selmerGroup (L := Loc) τ 2
local notation "Sm" => ψ.selmerGroup (L := Loc) τ
local notation "Sp" => ψ.dual.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000



theorem residual (w : Errors W) (z : rawKernel ψ.dual)
    (e : ∀ i, ScalarPatch.forget ψ i ((quotient ψ d w - ScalarPatch.diag ψ τ z) i) = 0) :
    ∃ x : Coh W 2, ∃ b : (∀ i, rawKernel (ψ.baseChange (Loc i))), ∀ i,
      ((w - spread W τ x) i - image ψ d b i) ∈ (ordMap W (Loc i)).range := by
  have m (i : Place) : quotient ψ d w i - rightRes ψ (τ i) z ∈
      (ψ.baseChange (Loc i)).dual.kummerMap.range :=
    (QuotientAddGroup.eq_zero_iff _).mp (e i)
  obtain ⟨x,hx⟩ := lifts ψ τ d z (fun i => congruent (ψ.baseChange (Loc i))
    ((local_degree ψ _).trans d) (w i) (rightRes ψ (τ i) z) (m i))
  refine ⟨x,?_⟩
  apply Classical.axiomOfChoice (r := fun i a =>
    (w - spread W τ x) i - promote (ψ.baseChange (Loc i)) ((local_degree ψ _).trans d) a ∈
      (ordMap W (Loc i)).range)
  intro i
  apply comes_from_left (ψ.baseChange (Loc i)) ((local_degree ψ _).trans d)
  rw [Pi.sub_apply,map_sub,spread,reduce_res ψ τ d,hx]
  exact m i

end MiddlePatch
end
end CasselsRelations.Arith
