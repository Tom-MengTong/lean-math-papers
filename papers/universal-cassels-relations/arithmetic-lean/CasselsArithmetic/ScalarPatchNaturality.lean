module

public import CasselsArithmetic.ScalarPatchCompare
public import CasselsArithmetic.BoundaryRestriction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "B" => ψ.dual.selmerGroup (L := Loc) τ
local notation "A" => ψ.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
variable {K : Type} [Field K] [CharZero K]
  (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
  (u : IsUnit (ψ.degree : ℚ)) (v : IsUnit ((ψ.baseChange K).degree : K))
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "H" => AbsoluteGaloisGroup K

include d in
/-- Base change with no lifting condition on either entry. -/
theorem natural (a : rawKernel ψ) (b : rawKernel ψ.dual) :
    brBaseChange ℚ K (ψ.kerWeilBrauerPairing u a b) =
      (ψ.baseChange K).kerWeilBrauerPairing v (ψ.kerRes ι a) (rightRes ψ ι b) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  obtain ⟨γ,i,l⟩ := MS.kernel_cup ψ u x y
  change brBaseChange ℚ K (ψ.kerWeilBrauerPairing u (H1pi _ _ x) (H1pi _ _ y)) = _
  rw [← i, brBaseChange_apply ℚ K ι, AddEquiv.symm_apply_apply,QuotientAddGroup.mk'_apply,
    explicitMap2_mk,ψ.kerRes_eq_explicitMap1 ι,rightRes,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply,explicitMap1_mk,explicitMap1_mk]
  rw [Isogeny.kerWeilBrauerPairing_apply,h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2,
    Isogeny.kerH1WeilPairing_eq_explicitCup11,explicitCup11_mk,explicitCoeff2_mk]
  apply congrArg (unitsRepH2Equiv K)
  apply congrArg (fun w : Z2 H (UnitsCoeff K) => (w : H2 H (UnitsCoeff K)))
  apply Subtype.ext
  funext p
  rcases p with ⟨g,h⟩
  erw [cocyclesMap2_apply,cocyclesMap2_apply]
  erw [l,coefficients ψ d ι u v,rightChange_smul ψ ι]
  dsimp only
  erw [cocyclesMap1_apply,cocyclesMap1_apply]
  rfl

end ScalarPatch
end
end CasselsRelations.Arith
