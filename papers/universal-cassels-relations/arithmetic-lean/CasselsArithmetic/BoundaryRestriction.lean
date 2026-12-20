module

public import CasselsArithmetic.LocalTuple
public import CasselsArithmetic.ResTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DeltaNaturality

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine)
  {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

/-- The middle vertical arrow reindexes torsion by the degree after base change. -/
def middleChange (ψ : Isogeny W.toAffine V.toAffine)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :
    W.TorsionCoeff ψ.degree →+ (W⁄K).TorsionCoeff (ψ.baseChange K).degree :=
  AddMonoidHom.mk' (fun x => ⟨W.pointCoeffBaseChange ι x.val, by
    rw [AddSubgroup.torsionBy.nsmul_iff, local_degree, ← map_nsmul,
      AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero]⟩)
    (by intro x y; exact Subtype.ext (map_add _ _ _))

omit [W.IsElliptic] [V.IsElliptic] in
theorem middleChange_smul (g : AbsoluteGaloisGroup K) (x : W.TorsionCoeff ψ.degree) :
    middleChange ψ ι (absoluteGaloisGroupMap ι g • x) = g • middleChange ψ ι x := by
  apply Subtype.ext
  exact W.pointCoeffBaseChange_smul ι g x.val

/-- The right vertical arrow takes values in the kernel of the dual
of the base-changed isogeny. On points it uses ordinary base change. -/
def rightChange (ψ : Isogeny W.toAffine V.toAffine)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :
    (ofIsogeny ψ.dual).KerCoeff →+ (ofIsogeny (ψ.baseChange K).dual).KerCoeff :=
  AddMonoidHom.mk' (fun x => ⟨V.pointCoeffBaseChange ι x.val, by
    have h : (ψ.baseChange K).dual = ψ.dual.baseChange K :=
      (Isogeny.dual_map ψ (algebraMap ℚ K)).symm
    rw [h]
    exact ψ.dual.pointCoeffBaseChange_mem_kerCoeff ι x.property⟩)
    (by intro x y; exact Subtype.ext (map_add _ _ _))

theorem rightChange_smul (g : AbsoluteGaloisGroup K) (x : (ofIsogeny ψ.dual).KerCoeff) :
    rightChange ψ ι (absoluteGaloisGroupMap ι g • x) = g • rightChange ψ ι x := by
  apply Subtype.ext
  exact V.pointCoeffBaseChange_smul ι g x.val

def rightRes (ψ : Isogeny W.toAffine V.toAffine)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :
    rawKernel ψ.dual →+ rawKernel (ψ.baseChange K).dual :=
  explicitMap1 _ _ _ _ (absoluteGaloisGroupMap ι) (rightChange ψ ι)
    continuous_of_discreteTopology (rightChange_smul ψ ι)

def obstructionRes (ψ : Isogeny W.toAffine V.toAffine)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :=
  explicitMap2 (AbsoluteGaloisGroup ℚ) (ofIsogeny ψ).KerCoeff (AbsoluteGaloisGroup K)
    (ofIsogeny (ψ.baseChange K)).KerCoeff (absoluteGaloisGroupMap ι) (ψ.kerCoeffBaseChange ι)
    continuous_of_discreteTopology (ψ.kerCoeffBaseChange_smul ι)

/-- The connecting class restricts to the connecting class of the restriction. -/
theorem restrict_delta (x : rawKernel ψ.dual) :
    obstructionRes ψ ι (ψ.torsionShortExact.explicitDelta1 x) =
      (ψ.baseChange K).torsionShortExact.explicitDelta1 (rightRes ψ ι x) := by
  apply ψ.torsionShortExact.explicitDelta1_naturality (ψ.baseChange K).torsionShortExact
    (absoluteGaloisGroupMap ι) (ψ.kerCoeffBaseChange ι) (middleChange ψ ι) (rightChange ψ ι)
    (ψ.kerCoeffBaseChange_smul ι) (middleChange_smul ψ ι) (rightChange_smul ψ ι)
  · intro a
    simp only [← DiscreteShortExact.inclDistribMulActionHom_apply,
      Isogeny.torsionShortExact_inclDistribMulActionHom]
    apply Subtype.ext
    rw [Isogeny.coe_kerCoeffToTorsionCoeff]
    exact (congrArg (W.pointCoeffBaseChange ι) (ψ.coe_kerCoeffToTorsionCoeff a)).trans
      (ψ.coe_kerCoeffBaseChange ι a).symm
  · intro b
    simp only [← DiscreteShortExact.projDistribMulActionHom_apply,
      Isogeny.torsionShortExact_projDistribMulActionHom]
    apply Subtype.ext
    rw [Isogeny.coe_torsionCoeffToDualKerCoeff]
    exact (congrArg (V.pointCoeffBaseChange ι)
      (ψ.coe_torsionCoeffToDualKerCoeff b)).trans
        (ψ.pointCoeffMap_baseChange_pointCoeffBaseChange ι b.val).symm

theorem rightRes_point (x : rawKernel ψ.dual) :
    V.pointRes ι (kernelClass ψ.dual x) =
      kernelClass (ψ.baseChange K).dual (rightRes ψ ι x) := by
  rw [kernelClass,kernelClass,explicitCoeff1_eq_explicitMap1,explicitCoeff1_eq_explicitMap1,
    V.pointRes_eq_explicitMap1 ι,rightRes]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by
      ext1 a
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass, Isogeny.Hom.kerCoeffIncl_apply]
      rfl) x

end
end CasselsRelations.Arith
