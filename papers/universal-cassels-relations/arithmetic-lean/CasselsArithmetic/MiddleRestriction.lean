module

public import CasselsArithmetic.LocalBoundary
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.BaseChange

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine)
  {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

/-- Restriction to torsion with the degree reindexed. -/
def middleRes (ψ : Isogeny W.toAffine V.toAffine)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :=
  explicitMap1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff ψ.degree) (AbsoluteGaloisGroup K)
    ((W⁄K).TorsionCoeff (ψ.baseChange K).degree) (absoluteGaloisGroupMap ι) (middleChange ψ ι)
    continuous_of_discreteTopology (middleChange_smul ψ ι)

theorem middle_in (a : rawKernel ψ) :
    middleRes ψ ι (rawIn ψ a) =
      explicitCoeff1 _ _ (ψ.baseChange K).kerCoeffToTorsionCoeff continuous_of_discreteTopology
        (ψ.kerRes ι a) := by
  erw [middleRes, rawIn, explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1,
    ψ.kerRes_eq_explicitMap1 ι]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by
      ext1 a
      apply Subtype.ext
      refine Eq.trans ?_ ((ψ.baseChange K).coe_kerCoeffToTorsionCoeff (ψ.kerCoeffBaseChange ι a)).symm
      exact (congrArg (W.pointCoeffBaseChange ι) (ψ.coe_kerCoeffToTorsionCoeff a)).trans
        (ψ.coe_kerCoeffBaseChange ι a).symm) a

theorem middle_out (b : rawMiddle ψ) :
    rightRes ψ ι (rawOut ψ b) =
      explicitCoeff1 _ _ (ψ.baseChange K).torsionCoeffToDualKerCoeff continuous_of_discreteTopology
        (middleRes ψ ι b) := by
  rw [rightRes, rawOut, middleRes, explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by
      ext1 x
      apply Subtype.ext
      refine Eq.trans ?_ ((ψ.baseChange K).coe_torsionCoeffToDualKerCoeff (middleChange ψ ι x)).symm
      exact (congrArg (V.pointCoeffBaseChange ι) (ψ.coe_torsionCoeffToDualKerCoeff x)).trans
        (ψ.pointCoeffMap_baseChange_pointCoeffBaseChange ι x.val).symm) b

end
end CasselsRelations.Arith
