module

public import CasselsArithmetic.BoundaryRestriction
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open TauCeti.ClassFieldTheory

section
variable {L : Type} [Field L] [CharZero L] {A B : WeierstrassCurve L}
    [A.IsElliptic] [B.IsElliptic] (φ : Isogeny A.toAffine B.toAffine)

/-- Realize the degree-two obstruction with coefficients in an isogeny
kernel in the Brauer group, using a specified identification with μ₂. -/
def toBrauer (χ : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup L] KummerCoeff L 2) :
    H2 (AbsoluteGaloisGroup L) (ofIsogeny φ).KerCoeff →+ Br L :=
  (h2MuToBr 2 L).comp ((muNRepH2Equiv 2 L).toAddMonoidHom.comp
    (explicitCoeff2 _ _ χ continuous_of_discreteTopology))

theorem toBrauer_injective {χ : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup L] KummerCoeff L 2}
    (i : Function.Bijective χ) : Function.Injective (toBrauer φ χ) :=
  (h2MuToBr_injective 2 L (two_unit L)).comp
    ((muNRepH2Equiv 2 L).injective.comp (explicitCoeff2_bijective _ _ i).injective)

end
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine)
  {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
  {η : (ofIsogeny ψ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
  {ξ : (ofIsogeny (ψ.baseChange K)).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K 2}
  (i : Function.Bijective η) (j : Function.Bijective ξ)
include i j

theorem scalar_res (x : H2 (AbsoluteGaloisGroup ℚ) (ofIsogeny ψ).KerCoeff) :
    explicitMap2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) (AbsoluteGaloisGroup K)
      (KummerCoeff K 2) (absoluteGaloisGroupMap ι) (kummerCoeffBaseChange 2 ι)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul 2 ι)
      (explicitCoeff2 _ _ η continuous_of_discreteTopology x) =
    explicitCoeff2 _ _ ξ continuous_of_discreteTopology (obstructionRes ψ ι x) := by
  rw [explicitCoeff2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2, obstructionRes]
  have f := explicitMap2_comp (AbsoluteGaloisGroup ℚ) (ofIsogeny ψ).KerCoeff
    (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) (ContinuousMonoidHom.id _)
    η.toAddMonoidHom continuous_of_discreteTopology (fun g m => η.map_smul g m)
    (AbsoluteGaloisGroup K) (KummerCoeff K 2) (absoluteGaloisGroupMap ι)
    (kummerCoeffBaseChange 2 ι) continuous_of_discreteTopology (kummerCoeffBaseChange_smul 2 ι)
  have g := explicitMap2_comp (AbsoluteGaloisGroup ℚ) (ofIsogeny ψ).KerCoeff
    (AbsoluteGaloisGroup K) (ofIsogeny (ψ.baseChange K)).KerCoeff (absoluteGaloisGroupMap ι)
    (ψ.kerCoeffBaseChange ι) continuous_of_discreteTopology (ψ.kerCoeffBaseChange_smul ι)
    (AbsoluteGaloisGroup K) (KummerCoeff K 2) (ContinuousMonoidHom.id _)
    ξ.toAddMonoidHom continuous_of_discreteTopology (fun a m => ξ.map_smul a m)
  refine DFunLike.congr_fun (f.symm.trans ((explicitMap2_congr_of_eq
    (AbsoluteGaloisGroup ℚ) (ofIsogeny ψ).KerCoeff (AbsoluteGaloisGroup K) (KummerCoeff K 2)
    _ _ _ _ ?_ ?_).trans g)) x
  · ext; rfl
  · exact AddMonoidHom.ext fun y => (two_change ι ψ i j y).symm

/-- Both choices of coefficients give the same restricted Brauer class. -/
theorem restrict_brauer (x : H2 (AbsoluteGaloisGroup ℚ) (ofIsogeny ψ).KerCoeff) :
    brBaseChange ℚ K (toBrauer ψ η x) =
      toBrauer (ψ.baseChange K) ξ (obstructionRes ψ ι x) := by
  simp only [toBrauer, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [brBaseChange_h2MuToBr_muNRepH2Equiv 2 ι, scalar_res ψ ι i j]

end
end CasselsRelations.Arith
