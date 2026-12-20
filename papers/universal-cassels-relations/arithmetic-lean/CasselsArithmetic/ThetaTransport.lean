module

public import CasselsArithmetic.XRestriction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (a : W.a₁ = 0) (b : W.a₃ = 0)

open XWeight

omit [V.IsElliptic] in
set_option maxHeartbeats 850000 in
theorem theta_change (a : W.a₁ = 0) (b : W.a₃ = 0)
    (a' : (W⁄K).a₁ = 0) (b' : (W⁄K).a₃ = 0)
    (x : rawMiddle ψ) :
    brBaseChange ℚ K ((indexed a b d).q x) =
      (indexed a' b' ((local_degree ψ K).trans d)).q (middleRes ψ ι x) := by
  let A := indexed a b d
  let B := indexed a' b' ((local_degree ψ K).trans d)
  let u : IsUnit (ψ.degree : ℚ) := by rw [d];exact two_unit _
  let v : IsUnit ((ψ.baseChange K).degree : K) := by rw [local_degree,d];exact two_unit _
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [middleRes,explicitMap1_mk]
    erw [A.q_mk (indexed_weil a b d u),B.q_mk (indexed_weil a' b' _ v)]
    rw [ThetaWeight.obstruction,ThetaWeight.obstruction,brBaseChange_apply ℚ K ι,
      AddEquiv.symm_apply_apply,explicitMap2_mk]
    apply congrArg (unitsRepH2Equiv K)
    apply congrArg (fun y : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K) =>
      (y : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)))
    apply Subtype.ext
    funext p
    rcases p with ⟨g,h⟩
    rw [cocyclesMap2_apply]
    dsimp only [ThetaWeight.factor]
    rw [cocyclesMap1_apply,cocyclesMap1_apply,← middleChange_smul]
    apply Additive.toMul.injective
    apply Units.ext
    erw [toMul_unitsCoeffBaseChange ι,Units.coe_map]
    simp only [A,B,XWeight.indexed_val]
    exact lift_change ι _ _

end
end CasselsRelations.Arith
