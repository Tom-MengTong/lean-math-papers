module

public import CasselsArithmetic.QuartaBase
public import CasselsArithmetic.FormulaValues

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Formula
open Delta
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] {K : Type} [Field K] [CharZero K]
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "U" => UnitsCoeff ℚ
local notation "H" => AbsoluteGaloisGroup K
local notation "V" => X.TorsionCoeff 2
local notation "Z" => Z1 G V
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

theorem restrict_weil (x y : V) :
    unitsCoeffBaseChange ι (weil x y) =
    weil (X.torsionCoeffBaseChange ι 2 x) (X.torsionCoeffBaseChange ι 2 y) := by
  unfold weil
  erw [X.torsionCoeffWeilPairing_torsionCoeffBaseChange (two_unit ℚ) ι]
  apply Additive.toMul.injective
  erw [kummerCoeffInclHom_apply,kummerCoeffInclHom_apply,toMul_unitsCoeffBaseChange ι,
    toMul_kummerCoeffIncl,toMul_kummerCoeffIncl,toMul_kummerCoeffBaseChange 2 ι]

omit [X.IsElliptic] in
theorem local_residue (p : Lift x) (f : Raised x) (σ : H) :
    X.torsionCoeffBaseChange ι 2 (residual p f (absoluteGaloisGroupMap ι σ)) =
      residual (Quarta.loc ι p) (localRaised ι f) σ := by
  apply inj _
  rw [up_base,residual_eq,residual_eq,map_sub]
  unfold Quarta.loc localRaised
  erw [cocyclesMap1_apply]

theorem restrict_offset (p : Lift x) (f : Raised x) (y : Z) (z : Z2 G U)
    (e : ∀ g h, z.val (g,h) = weil (residual p f g) (g • y.val h)) :
    ∃ t : Z2 H (UnitsCoeff K),
      unitsRepH2Equiv K (H2pi _ _ t) = brBaseChange ℚ K (unitsRepH2Equiv ℚ (H2pi _ _ z)) ∧
      ∀ g h, t.val (g,h) = weil (residual (Quarta.loc ι p) (localRaised ι f) g)
        (g • (localRep ι y).val h) := by
  rw [brBaseChange_apply ℚ K ι,AddEquiv.symm_apply_apply,QuotientAddGroup.mk'_apply,explicitMap2_mk]
  refine ⟨_,rfl,fun g h => ?_⟩
  rw [cocyclesMap2_apply]
  unfold localRep
  erw [e,restrict_weil,local_residue,X.torsionCoeffBaseChange_smul ι 2,cocyclesMap1_apply]
  rfl

end Formula
end
end CasselsRelations.Arith
