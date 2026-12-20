module

public import CasselsArithmetic.FormulaBase

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Correction
open Delta Formula
variable {X : WeierstrassCurve ℚ} [X.IsElliptic]
    {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "U" => UnitsCoeff ℚ
local notation "V" => X.TorsionCoeff 2
local notation "Z" => Z1 G V
local notation "Two" => AbsoluteGaloisGroup ℚ × AbsoluteGaloisGroup ℚ → UnitsCoeff ℚ
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

variable {K : Type} [Field K] [CharZero K]
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "H" => AbsoluteGaloisGroup K

theorem restrict (p : Lift x) (f : Raised x) (y : Z) (κ : Two) (z : Z2 G U)
    (e : ∀ g h, z.val (g,h) = weil (residual p f g) (g • y.val h) - κ (g,h)) :
    ∃ t : Z2 H (UnitsCoeff K),
      unitsRepH2Equiv K (H2pi _ _ t) = brBaseChange ℚ K (unitsRepH2Equiv ℚ (H2pi _ _ z)) ∧
      ∀ g h, t.val (g,h) = weil (residual (Quarta.loc ι p) (localRaised ι f) g)
        (g • (localRep ι y).val h) - localCorrection ι κ (g,h) := by
  rw [brBaseChange_apply ℚ K ι,AddEquiv.symm_apply_apply,QuotientAddGroup.mk'_apply,explicitMap2_mk]
  refine ⟨_,rfl,fun g h => ?_⟩
  rw [cocyclesMap2_apply]
  unfold localRep localCorrection
  erw [e,map_sub,restrict_weil,local_residue,X.torsionCoeffBaseChange_smul ι 2,cocyclesMap1_apply]
  rfl

end Correction
end
end CasselsRelations.Arith
