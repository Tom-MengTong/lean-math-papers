module

public import CasselsArithmetic.FormulaOffset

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

/-- The discrepancy between the general cochain formula and the
cocycle formula represents one global Brauer class. -/
theorem discrepancy (p : Lift x) (f : Raised x) (y : Z) (κ : Two)
    (e : corrects f y κ (FourLift.identity X)) :
    ∃ z : Z2 G U, ∀ g h, z.val (g,h) = weil (residual p f g) (g • y.val h) - κ (g,h) := by
  refine ⟨⟨fun u => weil (residual p f u.1) (u.1 • y.val u.2) - κ u,mem_Z2_iff.mpr
    ⟨?_,fun g h k => ?_⟩⟩,fun _ _ => rfl⟩
  · exact ((continuous_of_discreteTopology (f:=fun w : V × V => weil w.1 w.2)).comp
      (((residue_cont p f).comp continuous_fst).prodMk
        (continuous_fst.smul ((mem_Z1_iff.mp y.property).1.comp continuous_snd)))).sub e.1
  · have j := e.2 g h k
    rw [← map_smul,Mark.weil_eq,← residue_boundary p f,weil_add,weil_sub] at j
    dsimp only
    rw [smul_sub,equiv,← mul_smul,(mem_Z1_iff.mp y.property).2,smul_add,
      ← mul_smul,right_add]
    linear_combination (norm := abel) j

end Correction
end
end CasselsRelations.Arith
