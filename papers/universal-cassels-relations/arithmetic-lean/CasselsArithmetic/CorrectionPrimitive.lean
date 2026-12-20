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

/-- Construct a correction for every continuous lift of a one-cocycle
with coefficients in the two-torsion, by subtracting an honest global lift. -/
theorem supply (p : Lift x) (f : Raised x) (y : Z) :
    ∃ κ, corrects f y κ (FourLift.identity X) := by
  refine ⟨fun u => weil (residual p f u.1) (u.1 • y.val u.2),?_,fun g h k => ?_⟩
  · exact (continuous_of_discreteTopology (f:=fun w : V × V => weil w.1 w.2)).comp
      (((residue_cont p f).comp continuous_fst).prodMk
        (continuous_fst.smul ((mem_Z1_iff.mp y.property).1.comp continuous_snd)))
  · rw [← map_smul,Mark.weil_eq,← residue_boundary p f,weil_add,weil_sub]
    dsimp only
    rw [equiv,← mul_smul,(mem_Z1_iff.mp y.property).2,smul_add,← mul_smul,right_add]
    abel

omit [X.IsElliptic] in
theorem raised (p : Lift x) : Nonempty (Raised x) :=
  ⟨p.a.val,(mem_Z1_iff.mp p.a.property).1,p.twice⟩

end Correction
end
end CasselsRelations.Arith
