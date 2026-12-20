module

public import CasselsArithmetic.CorrectionBase
public import CasselsArithmetic.CorrectionLocal
public import CasselsArithmetic.CorrectionPlaces
public import CasselsArithmetic.CorrectionShift
public import CasselsArithmetic.AbsoluteCells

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

variable (τ : Places)
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "QZ" => AddCircle (1:ℚ)
local notation "toQZ" => ZMod.toRatAddCircle 2

/-- Morgan–Smith, Definition 3.2. Choose local Kummer lifts, then
take the cup of the global minus local lift with the second input
and subtract the restriction of the global correction. -/
def Local (f : Raised x) (y : Z) (κ : Two) (c : MS.LocalBr) : Prop :=
  ∀ i, ∃ l γ, corrected (localRaised (τ i) f) (localRep (τ i) y)
    (localCorrection (τ i) κ) (FourLift.identity _) l γ ∧
    unitsRepH2Equiv _ (H2pi _ _ γ) = c i

/-- The same global offset works at every place, with both directions
at the level of actual local choices. -/
theorem offset_all (p : Lift x) (f : Raised x) (y : Z) (κ : Two)
    (e : corrects f y κ (FourLift.identity X)) :
    ∃ R : Br ℚ, ∀ c : MS.LocalBr,
      Local τ f y κ c ↔ Absolute.Cells τ p y (c - ExactSum.base R) := by
  obtain ⟨z,w⟩ := discrepancy p f y κ e
  let R := unitsRepH2Equiv ℚ (H2pi _ _ z)
  refine ⟨R,fun c => ?_⟩
  apply forall_congr'
  intro i
  obtain ⟨t,v,d⟩ := restrict (τ i) p f y κ z w
  apply exists_congr
  intro l
  have r : unitsRepH2Equiv _ (H2pi _ _ t) = ExactSum.base R i := v
  rw [at_place _ _ _ _ t d,r,Pi.sub_apply]

theorem inv_support {c d : MS.LocalBr}
    (f : Function.HasFiniteSupport (MS.finiteInv c))
    (k : Function.HasFiniteSupport (MS.finiteInv d)) :
    Function.HasFiniteSupport (MS.finiteInv (c+d)) := by
  have h : MS.finiteInv (c+d) = MS.finiteInv c + MS.finiteInv d := by
    funext p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact map_add (invMap ℚ_[p.val]) _ _
  rw [h]
  exact f.add k

end Correction
end
end CasselsRelations.Arith
