module

public import CasselsArithmetic.CorrectionEvaluate
public import CasselsArithmetic.CorrectionPrimitive
public import CasselsArithmetic.FormulaCompare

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

variable {τ} (u : Absolute.Complete X τ)
include u

/-- The value of the cochain recipe with arbitrary correction agrees
with the intrinsic pairing on the full ordinary two-Selmer group. -/
theorem rule (s t : S) (a : QZ) :
    Rule τ s t a ↔ toQZ (Absolute.pairing u s t) = a := by
  constructor
  · rintro ⟨x,y,f,κ,c,i,j,e,w,rfl⟩
    exact (evaluate u i j e w).2
  intro e
  obtain ⟨x,i⟩ := QuotientAddGroup.mk'_surjective _ s.val
  obtain ⟨y,j⟩ := QuotientAddGroup.mk'_surjective _ t.val
  obtain ⟨p⟩ := u _ _ i
  obtain ⟨f⟩ := raised p
  obtain ⟨κ,h⟩ := supply p f y
  obtain ⟨c,k⟩ := (local_unique u i j h).exists
  exact ⟨x,y,f,κ,c,i,j,h,k,(evaluate u i j h k).2.symm.trans e⟩

/-- The two cochain recipes have identical graphs, without invoking
uniqueness of any separately defined pairing. -/
theorem iff_zero (s t : S) (a : QZ) :
    Rule τ s t a ↔ Formula.Rule τ s t a := by
  rw [rule u,Formula.equivalent τ u]
  exact ⟨fun h => h ▸ Absolute.spec u s t,Absolute.read u⟩

end Correction
end
end CasselsRelations.Arith
