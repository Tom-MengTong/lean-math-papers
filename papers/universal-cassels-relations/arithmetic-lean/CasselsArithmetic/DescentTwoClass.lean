module

public import CasselsArithmetic.DescentTwoForm
public import CasselsArithmetic.CorrectionRule

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace DescentTwo
open Absolute
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] {τ : Places}
    (u : Complete X τ) (a : X.a₁ = 0) (b : X.a₃ = 0)
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "Q" => AddSubgroup.torsionBy (X.shafarevichTateGroup (L := Loc) τ) (2:ℕ)
local notation "π" => X.selmerShaMap (L := Loc) τ 2
local notation "F" => ZMod 2
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 90000

/-- Choose Selmer lifts of the two given Sha classes and use the
ordinary cochain evaluation with unrestricted correction. -/
def ByLifts (τ : Places)
    (x y : AddSubgroup.torsionBy (X.shafarevichTateGroup (L := Loc) τ) (2:ℕ))
    (t : AddCircle (1:ℚ)) : Prop :=
  ∃ s r : X.selmerGroup (L := Loc) τ 2, X.selmerShaMap (L := Loc) τ 2 s = x ∧
    X.selmerShaMap (L := Loc) τ 2 r = y ∧ Correction.Rule τ s r t

theorem iff_eval (x y : Q) (t : AddCircle (1:ℚ)) :
    ByLifts (X := X) τ x y t ↔ toQZ (form u a b x y) = t := by
  constructor
  · rintro ⟨s,r,rfl,rfl,h⟩
    rw [from_selmer]
    exact (Correction.rule u _ _ _).mp h
  obtain ⟨s,rfl⟩ := X.selmerShaMap_surjective (L := Loc) τ (two_unit ℚ) x
  obtain ⟨r,rfl⟩ := X.selmerShaMap_surjective (L := Loc) τ (two_unit ℚ) y
  rw [from_selmer]
  exact fun h => ⟨s,r,rfl,rfl,(Correction.rule u _ _ _).mpr h⟩

include u a b in
theorem unique_value (x y : Q) : ∃! t, ByLifts (X := X) τ x y t :=
  ⟨_,(iff_eval u a b x y _).mpr rfl,fun t e => ((iff_eval u a b x y t).mp e).symm⟩

end DescentTwo
end
end CasselsRelations.Arith
