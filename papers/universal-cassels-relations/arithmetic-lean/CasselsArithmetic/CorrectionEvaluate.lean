module

public import CasselsArithmetic.CorrectionCells
public import CasselsArithmetic.AbsolutePair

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

/-- No support condition or vanishing at infinity is part of the input. -/
def Rule (s t : S) (a : QZ) : Prop :=
  ∃ (x y : Z) (f : Raised x) (κ : Two) (c : MS.LocalBr),
    H1pi _ _ x = s.val ∧ H1pi _ _ y = t.val ∧
    corrects f y κ (FourLift.identity X) ∧ Local τ f y κ c ∧ total c = a

variable {τ} (u : Absolute.Complete X τ)
    {s t : X.selmerGroup (L := Loc) τ 2}
    (i : H1pi _ _ x = s.val) (j : H1pi _ _ y = t.val)
    {f : Raised x} {κ : Two} (e : corrects f y κ (FourLift.identity X))

include e u i j

/-- The local summands exist and are unique as classes for any fixed
global choices, including an arbitrary allowed correction. -/
theorem local_unique : ∃! c, Local τ f y κ c := by
  obtain ⟨p⟩ := u _ _ i
  obtain ⟨R,h⟩ := offset_all τ p f y κ e
  obtain ⟨c,z⟩ := Absolute.cell_exists τ i p y
  refine ⟨c + ExactSum.base R,(h _).mpr (by rw [add_sub_cancel_right]; exact z),?_⟩
  intro d v
  exact sub_eq_iff_eq_add.mp (Absolute.cell_unique j ((h d).mp v) z)

/-- The individual summands can have higher order, but their sum is
the same bit. The support assertion is derived along the way. -/
theorem evaluate {c : MS.LocalBr} (k : Local τ f y κ c) :
    Function.HasFiniteSupport (MS.finiteInv c) ∧
      toQZ (Absolute.pairing u s t) = total c := by
  obtain ⟨p⟩ := u _ _ i
  obtain ⟨R,h⟩ := offset_all τ p f y κ e
  have w := (h c).mp k
  have v := Absolute.support τ j w
  have a := ExactSum.finite R
  have b := inv_support v a
  rw [sub_add_cancel] at b
  refine ⟨b, Absolute.read u ⟨x,y,p,_,i,j,w,?_⟩⟩
  have r := ExactSum.total_add v a
  rw [sub_add_cancel,reciprocity,add_zero] at r
  exact r.symm

end Correction
end
end CasselsRelations.Arith
