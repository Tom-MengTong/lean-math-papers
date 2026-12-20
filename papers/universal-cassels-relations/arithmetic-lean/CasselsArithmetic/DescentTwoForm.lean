module

public import CasselsArithmetic.AbsolutePair
public import CasselsArithmetic.DescendPair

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

include a b in
theorem symmetric (x y : S) : pairing u x y = pairing u y x := by
  have h := Absolute.alternating u a b (x+y)
  rw [map_add (pairing u),AddMonoidHom.add_apply,map_add,map_add,Absolute.alternating u a b,
    Absolute.alternating u a b,zero_add,add_zero] at h
  exact add_right_cancel (h.trans (twice _).symm)

include u a b in
/-- The Selmer pairing factors uniquely through the actual two-torsion
of Sha in both arguments, even without a finiteness assumption on Sha. -/
theorem descent : ∃! D : Q →+ Q →+ F, ∀ x y, D (π x) (π y) = pairing u x y := by
  apply pair_descends π (X.selmerShaMap_surjective (L := Loc) τ (two_unit ℚ))
    (pairing u) (symmetric u a b)
  intro x z
  apply AddMonoidHom.ext
  intro y
  apply points u x y
  rw [WeierstrassCurve.range_kummerMap,AddMonoidHom.mem_ker]
  rw [← X.coe_selmerShaMap (L := Loc) τ 2 x,z]
  rfl

def form : Q →+ Q →+ F := Classical.choose (descent u a b).exists

theorem from_selmer (x y : S) :
    form u a b (π x) (π y) = pairing u x y :=
  Classical.choose_spec (descent u a b).exists x y

theorem alternating_form (x : Q) : form u a b x x = 0 := by
  obtain ⟨s,rfl⟩ := X.selmerShaMap_surjective (L := Loc) τ (two_unit ℚ) x
  rw [from_selmer,Absolute.alternating u a b]

end DescentTwo
end
end CasselsRelations.Arith
