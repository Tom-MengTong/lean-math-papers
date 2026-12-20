module

public import CasselsArithmetic.AbsoluteLinear
public import CasselsArithmetic.AbsoluteDiagonal

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Absolute
open Delta FourLift Filter
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (τ : Places)
  {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "QZ" => AddCircle (1:ℚ)
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-- Solvability of the global [4]-lifting problem, without imposing a
level-four Selmer condition. -/
def Complete (X : WeierstrassCurve ℚ) [X.IsElliptic] (τ : Places) : Prop :=
  ∀ s : X.selmerGroup (L := Loc) τ 2, ∀ z, H1pi _ _ z = s.val → Nonempty (Lift z)

variable {τ} (u : Complete X τ)
local notation "F" => ZMod 2

include u in
theorem exists_bit (s t : S) : ∃ v : F, Evaluation τ s t (toQZ v) := by
  obtain ⟨x,e⟩ := QuotientAddGroup.mk'_surjective _ s.val
  obtain ⟨y,d⟩ := QuotientAddGroup.mk'_surjective _ t.val
  obtain ⟨f⟩ := u s x e
  obtain ⟨c,j⟩ := cell_exists τ e f y
  obtain ⟨v,p⟩ := ExactSum.into (support τ d j) (cell_two j)
  exact ⟨v,x,y,f,c,e,d,j,p⟩

def value (s t : S) : F := Classical.choose (exists_bit u s t)

theorem spec (s t : S) : Evaluation τ s t (toQZ (value u s t)) :=
  Classical.choose_spec (exists_bit u s t)

theorem read {s t : S} {a : QZ} (e : Evaluation τ s t a) : toQZ (value u s t) = a :=
  unique (spec u s t) e

theorem linear_left (s t r : S) : value u (s+t) r = value u s r + value u t r := by
  apply ZMod.toRatAddCircle_injective 2
  rw [map_add]
  exact read u (add_left (spec u _ _) (spec u _ _))

theorem linear_right (r s t : S) : value u r (s+t) = value u r s + value u r t := by
  apply ZMod.toRatAddCircle_injective 2
  rw [map_add]
  exact read u (add_right (spec u _ _) (spec u _ _) (fun _ _ => unique))

def pairing : S →+ S →+ F where
  toFun s := {
    toFun t := value u s t
    map_zero' := ZMod.toRatAddCircle_injective 2
      ((right_zero τ (spec u _ _)).trans (map_zero _).symm)
    map_add' := linear_right u s }
  map_zero' := AddMonoidHom.ext fun t => ZMod.toRatAddCircle_injective 2
    ((left_zero τ (spec u _ t)).trans (map_zero _).symm)
  map_add' x y := AddMonoidHom.ext (linear_left u x y)

theorem points (s t : S) (e : s.val ∈ (X.kummerMap 2 (two_unit ℚ)).range) :
    pairing u s t = 0 := by
  apply ZMod.toRatAddCircle_injective 2
  exact (on_points τ (spec u s t) e).trans (map_zero _).symm

theorem alternating (a : X.a₁ = 0) (b : X.a₃ = 0) (s : S) : pairing u s s = 0 := by
  apply ZMod.toRatAddCircle_injective 2
  exact (diagonal τ a b (spec u s s)).trans (map_zero _).symm

end Absolute
end
end CasselsRelations.Arith
