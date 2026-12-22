import NHApply
import ZTRow

/-! Transport the first pairing, the rational Kummer image and the
four-to-two lifting criterion to the Selmer subgroup defined by W.sha.
The change of presentation fixes each global cohomology class. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith FourSelmer.Pick
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
local instance (v : CasselsRelations.Arith.Place) : Algebra ℚ (Loc v) := DivisionRing.toRatAlgebra
namespace FourSelmer.Completions

variable (W : WeierstrassCurve ℚ) (τ : QFinPlaces) (σ : QRealPlace)

def common (n : ℕ) :
    Tower.S W n ≃+ Tier.sel W τ (fun _ : Unit => σ) n where
  toFun x := ⟨x.val,(ge_of_eq (selmer W τ σ n)) x.property⟩
  invFun y := ⟨y.val,(le_of_eq (selmer W τ σ n)) y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def lifts (x : Tower.S W 2) : Prop :=
  ∃ y : Tower.S W 4, Tier.down W y.val = x.val

theorem lift_iff (x : Tower.S W 2) : lifts W x ↔ Liftable (common W τ σ 2 x) := by
  constructor
  · rintro ⟨y,e⟩
    exact ⟨_,(common W τ σ 4 y).property,e⟩
  rintro ⟨y,h,e⟩
  exact ⟨(common W τ σ 4).symm ⟨y,h⟩,e⟩

theorem sel_loc (ρ : CasselsRelations.Arith.Places) (n : ℕ) :
    Tower.S W n = W.selmerGroup (L:=Loc) ρ n :=
  (selmer W finiteChoice realChoice n).symm.trans (Split.sel_eq W finiteChoice realChoice ρ n)

def atLoc (ρ : CasselsRelations.Arith.Places) :
    Tower.S W 2 →+ W.selmerGroup (L:=Loc) ρ 2 where
  toFun x := ⟨x.val,(le_of_eq (sel_loc W ρ 2)) x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable [W.IsElliptic]

def torsion : AddSubgroup (Tower.S W 2) :=
  (AddSubgroup.torsionBy W.toAffine.Point (↑(2:ℕ))).map (Tower.kummer W 2)

theorem torsion_iff (x : Tower.S W 2) :
    x ∈ torsion W ↔ common W τ σ 2 x ∈ torsionPart W τ σ := by
  constructor
  · rintro ⟨y,h,e⟩
    exact ⟨y,h,congrArg (common W τ σ 2) e⟩
  rintro ⟨y,h,e⟩
  exact ⟨y,h,congrArg (common W τ σ 2).symm e⟩

variable {W} {ρ : CasselsRelations.Arith.Places}

def cup (u : Absolute.Complete W ρ) (x y : Tower.S W 2) : ZMod 2 :=
  Absolute.pairing u (atLoc W ρ x) (atLoc W ρ y)

theorem cup_eq (u : Absolute.Complete W ρ) (x y : Tower.S W 2) :
    cup u x y = Split.first u (common W τ σ 2 x) (common W τ σ 2 y) := rfl

theorem radical (u : Absolute.Complete W ρ) (e : LiftFour.Exact W ρ)
    (x : Tower.S W 2) : lifts W x ↔ ∀ y, cup u x y = 0 := by
  rw [lift_iff W finiteChoice realChoice, Split.first_criterion ρ u e]
  refine ⟨fun h y => h (common W finiteChoice realChoice 2 y), fun h y => ?_⟩
  obtain ⟨z,rfl⟩ := (common W finiteChoice realChoice 2).surjective y
  exact h z

#print axioms cup_eq
#print axioms radical
#print axioms torsion_iff
end FourSelmer.Completions
