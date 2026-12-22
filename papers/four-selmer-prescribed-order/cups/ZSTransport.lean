import ZSChange
import ZSFamily
import XFDown

/-! Transport of the actual cochain pairing and of the 4-to-2 map.
The embeddings into the completions can be chosen independently in the
two presentations. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith
open TauCeti ContCohomology
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
local instance (v : CasselsRelations.Arith.Place) : Algebra ℚ (Loc v) := DivisionRing.toRatAlgebra
namespace FourSelmer.Split
open FourSelmer.Tier
variable (X : WeierstrassCurve ℚ) (τ : Pick.QFinPlaces) (σ : Pick.QRealPlace) (ρ : Places)

def into (m : ℕ) :
    sel X τ (fun _ : Unit => σ) m ≃+ X.selmerGroup (L:=Loc) ρ m where
  toFun x := ⟨x.val,(le_of_eq (sel_eq X τ σ ρ m)) x.property⟩
  invFun y := ⟨y.val,(ge_of_eq (sel_eq X τ σ ρ m)) y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem reduce_eq : LiftFour.reduce X = Tier.proj X := by
  ext x
  rfl

theorem down_eq : LiftFour.down (X:=X) = Tier.down X := by
  exact congrArg (fun f : X.TorsionCoeff 4 →+[AbsoluteGaloisGroup ℚ] X.TorsionCoeff 2 =>
    explicitCoeff1 _ _ f continuous_of_discreteTopology) (reduce_eq X)

variable {X τ σ}
theorem from_four [X.IsElliptic] (x : Pick.Two X τ σ) :
    Pick.Liftable x ↔ into X τ σ ρ 2 x ∈ (LiftFour.project X ρ).range := by
  constructor
  · rintro ⟨y,h,e⟩
    refine ⟨into X τ σ ρ 4 ⟨y,h⟩,Subtype.ext ?_⟩
    change LiftFour.down y = x.val
    rwa [down_eq]
  rintro ⟨y,h⟩
  refine ⟨y.val,(ge_of_eq (sel_eq X τ σ ρ 4)) y.property,?_⟩
  rw [←down_eq]
  exact congrArg Subtype.val h

variable [X.IsElliptic] (u : Absolute.Complete X ρ)

def first {X : WeierstrassCurve ℚ} [X.IsElliptic] {ρ : Places} (u : Absolute.Complete X ρ)
    {τ : Pick.QFinPlaces} {σ : Pick.QRealPlace} (x y : Pick.Two X τ σ) : ZMod 2 :=
  Absolute.pairing u (into X τ σ ρ 2 x) (into X τ σ ρ 2 y)

theorem lifted_zero {x : Pick.Two X τ σ} (h : Pick.Liftable x) (y : Pick.Two X τ σ) :
    first u x y = 0 := by
  have a := AddMonoidHom.mem_ker.mp (LiftFour.inclusion u ((from_four ρ x).mp h))
  exact DFunLike.congr_fun a (into X τ σ ρ 2 y)

theorem first_criterion (e : LiftFour.Exact X ρ) (x : Pick.Two X τ σ) :
    Pick.Liftable x ↔ ∀ y, first u x y = 0 := by
  rw [from_four ρ,←LiftFour.equality u e,AddMonoidHom.mem_ker]
  refine ⟨fun h y => DFunLike.congr_fun h (into X τ σ ρ 2 y),fun h => ?_⟩
  apply AddMonoidHom.ext
  intro z
  obtain ⟨y,rfl⟩ := (into X τ σ ρ 2).surjective z
  exact h y

#print axioms from_four
#print axioms lifted_zero
#print axioms first_criterion
end FourSelmer.Split
