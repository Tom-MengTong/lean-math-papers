import ZTExact
import ZSRead
import FNGroup

/-! For actual rows all hypotheses of the exact descent criterion are
discharged. Only the comparison of the marked *entries* with tangent
symbols occurs in the corollary for the geometric test. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith
open TauCeti ContCohomology
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
local instance (v : CasselsRelations.Arith.Place) : Algebra ℚ (Loc v) := DivisionRing.toRatAlgebra
namespace FourSelmer.Split
open FourSelmer.Pick FourSelmer.Patch
variable {ν : Bool} {l k : ℤ} {p d : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(Pick.model ν l k p d).IsElliptic]
local notation "W" => Pick.model ν l k p d
variable (s : RowSize l k p d) (ρ : CasselsRelations.Arith.Places)

include s in
theorem patch : LiftFour.Exact W ρ := by
  let u : QFinPlaces := fun _ => IsSepClosed.lift
  let v : QRealPlace := IsSepClosed.lift
  let _ := s.finite_two ν u v
  let _ : Finite ((W).selmerGroup (L:=Loc) ρ 2) :=
    Finite.of_surjective _ (into W u v ρ 2).surjective
  exact exact_split (flatten (splitBasis (M:=rightShift ν l k p) (basis_at s ν))) ρ

theorem radical :
    (Absolute.pairing (actual s ν ρ)).ker = (LiftFour.project W ρ).range :=
  LiftFour.equality _ (patch s ρ)

theorem row_criterion (x : Two W τ σ) :
    Liftable x ↔ ∀ y, first (actual s ν ρ) x y = 0 :=
  first_criterion ρ _ (patch s ρ) x

theorem of_entries (C : Covered τ σ ν l k p d) (m : Matches (actual s ν ρ) τ σ) :
    LiftTest τ σ ν l k p d :=
  test _ C m (patch s ρ)

#print axioms patch
#print axioms radical
#print axioms row_criterion
#print axioms of_entries
end FourSelmer.Split
