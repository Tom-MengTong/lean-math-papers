import ZSForm
import ZTRow

/-! The parity restriction is unconditional, including on discarded rows.
Neither the density argument nor an identification with tangent symbols
is needed to construct a form with the correct radical. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith
open TauCeti ContCohomology
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Split
open FourSelmer.Pick
variable {l k : ℤ} {p d : ℕ} (s : RowSize l k p d) (ν : Bool)
  (τ : QFinPlaces) (σ : QRealPlace)

include s in
theorem actual_radical :
    Tier.RadicalInput (Pick.model ν l k p d) τ (fun _ : Unit => σ) := by
  let _ := s.nonsingular ν
  obtain ⟨D,_⟩ := first_pair (ν:=ν) (l:=l) (k:=k) (p:=p) (d:=d)
    (actual s ν chosenPlaces) τ σ (patch s chosenPlaces)
  exact ⟨D.B,D.rad⟩

include s in
theorem all_parity :
    (realRow (Pick.rational τ σ) ν l k p d).j % 2 =
      (realRow (Pick.rational τ σ) ν l k p d).r % 2 :=
  (s.structured ν τ σ).2 (actual_radical s ν τ σ)

#print axioms actual_radical
#print axioms all_parity
end FourSelmer.Split
