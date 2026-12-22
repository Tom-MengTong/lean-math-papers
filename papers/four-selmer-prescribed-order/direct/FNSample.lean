import FNValid
import MSAssembly

/-! One statement of the two classical inputs, on all curves
rather than on the exceptional-set filtration. No analytic
condition or group finiteness is required here. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {p d n h : ℕ} {l k : ℤ} {P Q : Finset ℕ}
  {τ : QFinPlaces} {σ : QRealPlace} {ν : Bool}

def FullComparison (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (P D : Finset ℕ) : Prop :=
  ∀ p ∈ P, ∀ d ∈ D, ∀ [_he : (model ν l k p d).IsElliptic], FirstOn τ σ ν l k p d

theorem FullComparison.retained (H : FullComparison τ σ ν l k P (twists n Q)) :
    ClassicalAt τ σ ν l k P Q n h :=
  fun m p e {_} => H p e.2.1 (twist m) (mem_image_of_mem _ e.1)

def GroupStatement (x : Sample.Row) : Prop :=
  Structured x ∧ x.j % 2 = x.r % 2 ∧ x.valid

theorem RowSize.statement (s : RowSize l k p d) [(model ν l k p d).IsElliptic]
    (H : FirstOn τ σ ν l k p d) :
    GroupStatement (realRow (rational τ σ) ν l k p d) := by
  obtain ⟨D,_⟩ := H
  obtain ⟨r,w⟩ := s.structured ν τ σ
  exact ⟨r,w ⟨D.B,D.rad⟩,s.actual ν τ σ⟩

theorem FullComparison.groups (H : FullComparison τ σ ν l k P (twists n Q))
    (s : ∀ m ∈ tuples n Q, ∀ p ∈ P, RowSize l k p (twist m)) :
    ∀ p ∈ P, ∀ d ∈ twists n Q,
      GroupStatement (realRow (rational τ σ) ν l k p d) := by
  intro p hp d hd
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
  have size := s _ hm _ hp
  have := size.nonsingular ν
  exact size.statement (H _ hp _ hd)

#print axioms RowSize.statement
#print axioms FullComparison.groups
end FourSelmer.Pick
