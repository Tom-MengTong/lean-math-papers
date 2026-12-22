import InternalFormula

/-! Two normalizations of arithmetic replacement, from Cassels tangents
on the actual two interior blocks and an unchanged public mixed table. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical

theorem full_tangents {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (surf : Quad.Estimate A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (f : Marks (rational τ σ) ν l k (n+1) h P Q)
        (c : CrossTable),
      CasselsRows f c →
      Observe.comparison P Q l k (good P l k h) (matrix f) (width l k) (C/(log X)^r) := by
  obtain ⟨C,hC,H⟩ := full_split hb hk hu hA surf r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b))] with X h z hM
  intro m Q n hn P l k ha u low low' τ σ ν f c L
  exact h n hn P l k ha u low low' τ σ ν f _ c
    (L.products (scope z ha u low (Q:=Q) rfl) (Place.supported_old hb u hM rfl))

#print axioms full_tangents

theorem from_tangents {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (surf : Quad.Estimate A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (f : Marks (rational τ σ) ν l k (n+1) h P Q)
        (c : CrossTable),
      CasselsRows f c →
      labeledGap P (twists (n+1) Q) 0 l k (width l k) (realRow (rational τ σ) ν l k)
        ((C/(log X)^r + charge P Q (good P l k h) (matrix f)) *
          ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨C,hC,H⟩ := from_split hb hk hu hA surf r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b))] with X h z hM
  intro m Q n hn P l k ha u low low' τ σ ν f c L
  exact h n hn P l k ha u low low' τ σ ν f _ c
    (L.products (scope z ha u low (Q:=Q) rfl) (Place.supported_old hb u hM rfl))

#print axioms from_tangents

end FourSelmer.Pick
