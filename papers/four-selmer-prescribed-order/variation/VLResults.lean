import RZResults
import VLEvent

/-! The arithmetic replacement bound, in exact variation form, for
the same matrices as the mixed rank theorem. The sum over outcomes is
inside the bound, with no dimension or alphabet loss. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical

theorem curve_variation {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ ν : Bool,
      (∃ D : Data (n+1), ∀ (τ : QFinPlaces) (σ : QRealPlace) (ρ : CasselsRelations.Arith.Places),
        OnMarks τ σ ν l k P Q h D ρ ∧
        (HypothesisL τ σ ν l k P Q (2*h) → CurveData τ σ ν l k P Q h D ρ)) ∧
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ρ : CasselsRelations.Arith.Places) (D : Data (n+1)),
        OnMarks τ σ ν l k P Q h D ρ →
        Universal ν l k P Q h D ∧
        Observe.variation P Q l k (good P l k h) D (width l k) (C/(log X)^r) ∧
        ∀ m ∈ tuples (n+1) Q, Diag.Window.Tail P X A l k h m D := by
  simpa only [Observe.variation_iff] using mixed_rank_and_replacement hb hk hu hA r

#print axioms curve_variation
end FourSelmer.Pick
