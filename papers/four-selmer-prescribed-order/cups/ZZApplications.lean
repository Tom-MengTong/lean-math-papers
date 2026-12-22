import ZZLaw
import XSApp

/-! The weighted replacement estimate on the actual Selmer row.
Every row has the stated group type, including discarded rows.
All geometric and cohomological comparison inputs are discharged. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

theorem application_law {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (s : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      let D := twists (2*h) Q
      ∀ (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool),
      (∀ p ∈ P, Application ν l k p) →
      let x := realRow (rational τ σ) ν l k
      let t := width l k
      (∀ p ∈ P, ∀ d ∈ D, GroupStatement (x p d)) ∧
      0 < P.card ∧ 0 < D.card ∧ ∀ (α w : ℕ → ℂ) (u : Test),
        (∀ p ∈ P, ‖α p‖ ≤ 1) → (∀ d ∈ D, ‖w d‖ ≤ 1) → bounded u →
        ‖∑ p ∈ P, α p * ∑ d ∈ D, w d *
          (u (t p) (x p d).r (x p d).j - starMean h (t p) u)‖ /
          ((P.card:ℝ)*D.card) ≤ C/(log X)^s := by
  obtain ⟨C,hC,H⟩ := general_law hb hk hu hA s
  refine ⟨C,hC,?_⟩
  filter_upwards [H,application_L hb hk hu hA] with X e L
  intro h Q D P l k a u low low' τ σ ν app
  exact e P l k a u low low' τ σ ν (L P l k a u low low' ν app τ σ)

#print axioms application_law
end FourSelmer.Pick
