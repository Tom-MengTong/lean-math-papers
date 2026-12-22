import OZReport
import NZExplicit

/-! The unconditional rank-zero event, the prescribed-order result, and
the fixed-pure-rank comparison, for one and the same population.
The exponent d in the corollary and the exponent z for the two
exceptional sets are independent. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Gaussian FourSelmer.Fibers
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

theorem all_distributions {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    {R u v d z : ℝ} (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      let D := twists (2*h) Q
      ∀ (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool),
      HypothesisL τ σ ν l k P Q (2*h) →
      Together.Family R u v d z X h P D (realRow (rational τ σ) ν l k) (width l k) := by
  filter_upwards [general_order hb hk hu hA (le_max_of_le_left hR :
    0 ≤ max R (Central.precision d)) h1 h2 hz,Together.ready hk hu hR hd] with X e W
  intro h Q D P l k a s lo lo' τ σ ν L
  exact Together.on_rectangles W (e P l k a s lo lo' τ σ ν L)

#print axioms all_distributions
end FourSelmer.Pick

namespace FourSelmer.PrimeSample
open FourSelmer.Pick

def Laws (R u v d z X : ℝ) (h : ℕ) (P Q : Finset ℕ) (l k : ℤ) (ν : Bool) : Prop :=
  ∀ (τ : QFinPlaces) (σ : QRealPlace), Together.Family R u v d z X h P (twists (2*h) Q)
    (realRow (rational τ σ) ν l k) (width l k)

variable {B : Finset ℕ} {a b c : ℕ} {κ R u v d z : ℝ}

theorem fixed_distributions (f : FixedChoice a b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Laws R u v d z X h (fixed a b c X) (pool (odd_support f.shift.odd) h) a b false := by
  filter_upwards [fixed_order f hc hk hu (le_max_of_le_left hR :
    0 ≤ max R (Central.precision d)) h1 h2 hz,
    Together.ready hk hu hR hd] with X e W
  intro h τ σ
  exact Together.on_rectangles W (e τ σ)

theorem center_distributions (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    ∀ᶠ k : ℕ in atTop, Center B k →
      let h := height κ k
      Laws R u v d z k h (center B c k) (pool hb h) (-1) k true := by
  filter_upwards [center_order hb hc hk hu (le_max_of_le_left hR :
    0 ≤ max R (Central.precision d)) h1 h2 hz,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (Together.ready hk hu hR hd)] with k e W
  intro C h τ σ
  exact Together.on_rectangles W (e C τ σ)

theorem powers_distributions (hb : Odd b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    ∀ᶠ m : ℕ in atTop,
      let k := b*2^m
      let h := height κ k
      Laws R u v d z k h (center b.primeFactors c k) (pool (odd_support hb) h) (-1) k true := by
  filter_upwards [powers_order hb hc hk hu (le_max_of_le_left hR :
    0 ≤ max R (Central.precision d)) h1 h2 hz,
    (powers_increase hb).eventually ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (Together.ready hk hu hR hd))] with m e W
  intro k h τ σ
  exact Together.on_rectangles W (e τ σ)

theorem gap_two_distributions (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Laws R u v d z X h (fixed 1 2 c X) (window (classes 8 ∅) h) 1 2 false := by
  filter_upwards [gap_two_order hc hk hu (le_max_of_le_left hR :
    0 ≤ max R (Central.precision d)) h1 h2 hz,
    Together.ready hk hu hR hd] with X e W
  intro h τ σ
  exact Together.on_rectangles W (e τ σ)

#print axioms fixed_distributions
#print axioms center_distributions
#print axioms powers_distributions
#print axioms gap_two_distributions
end FourSelmer.PrimeSample
