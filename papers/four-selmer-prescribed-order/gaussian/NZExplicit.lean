import NZSamples

/-! The opening theorem, with both logarithmic rates spelled out in
NGApply. The order and rank events use the cohomological row. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Gaussian FourSelmer.Fibers
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.PrimeSample
open FourSelmer.Pick

variable {c : ℕ} {κ R u v d : ℝ}

theorem gap_two_order (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (h3 : 0 ≤ d) :
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Prescribed R u v d X h (fixed 1 2 c X) (window (classes 8 ∅) h) 1 2 false := by
  have a : ∀ (B : Finset ℕ) (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q), B = ∅ →
      ∀ h, pool hb h = window (classes 8 ∅) h := by
    rintro _ _ rfl h
    rfl
  simpa only [a _ (odd_support gap.shift.odd) Nat.primeFactors_one,Nat.cast_one,Nat.cast_ofNat]
    using fixed_order gap hc hk hu hR h1 h2 h3

theorem intro_theorem (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hR : 0 ≤ R) :
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let P := fixed 1 2 c X
      let D := twists (2*h) (window (classes 8 ∅) h)
      ∀ (τ : QFinPlaces) (σ : QRealPlace),
      let x := realRow (rational τ σ) false 1 2
      ∀ m, centralOrder R h m →
        Result R h m (mass (P ×ˢ D)) (fun y => x y.val.1 y.val.2)
          (shiftedMain h m (mass (P ×ˢ D)) (fun y => width 1 2 y.val.1)) := by
  have h0 : (0:ℝ) ≤ 0 := le_rfl
  filter_upwards [gap_two_order hc hk hu hR h0 h0 h0,Gaussian.compatible hk hu] with X e K
  intro h P D τ σ
  exact ((e τ σ).total K h0 h0).orders

#print axioms gap_two_order
#print axioms intro_theorem
end FourSelmer.PrimeSample
