import PGTransfer
import ZZApplications

/-! Section 2. Weighted group law on the full prime samples of Section 3. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.PrimeSample
open FourSelmer.Pick

variable {B : Finset ℕ} {a b c : ℕ} {κ s : ℝ}

def Weighted : Estimate := fun P Q l k ν h ε =>
  let D := twists (2*h) Q
  ∀ (τ : QFinPlaces) (σ : QRealPlace),
  let x := realRow (rational τ σ) ν l k
  let t := width l k
  (∀ p ∈ P, ∀ d ∈ D, GroupStatement (x p d)) ∧
  0 < P.card ∧ 0 < D.card ∧ ∀ (α w : ℕ → ℂ) (u : Test),
    (∀ p ∈ P, ‖α p‖ ≤ 1) → (∀ d ∈ D, ‖w d‖ ≤ 1) → bounded u →
    ‖∑ p ∈ P, α p * ∑ d ∈ D, w d *
      (u (t p) (x p d).r (x p d).j - starMean h (t p) u)‖ /
      ((P.card:ℝ)*D.card) ≤ ε

theorem law_uniform (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (a : ℕ)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    Uniform Weighted hb (control B a) κ s := by
  have hA := (show (1:ℝ) ≤ 4 by norm_num).trans (control_large B a)
  obtain ⟨C,hC,H⟩ := application_law hb hk hu hA s
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with X e P l k r ν app τ σ
  exact e P l k r.affine r.supported r.low_p r.low_n τ σ ν app

theorem fixed_law (f : FixedChoice a b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Weighted (PrimeSample.fixed a b c X) (pool (odd_support f.shift.odd) h) a b false h
        (C/(log X)^s) :=
  (law_uniform (odd_support f.shift.odd) a hk hu s).fixed f hc

theorem center_law (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, Center B k →
      let h := height κ k
      Weighted (PrimeSample.center B c k) (pool hb h) (-1) k true h (C/(log k)^s) :=
  (law_uniform hb 1 hk hu s).center hc

theorem powers_law (hb : Odd b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop,
      let k := b*2^v
      let h := height κ k
      Weighted (PrimeSample.center b.primeFactors c k) (pool (odd_support hb) h) (-1) k true h
        (C/(log k)^s) :=
  (law_uniform (odd_support hb) 1 hk hu s).powers hb hc

theorem gap_two_law (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Weighted (fixed 1 2 c X) (window (classes 8 ∅) h) 1 2 false h (C/(log X)^s) := by
  have a : ∀ (B : Finset ℕ) (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q), B = ∅ →
      ∀ h, pool hb h = window (classes 8 ∅) h := by
    rintro _ _ rfl h
    rfl
  simpa only [a _ (odd_support gap.shift.odd) Nat.primeFactors_one,Nat.cast_one,Nat.cast_ofNat] using fixed_law gap hc hk hu s

#print axioms fixed_law
#print axioms center_law
#print axioms powers_law
#print axioms gap_two_law
end FourSelmer.PrimeSample
