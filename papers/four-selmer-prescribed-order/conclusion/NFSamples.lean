import NFRect
import OZResults

/-! Natural-order comparisons on the original elliptic curves and
prime samples. The height cutoff L on the natural side is shared by
all four specializations and by the theorem under (L). -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Gaussian FourSelmer.Fibers FourSelmer.Pick
open FourSelmer.PrimeSample
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Smith

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {c R ε L u v d z X κ : ℝ} {h : ℕ}
  {P Q : Finset ℕ} {l k : ℤ} {ν : Bool}

def Full (W : WeierstrassCurve ℚ) [W.IsElliptic] (c R ε L u v d z X : ℝ) (h : ℕ)
    (P Q : Finset ℕ) (l k : ℤ) (ν : Bool) : Prop :=
  ∀ (τ : QFinPlaces) (σ : QRealPlace),
    Rectangles W c R ε L u v d z X h P (twists (2*h) Q)
      (realRow (rational τ σ) ν l k) (width l k)

theorem apply_laws (e : Extend W c R ε L h) (p : Laws R u v d z X h P Q l k ν) :
    Full W c R ε L u v d z X h P Q l k ν := fun τ σ => rectangles e (p τ σ)

structure Range (W : WeierstrassCurve ℚ) [W.IsElliptic] (c R ε L : ℝ) : Prop where
  base : Conclusion W c
  radius : 0 ≤ R
  cells : ∀ᶠ h : ℕ in atTop, Extend W c R ε L h

variable {B : Finset ℕ} {a b r : ℕ} {A : ℝ}

theorem Range.general (g : Range W c R ε L)
    (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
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
      Rectangles W c R ε L u v d z X h P D
        (realRow (rational τ σ) ν l k) (width l k) := by
  filter_upwards [(height_tends hk).eventually g.cells,
    all_distributions hb hk hu hA g.radius h1 h2 hd hz] with X e f
  intro h Q D P l k a s lo lo' τ σ ν v
  exact rectangles e (f P l k a s lo lo' τ σ ν v)

theorem Range.gap_two (g : Range W c R ε L) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Full W c R ε L u v d z X h (fixed 1 2 r X) (window (classes 8 ∅) h) 1 2 false := by
  filter_upwards [(height_tends hk).eventually g.cells,
    gap_two_distributions hc hk hu g.radius h1 h2 hd hz] with X e f
  exact apply_laws e f

theorem Range.fixed_gap (g : Range W c R ε L) (f : FixedChoice a b) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Full W c R ε L u v d z X h (fixed a b r X)
        (pool (odd_support f.shift.odd) h) a b false := by
  filter_upwards [(height_tends hk).eventually g.cells,
    fixed_distributions f hc hk hu g.radius h1 h2 hd hz] with X e j
  exact apply_laws e j

theorem Range.centers (g : Range W c R ε L)
    (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    ∀ᶠ k : ℕ in atTop, Center B k →
      let h := height κ k
      Full W c R ε L u v d z k h (center B r k) (pool hb h) (-1) k true := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((height_tends hk).eventually g.cells),
    center_distributions hb hc hk hu g.radius h1 h2 hd hz] with k e j
  exact fun a => apply_laws e (j a)

theorem Range.powers (g : Range W c R ε L) (hb : Odd b) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    ∀ᶠ m : ℕ in atTop,
      let k := b*2^m
      let h := height κ k
      Full W c R ε L u v d z k h (center b.primeFactors r k)
        (pool (odd_support hb) h) (-1) k true := by
  filter_upwards [(powers_increase hb).eventually
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ((height_tends hk).eventually g.cells)),
    powers_distributions hb hc hk hu g.radius h1 h2 hd hz] with m e j
  exact apply_laws e j

#print axioms Range.general
#print axioms Range.gap_two
#print axioms Range.fixed_gap
#print axioms Range.centers
#print axioms Range.powers
end FourSelmer.Smith
