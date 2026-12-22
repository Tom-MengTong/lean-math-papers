import MixedReplace
import QEstimate

/-! Arithmetic replacement for the marked curves with the three
Cassels tangent rules. No exponential-sum, discrepancy, distribution
or point-count hypothesis. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical

lemma extend_sample {B P : Finset ℕ} {l k : ℤ} {A A' X : ℝ} (he : A ≤ A') (hx : 1 ≤ X)
    (ha : AffineSample B P l k A X) (hs : Supported B l k A X) :
    AffineSample B P l k A' X ∧ Supported B l k A' X := by
  have ht := mul_le_mul_of_nonneg_right he (zero_le_one.trans hx)
  exact ⟨⟨ha.slope,ha.size.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (Real.log_nonneg hx)) (Nat.cast_nonneg _)),
    ha.primes,fun p hp => (ha.cutoffP p hp).trans ht,ha.positive,
    fun p hp => (ha.cutoffN p hp).trans ht,ha.sf,ha.odd,ha.avoids⟩,
    ⟨hs.hk,hs.hlb.trans he,hs.hkb.trans ht,hs.supp⟩⟩

theorem arithmetic_comparison {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (f : Marks (rational τ σ) ν l k (n+1) h P Q),
      TangentRows f →
      Observe.comparison P Q l k (good P l k h) (matrix f) (width l k) (C/(log X)^r) := by
  obtain ⟨K,_,hK⟩ := Arc.Expand.estimate
  have e : A ≤ max A K := le_max_left _ _
  obtain ⟨C,hC,H⟩ := full_all_blocks hb hk hu (hA.trans e) (hK _ (le_max_right _ _)) r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with X h hx
  intro m Q n hn P l k ha u low low' τ σ ν f L
  obtain ⟨ha',hu'⟩ := extend_sample e hx ha u
  exact h n hn P l k ha' hu'
    (fun p hp => (low p hp).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)))
    (fun p hp => (low' p hp).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)))
    τ σ ν f L

#print axioms arithmetic_comparison

theorem arithmetic_labeled {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (f : Marks (rational τ σ) ν l k (n+1) h P Q),
      TangentRows f →
      labeledGap P (twists (n+1) Q) 0 l k (width l k) (realRow (rational τ σ) ν l k)
        ((C/(log X)^r + charge P Q (good P l k h) (matrix f)) *
          ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨K,_,hK⟩ := Arc.Expand.estimate
  have e : A ≤ max A K := le_max_left _ _
  obtain ⟨C,hC,H⟩ := from_all_blocks hb hk hu (hA.trans e) (hK _ (le_max_right _ _)) r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with X h hx
  intro m Q n hn P l k ha u low low' τ σ ν f L
  obtain ⟨ha',hu'⟩ := extend_sample e hx ha u
  exact h n hn P l k ha' hu'
    (fun p hp => (low p hp).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)))
    (fun p hp => (low' p hp).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)))
    τ σ ν f L

#print axioms arithmetic_labeled

end FourSelmer.Pick
