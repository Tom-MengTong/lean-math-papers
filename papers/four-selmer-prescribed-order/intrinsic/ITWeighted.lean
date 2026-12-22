import ITLaw
/-! Normalized weighted law for the geometric evaluation on the
actual marked subspace of the two-Selmer group. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

/-- Only agreement on retained rows is needed. The test can see the
label, and the statistic may have arbitrary values on exceptional rows. -/
theorem label_replacement {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      ∀ x : ℕ → ℕ → ℕ × ℕ, Reports τ σ ν l k P Q (2*h) h x →
      let t := width l k
      0 < P.card ∧ 0 < D.card ∧ ∀ (α w : ℕ → ℂ) (u : Test),
        (∀ p ∈ P, ‖α p‖ ≤ 1) → (∀ d ∈ D, ‖w d‖ ≤ 1) → bounded u →
        ‖∑ p ∈ P, α p * ∑ d ∈ D, w d *
          (u (t p) (x p d).1 (x p d).2 - starMean h (t p) u)‖ /
          ((P.card:ℝ)*D.card) ≤ C/(log X)^s := by
  obtain ⟨C,hC,H⟩ := intrinsic_law hb hk hu hA s
  refine ⟨C,hC,?_⟩
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,
    (height_tends hk).eventually (eventually_ge_atTop (1:ℕ))] with X e hh
  intro h Q D P l k a u low low' τ σ ν x R
  let n := 2*h-1
  have hn : n+1 = 2*h := by unfold n h; omega
  rw [←hn] at R
  obtain ⟨hp,hd,g⟩ := e n hn P l k a u low low' τ σ ν x R
  refine ⟨hp,hd,?_⟩
  intro α w v hα hw hv
  simpa only [indexCode_r,indexCode_j] using g.normalized hp hd α w v hα hw hv

#print axioms label_replacement
end FourSelmer.Pick
