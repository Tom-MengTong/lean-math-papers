import ITBound
import RMAverage

/-! Use the binomial model for the marked dimensions. No
full-Selmer or four-descent hypothesis is used. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

theorem intrinsic_law {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool),
      ∀ x : ℕ → ℕ → ℕ × ℕ, Reports τ σ ν l k P Q (n+1) h x →
      0 < P.card ∧ 0 < (twists (2*h) Q).card ∧
      lawGap P (twists (2*h) Q) (fun p D => indexCode (x p D)) (width l k) h
        (C/(log X)^r * ((P.card:ℝ)*(twists (2*h) Q).card)) := by
  obtain ⟨C,hC,H⟩ := intrinsic_score hb hk hu hA r
  obtain ⟨K,hK,F⟩ := score_to_binomial hb hk hu hA r
  refine ⟨C+K,add_pos hC hK,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,F,eventually_gt_atTop (0:ℝ)] with X h e hx
  intro m Q n hn P l k ha u low low' τ σ ν x R
  have hp : 0 < P.card := by
    by_contra! he
    have hm := ha.size
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at hm
    exact hx.not_ge hm
  have a := h n hn P l k ha u low low' τ σ ν x R
  rw [hn] at a
  refine ⟨hp,e.1,?_⟩
  rw [add_div,add_mul]
  exact lawGap.of_score a (e.2 P l k ha u)

#print axioms intrinsic_law
end FourSelmer.Pick
