import MSCharge

/-! Direct rejected-pair estimate with the weighted BV theorem supplied. -/
open Finset Real Filter
namespace FourSelmer

theorem weighted_checked : WeightedBV :=
  BombieriVinogradov.WeightedBombieriVinogradov.weighted_bombieri_vinogradov

theorem affine_clique_closed {B : Finset ℕ}
    (hb : ∀ b ∈ B, b.Prime ∧ Odd b) {κ A : ℝ}
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (r : ℕ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      Statistics h Q ∧ 0 < (twists (2*h) Q).card ∧
      ∀ (S : Finset ℕ) (ell k : ℤ), AffineSample B S ell k A X →
        ((rejectedPairs S (affineValue ell k) h Q).card:ℝ) /
          ((S.card:ℝ) * (twists (2*h) Q).card) ≤ C / (log X)^r :=
  affine_clique weighted_checked hb hk hu hA r

#print axioms affine_clique_closed
end FourSelmer
