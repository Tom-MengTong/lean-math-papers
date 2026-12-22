import Endpoint

/-! The two claims of the clique lemma with the manuscript's affine rows.
The slope and offset are integers. Neither is required to be positive. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

def affineValue (ell k : ℤ) (p : ℕ) := (ell * (p:ℤ) + k).toNat

/-- Only the lower density and the two upper cutoffs are used.
The same constant works even if ell and k vary with X. -/
structure AffineSample (B S : Finset ℕ) (ell k : ℤ) (A X : ℝ) : Prop where
  slope : ell ≠ 0
  size : X ≤ A * log X * S.card
  primes : ∀ p ∈ S, p.Prime
  cutoffP : ∀ p ∈ S, (p:ℝ) ≤ A*X
  positive : ∀ p ∈ S, 0 < ell*(p:ℤ)+k
  cutoffN : ∀ p ∈ S, (affineValue ell k p : ℝ) ≤ A*X
  sf : ∀ p ∈ S, Squarefree (affineValue ell k p)
  odd : ∀ p ∈ S, Odd (affineValue ell k p)
  avoids : ∀ p ∈ S, ∀ b ∈ B, ¬ b ∣ affineValue ell k p

theorem affine_rows {B S : Finset ℕ} {ell k : ℤ} {A X : ℝ}
    (hb : ∀ b ∈ B, b.Prime ∧ Odd b) (hs : AffineSample B S ell k A X) :
    RowFamily S (affineValue ell k) (8 * ∏ b ∈ B, b) ⌈A*X⌉₊ ∧
      ∀ p ∈ S, p ∈ Ioc 0 ⌈A*X⌉₊ := by
  refine ⟨⟨affine_inj S hs.slope hs.positive,fun p hp => Nat.cast_le.mp
    ((hs.cutoffN p hp).trans (Nat.le_ceil _)),hs.sf,hs.odd,?_⟩,?_⟩
  · intro p hp
    refine Nat.coprime_mul_iff_left.mpr ⟨?_,Nat.coprime_prod_left_iff.mpr fun b h =>
      (hb b h).1.coprime_iff_not_dvd.mpr (hs.avoids p hp b h)⟩
    exact (Nat.coprime_two_left.mpr (hs.odd p hp)).pow_left 3
  · intro p hp
    exact mem_Ioc.mpr ⟨(hs.primes p hp).pos,Nat.cast_le.mp
      ((hs.cutoffP p hp).trans (Nat.le_ceil _))⟩

/-- Simultaneously count the tuples and bound the probability of rejection
for a uniform pair of a prime and a distinct product. The weighted BV
estimate is used only for the latter conclusion. -/
theorem affine_clique (weighted : WeightedBV) {B : Finset ℕ}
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
          ((S.card:ℝ) * (twists (2*h) Q).card) ≤ C / (log X)^r := by
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  have d : 8 ∣ M := (modulus_conditions hb).2.1
  have ha : 0 < A := by linarith
  obtain ⟨c,hc,H⟩ := paper_exclusions weighted d B hk hu
    (show 0 < (A+1)*A by positivity) r
  refine ⟨c,hc,?_⟩
  filter_upwards [H,(height_tends hk).eventually (paper_statistics d B),
      eventually_gt_atTop (1:ℝ),eventually_ge_atTop (A+1)] with X hX hq hx hax
  refine ⟨hq,hX.1,?_⟩
  intro S ell k hs
  have hp : 0 < X := by linarith
  have hl := log_pos hx
  have hn : 0 < S.card := by
    by_contra! he
    have hz := Nat.eq_zero_of_le_zero he
    have hd := hs.size
    rw [hz,Nat.cast_zero,mul_zero] at hd
    exact hp.not_ge hd
  have hlow := (le_mul_of_one_le_left hp.le hA).trans (Nat.le_ceil (A*X))
  have hhigh : (⌈A*X⌉₊:ℝ) ≤ (A+1)*X := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ A*X by positivity)]
  have hh : (⌈A*X⌉₊:ℝ) ≤ X^2 := hhigh.trans (by nlinarith)
  have hd : (⌈A*X⌉₊:ℝ) ≤ (A+1)*A*log X*S.card :=
    hhigh.trans (by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hs.size (show 0 ≤ A+1 by positivity))
  obtain ⟨hr,hs'⟩ := affine_rows hb hs
  have ht := hX.1
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← mul_assoc c]
  exact hX.2 _ S (affineValue ell k) hr hs' hlow hh hd

#print axioms affine_rows
#print axioms affine_clique
end
end FourSelmer
