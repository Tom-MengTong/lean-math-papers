import SievePool

/-! Finite exceptional sets in both applications of the quadratic large sieve. -/

open Finset
namespace FourSelmer
noncomputable section

variable {Z T : ℕ} {Q A : Finset ℕ}

def bad (Q : Finset ℕ) (δ : ℝ) :=
  Q.filter fun m => δ * Q.card < |2 * ((neighbors Q m).card : ℝ) - Q.card|

/-- Diagonal correction and Chebyshev, with the threshold loss shown explicitly. -/
theorem bad_energy (hq : Pool Z Q) {δ : ℝ} (hδ : 2 ≤ δ * Q.card) :
    ((bad Q δ).card : ℝ) * (δ * Q.card)^2 ≤ 4 * ∑ m ∈ Q, (score Q m)^2 := by
  have lower (m : ℕ) (hm : m ∈ bad Q δ) : (δ * Q.card)^2 ≤ 4 * score Q m ^ 2 := by
    obtain ⟨hi,hh⟩ := mem_filter.mp hm
    rw [hq.score_eq m hi]
    have h : δ * Q.card ≤ 2 * |2 * ((neighbors Q m).card : ℝ) - (Q.card - 1 : ℝ)| := by
      rcases lt_abs.mp hh with h|h
      · linarith [le_abs_self (2 * ((neighbors Q m).card : ℝ) - (Q.card - 1 : ℝ))]
      · linarith [neg_le_abs (2 * ((neighbors Q m).card : ℝ) - (Q.card - 1 : ℝ))]
    simpa [mul_pow,sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using (pow_le_pow_left₀ (by linarith : 0 ≤ δ * Q.card) h 2)
  calc
    _ = ∑ _ ∈ bad Q δ, (δ * Q.card)^2 := by simp
    _ ≤ ∑ m ∈ bad Q δ, 4 * score Q m ^ 2 := sum_le_sum lower
    _ ≤ ∑ m ∈ Q, 4 * score Q m ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => by positivity)
    _ = _ := by rw [mul_sum]

/-- Uniform in all subsets of the pool. We leave the saving in its unsimplified form. -/
theorem bad_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z : ℕ}, 0 < Z → ∀ {Q : Finset ℕ}, Pool Z Q →
      ∀ {δ : ℝ}, 2 ≤ δ * Q.card →
      ((bad Q δ).card : ℝ) * (δ * Q.card)^2 ≤
        4 * (C * ((Z : ℝ)*Z)^ε * (Z + (Z : ℝ)) * Q.card) := by
  obtain ⟨C,hC,H⟩ := score_sieve ε hε
  exact ⟨C,hC,fun {_} hz {_} hq {_} hd => (bad_energy hq hd).trans
    (mul_le_mul_of_nonneg_left (H hz hz hq.subset_star hq.subset_star) (by norm_num))⟩

def negative (Q : Finset ℕ) (g : ℕ) :=
  Q.filter fun q => jacobiSym (g : ℤ) q = -1

def zeros (Q : Finset ℕ) (g : ℕ) :=
  Q.filter fun q => q ∣ g

/-- Reciprocity converts the exceptional-divisor condition to a large sieve score.
We keep the contribution of the primes dividing g. -/
theorem score_reciprocity (hq : Pool Z Q) {g : ℕ} (hg : Odd g) :
    score Q g = (Q.card : ℝ) - 2 * (negative Q g).card - (zeros Q g).card := by
  have point (q : ℕ) (h : q ∈ Q) :
      (jacobiSym (q : ℤ) g : ℝ) = 1 -
        2 * (if jacobiSym (g : ℤ) q = -1 then (1 : ℝ) else 0) -
          (if q ∣ g then 1 else 0) := by
    have hp := (hq q h).1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (hq q h).2.1 hg]
    have he : jacobiSym (g : ℤ) q = 0 ↔ q ∣ g := by
      rw [jacobiSym.eq_zero_iff, and_iff_right hp.ne_zero, Int.gcd_eq_natAbs,
        Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_comm]
      exact not_iff_comm.mp (by simpa [Nat.Coprime] using hp.coprime_iff_not_dvd.symm)
    rcases jacobiSym.trichotomy (g : ℤ) q with e|e|e <;> norm_num [← he,e]
  unfold score negative zeros
  rw [sum_congr rfl point, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_filter, ← sum_filter]
  simp

def Exceptional (Q : Finset ℕ) (g : ℕ) : Prop :=
  4 * (negative Q g).card < Q.card ∧ 6 * (zeros Q g).card ≤ Q.card

theorem exceptional_score (hq : Pool Z Q) {g : ℕ} (hg : Odd g)
    (he : Exceptional Q g) : (Q.card : ℝ) ≤ 3 * score Q g := by
  rw [score_reciprocity hq hg]
  obtain ⟨hn,hz⟩ := he
  have hn' : 4 * ((negative Q g).card : ℝ) < Q.card := by exact_mod_cast hn
  have hz' : 6 * ((zeros Q g).card : ℝ) ≤ Q.card := by exact_mod_cast hz
  linarith

/-- Dyadic bound on the total reciprocal weight. In the paper ε = 1/100. -/
theorem dyadic_reciprocal (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T Z : ℕ}, 0 < T → 0 < Z →
    ∀ {A Q : Finset ℕ}, A ⊆ star (2*T) → Pool Z Q →
      (∀ g ∈ A, T ≤ g ∧ Exceptional Q g) →
      (∑ g ∈ A, (g : ℝ)⁻¹) * T * (Q.card : ℝ)^2 ≤
        9 * (C * (((2*T : ℕ) : ℝ)*Z)^ε * (((2*T : ℕ) : ℝ) + Z) * Q.card) := by
  obtain ⟨C,hC,H⟩ := score_sieve ε hε
  refine ⟨C,hC,?_⟩
  intro T Z ht hz A Q ha hq h
  have hb := H (by omega : 0 < 2*T) hz ha hq.subset_star
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 9))
  rw [sum_mul, sum_mul, mul_sum]
  apply sum_le_sum
  intro g hg
  obtain ⟨hgt,he⟩ := h g hg
  have hs := exceptional_score hq (mem_filter.mp (ha hg)).2.1 he
  have hw : (g : ℝ)⁻¹ * T ≤ 1 := by
    rw [inv_mul_le_iff₀ (by exact_mod_cast (ht.trans_le hgt) : 0 < (g : ℝ)), mul_one]
    exact_mod_cast hgt
  refine (mul_le_of_le_one_left (sq_nonneg _) hw).trans ?_
  simpa [mul_pow, show (3 : ℝ)^2 = 9 by norm_num] using (pow_le_pow_left₀ (by positivity) hs 2)

#print axioms bad_bound
#print axioms score_reciprocity
#print axioms dyadic_reciprocal
end
end FourSelmer
