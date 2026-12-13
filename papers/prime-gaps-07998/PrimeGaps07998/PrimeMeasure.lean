import PrimeGaps07998.WholeCost

/-! Uniform distribution bounds for the actual ν_p = log(p)/(L(p−1)).
Lower bounds pay all higher powers. Upper bounds retain the change from p
to p−1. Endpoints are closed on the right. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset LocalMass Radical
open scoped ArithmeticFunction

variable {L y : ℝ} {K : ℕ}

theorem prime_nonneg (hl : 0 ≤ L) {p : ℕ} (hp : Nat.Prime p) :
    0 ≤ primeWeight L p :=
  div_nonneg (div_nonneg (Real.log_natCast_nonneg _) hl)
    (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

theorem prime_change (hl : 0 < L) {p : ℕ} (hp : Nat.Prime p) :
    0 ≤ primeWeight L p - linkWeight L p ∧
      primeWeight L p - linkWeight L p ≤ charge p / L := by
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h2 := sub_pos.mpr h1
  have he : primeWeight L p - linkWeight L p = Real.log p / ((p:ℝ)*(p-1)) / L := by
    rw [primeWeight,scale,linkWeight,ArithmeticFunction.vonMangoldt_apply_prime hp]
    field_simp
    ring
  rw [he]
  exact ⟨div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (by positivity)) hl.le,
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) hl.le⟩

theorem prime_prefix (hl : 0 < L) (hy : 0 ≤ y) :
    y - 38 / L ≤ ∑ p ∈ low (cutoff L y), primeWeight L p ∧
      ∑ p ∈ low (cutoff L y), primeWeight L p ≤ y + 42 / L := by
  let N := cutoff L y
  have he : (∑ p ∈ low N, linkWeight L p) +
      (∑ q ∈ ids N with ¬q.Prime, linkWeight L q) = density (ids N) L :=
    sum_filter_add_sum_filter_not (ids N) Nat.Prime _
  have ht : (∑ q ∈ ids N with ¬q.Prime, linkWeight L q) ≤ 36/L := by
    unfold linkWeight
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (nonprime_weight N) hl.le
  have h1 : ∑ p ∈ low N, linkWeight L p ≤ ∑ p ∈ low N, primeWeight L p :=
    sum_le_sum fun p hp => sub_nonneg.mp (prime_change hl (base_primes _ _ hp)).1
  have h2 : (∑ p ∈ low N, primeWeight L p) - (∑ p ∈ low N, linkWeight L p) ≤ 36/L := by
    rw [← sum_sub_distrib]
    refine (sum_le_sum fun p hp => (prime_change hl (base_primes _ _ hp)).2).trans ?_
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (charge_sum (base_primes N)) hl.le
  have h3 : (∑ p ∈ low N, linkWeight L p) ≤ density (ids N) L :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => linkWeight_nonneg hl.le _
  have htight : y - 2/L ≤ density (ids N) L ∧ density (ids N) L ≤ y + 6/L := by
    have e : density (ids N) L = remainder (Real.exp (y*L)) / L + y := by
      rw [density,← sum_div,remainder,Real.log_exp,mangoldtSum]
      unfold N cutoff ids
      field_simp
      ring
    rw [e]
    obtain ⟨ha,hb⟩ := remainder_tight (Real.one_le_exp (mul_nonneg hy hl.le))
    constructor <;> field_simp <;> linarith
  change y - 38/L ≤ ∑ p ∈ low N, primeWeight L p ∧
    ∑ p ∈ low N, primeWeight L p ≤ y + 42/L
  constructor
  · rw [show (38:ℝ)/L = 2/L + 36/L by ring]; linarith only [he,ht,h1,htight.1]
  · rw [show (42:ℝ)/L = 6/L + 36/L by ring]; linarith only [h2,h3,htight.2]

theorem supported_prime_upper (hl : 0 < L) (hy : 0 ≤ y) {s : Finset ℕ}
    (hp : AllPrime s) (hs : ∀ p ∈ s, scale L p ≤ y) :
    ∑ p ∈ s, primeWeight L p ≤ y + 42/L := by
  have sub : s ⊆ low (cutoff L y) := by
    intro p hm
    have h := hp p hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.one_le,(le_cutoff hl h.pos).mpr (hs p hm)⟩,h⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun p h _ =>
    prime_nonneg hl.le (base_primes _ _ h)).trans (prime_prefix hl hy).2

end PrimeGaps.Pair
