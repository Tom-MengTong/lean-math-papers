import PrimeGaps07998.Intervals
import PrimeGaps07998.Mertens

/-! Cost of excluding the large prime factors from W.
The two subintervals use only finite sums with all boundary points assigned. -/

noncomputable section
open Finset
open scoped ArithmeticFunction
namespace PrimeGaps

def primeBand (L u t : ℝ) := (band L u t).filter Nat.Prime

def primeLoss (L u t : ℝ) : ℝ := ∑ p ∈ primeBand L u t, 1 / ((p : ℝ) - 1)

theorem mangoldt_band_upper {L u t : ℝ} (hL : 0 < L) (hu : 0 ≤ u) (ht : u ≤ t) :
    ∑ q ∈ band L u t, (Λ q / q) / L ≤ t - u + 9 / L := by
  have hu' := (remainder_bounds (Real.one_le_exp (mul_nonneg hu hL.le))).1
  have ht' := (remainder_bounds (Real.one_le_exp (mul_nonneg (hu.trans ht) hL.le))).2
  unfold remainder mangoldtSum at hu' ht'
  rw [Real.log_exp] at hu' ht'
  rw [← sum_div, band_sum hL.le ht, div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne', cutoff, cutoff]
  linarith

theorem price_prime {L u t : ℝ} (hL : 10 ^ 9 ≤ L) (hu : 17 / 100 ≤ u)
    {p : ℕ} (hp : p ∈ primeBand L u t) :
    u * (1 / ((p : ℝ) - 1)) ≤ (1001 / 1000) * ((Λ p / p) / L) := by
  have hL' : 0 < L := by linarith
  obtain ⟨hb, h⟩ := mem_filter.mp hp
  have hz := ((mem_band hL').mp hb).2.1
  have h1 : 1 < (p : ℝ) := by exact_mod_cast h.one_lt
  have h2 : (1001 : ℝ) ≤ p := by
    rw [scale, lt_div_iff₀ hL'] at hz
    have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans h1)
    linarith only [mul_le_mul_of_nonneg_right hu hL'.le, hz, hl, hL]
  rw [ArithmeticFunction.vonMangoldt_apply_prime h, div_right_comm]
  change _ ≤ 1001 / 1000 * (scale L p / p)
  have h3 : 0 ≤ u := by linarith
  calc
    _ ≤ 1001 / 1000 * (u / p) := by
      have h5 : 0 < (p : ℝ) - 1 := sub_pos.mpr h1
      have h6 : 0 < (p : ℝ) := zero_lt_one.trans h1
      field_simp
      linarith only [h2]
    _ ≤ _ := by gcongr

theorem primeLoss_upper {L u t : ℝ} (hL : 10 ^ 9 ≤ L) (hu : 17 / 100 ≤ u)
    (ht : u ≤ t) :
    u * primeLoss L u t ≤ 1001 / 1000 * (t - u + 9 / L) := by
  have hL' : 0 < L := by linarith
  rw [primeLoss, mul_sum]
  calc
    _ ≤ ∑ q ∈ primeBand L u t, 1001 / 1000 * ((Λ q / q) / L) :=
      sum_le_sum fun _ hp => price_prime hL hu hp
    _ ≤ ∑ q ∈ band L u t, 1001 / 1000 * ((Λ q / q) / L) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => ?_
      have hq : 0 ≤ Λ q := ArithmeticFunction.vonMangoldt_nonneg
      positivity
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mangoldt_band_upper hL' (by linarith) ht) (by norm_num)

theorem primeLoss_split {L u v t : ℝ} (hL : 0 < L) (hu : u ≤ v) (ht : v ≤ t) :
    primeLoss L u t = primeLoss L u v + primeLoss L v t := by
  have hun : primeBand L u t = primeBand L u v ∪ primeBand L v t := by
    ext q
    simp only [primeBand, mem_filter, mem_union, mem_band hL]
    constructor
    · rintro ⟨⟨h1,h2,h3⟩,h4⟩
      rcases le_or_gt (scale L q) v with h | h
      · exact Or.inl ⟨⟨h1,h2,h⟩,h4⟩
      · exact Or.inr ⟨⟨h1,h,h3⟩,h4⟩
    · rintro (⟨⟨h1,h2,h3⟩,h4⟩ | ⟨⟨h1,h2,h3⟩,h4⟩)
      · exact ⟨⟨h1,h2,h3.trans ht⟩,h4⟩
      · exact ⟨⟨h1,hu.trans_lt h2,h3⟩,h4⟩
  have hd : Disjoint (primeBand L u v) (primeBand L v t) := by
    refine disjoint_left.mpr fun q h₁ h₂ => ?_
    have h := ((mem_band hL).mp (mem_filter.mp h₁).1).2.2
    exact (not_lt.mpr h) ((mem_band hL).mp (mem_filter.mp h₂).1).2.1
  rw [primeLoss, hun, sum_union hd]
  rfl

theorem primeLoss_shell {L : ℝ} (hL : 10 ^ 9 ≤ L) :
    primeLoss L (17 / 100) H ≤ 1993 / 10000 := by
  have hL' : 0 < L := by linarith
  have hε : 9 / L ≤ 9 / (10 ^ 9) := by gcongr
  have h1 := primeLoss_upper hL (le_refl (17 / 100 : ℝ))
    (show (17 / 100 : ℝ) ≤ 188 / 1000 by norm_num)
  have h2 := primeLoss_upper hL (show (17 / 100 : ℝ) ≤ 188 / 1000 by norm_num)
    (show (188 / 1000 : ℝ) ≤ H by norm_num [H])
  rw [primeLoss_split hL' (v := 188 / 1000) (by norm_num) (by norm_num [H])]
  unfold H at *
  linarith only [h1,h2,hε]

end PrimeGaps
