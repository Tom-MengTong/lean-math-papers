import PrimeGaps07998.Window

/-! Paying for p | k and for replacing (log p)/(Lp) by ν_p.
All multipliers may depend on p, L and the two endpoints. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset LocalMass Radical
open scoped ArithmeticFunction

variable {K p : ℕ} {L C : ℝ} {f g F G : Column}

theorem small_lift (hp : 0 < p) (hf : Small K f) : Small K (liftPrime K p f) := by
  intro k hk
  unfold liftPrime
  split
  · norm_num
  split
  · next h =>
      exact hf _ (mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hk).1 hp,h⟩)
  · norm_num

theorem diag_jump (K p : ℕ) (L : ℝ) (f g : Column) :
    diag K L (jump K p f) g = diag K L (liftPrime K p f) g + charged K L f g p := by
  rw [diag,diag,charged,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hd : p ∣ k <;> simp [hd,jump,liftPrime]

theorem link_charge (hl : 0 < L) (hp : p.Prime) :
    linkWeight L p * (2/p) ≤ 2 * charge p / L := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h0 : 0 < (p:ℝ) := by linarith
  have h2 := sub_pos.mpr h1
  refine (mul_le_mul_of_nonneg_right (sub_nonneg.mp (prime_change hl hp).1)
    (show (0:ℝ) ≤ 2/p by positivity)).trans ?_
  unfold primeWeight scale charge
  field_simp
  linarith

theorem lift_change (hL : 100 ≤ L) (hf : Small K f) (hg : Small K g)
    (hk : Real.log K ≤ L) (hp : p.Prime) :
    |linkWeight L p * diag K L (jump K p f) g -
     primeWeight L p * diag K L (liftPrime K p f) g| ≤ 4 * charge p / L := by
  have hl : 0 < L := by linarith
  obtain ⟨h0,h1⟩ := prime_change hl hp
  let D := diag K L (liftPrime K p f) g
  have ha : |linkWeight L p * charged K L f g p| ≤ 2 * charge p / L := by
    rw [abs_mul,abs_of_nonneg (linkWeight_nonneg hl.le p)]
    exact (mul_le_mul_of_nonneg_left (charged_bound hL hk hf hg hp)
      (linkWeight_nonneg hl.le p)).trans (link_charge hl hp)
  have hb : |(primeWeight L p - linkWeight L p) * D| ≤ charge p/L * 2 := by
    rw [abs_mul,abs_of_nonneg h0]
    exact mul_le_mul h1 (diag_bound hL hk (small_lift hp.pos hf) hg)
      (abs_nonneg _) (h0.trans h1)
  rw [diag_jump,show linkWeight L p * (D + charged K L f g p) - primeWeight L p * D =
    linkWeight L p * charged K L f g p - (primeWeight L p - linkWeight L p) * D by ring]
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem charge_err (hl : 0 < L) (hC : 0 ≤ C)
    (he : ∀ p ∈ low K, |F p - G p| ≤ C * charge p/L) :
    |(∑ p ∈ low K, F p) - ∑ p ∈ low K, G p| ≤ C * 36/L := by
  rw [← sum_sub_distrib]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum he)).trans ?_
  rw [← sum_div,← mul_sum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (charge_sum (base_primes K)) hC) hl.le

theorem link_err (hL : 100 ≤ L) (hC : 0 ≤ C)
    (he : ∀ p ∈ low (cutoff L H), |F p - G p| ≤ C) :
    let K := cutoff L H
    |(∑ p ∈ low K, linkWeight L p * F p) -
      ∑ p ∈ low K, linkWeight L p * G p| ≤ C := by
  intro K
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := mul_le_of_le_one_left hC (total_prime hL)
  rw [sum_mul] at hh
  refine le_trans (sum_le_sum fun p hp => ?_) hh
  have h := linkWeight_nonneg (by linarith : 0 ≤ L) p
  rw [← mul_sub,abs_mul,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (he p hp) h

end PrimeGaps.Pair
