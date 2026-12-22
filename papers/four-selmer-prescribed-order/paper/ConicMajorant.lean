import ConicWeighted

/-! A separable envelope for the relative error. We use only lower
bounds for the two sides in passing to the manuscript's range. -/
open Real Finset
namespace FourSelmer.Conic
noncomputable section
variable {m R : ℕ} [NeZero m] [NeZero R]

def logCost (m : ℕ) := 2*(1+log m)
def factor (m R : ℕ) := 2 * (R:ℝ)^2 * (mult m)^2 * √m * (logCost m)^2

theorem divisor_mult (hs : Squarefree m) : (m.divisors.card:ℝ) = mult m := by
  have hd : m.divisors.card = 2^m.primeFactors.card := by
    rw [Nat.card_divisors (NeZero.ne m)]
    calc
      _ = ∏ _ ∈ m.primeFactors, (2:ℕ) := by
        refine prod_congr rfl fun p hp => ?_
        rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)]
      _ = _ := prod_const _
  rw [hd,Nat.cast_pow,Nat.cast_ofNat,mult]

theorem unscale (hs : Squarefree m) (R H J : ℕ) :
    m * discrepancy m R H J = (R:ℝ)^2 *
      (mult m ^ 2 * √m * (m * logCost m ^ 2 + ((H:ℝ)/R + (J:ℝ)/R + 2) * logCost m)
       + mult m * ((H:ℝ)/R + (J:ℝ)/R + 1)) := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  unfold discrepancy roundedErr scaledErr budget logCost
  rw [divisor_mult hs]
  field_simp

theorem envelope {M d q L W : ℝ} (hm : 0 ≤ M) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hl : 1 ≤ L) (hw : 0 ≤ W) :
    d^2*q*(M*L^2+(W+2)*L) + d*(W+1) ≤ 2*d^2*q*L^2*(M+W+2) := by
  have h1 : L ≤ L^2 := by nlinarith
  have h2 : d ≤ d^2*q*L^2 := by
    have ht := one_le_mul_of_one_le_of_one_le hq (hl.trans h1)
    rw [mul_assoc]
    exact (show d ≤ d^2 by nlinarith).trans (le_mul_of_one_le_right (sq_nonneg _) ht)
  have h3 : d*(W+1) ≤ d^2*q*L^2*(M+W+2) := by gcongr <;> linarith
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left h1 (show 0 ≤ W+2 by linarith)) (M*L^2))
    (show 0 ≤ d^2*q by positivity)) h3).trans_eq ?_
  ring

theorem majorant (hs : Squarefree m) (H J : ℕ) :
    m * discrepancy m R H J ≤ factor m R * ((m:ℝ)+H+J+2) := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.one_le
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast NeZero.one_le
  have hd : 1 ≤ mult m := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hq : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr hm
  have hl : 1 ≤ logCost m := by unfold logCost; linarith [log_nonneg hm]
  have he := envelope (Nat.cast_nonneg m) hd hq hl
    (show 0 ≤ (H:ℝ)/R + (J:ℝ)/R by positivity)
  have ht : ((m:ℝ)+((H:ℝ)/R+(J:ℝ)/R)+2) ≤ (m:ℝ)+H+J+2 := by
    linarith [div_le_self (Nat.cast_nonneg H) hr,div_le_self (Nat.cast_nonneg J) hr]
  rw [unscale hs]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  unfold factor
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
  exact le_of_eq (by ring)

#print axioms unscale
#print axioms majorant
end
end FourSelmer.Conic
