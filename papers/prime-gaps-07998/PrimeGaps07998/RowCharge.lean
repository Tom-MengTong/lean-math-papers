import PrimeGaps07998.FreeCube

/-! Sum the two prices separately. Unit weights are estimated elsewhere.
The first q coefficient is kept until the original exact cutoff has been used. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real
open scoped ArithmeticFunction

variable {L t s y z : ℝ} {q a v : ℕ} {K J : Finset ℕ}

def outerCost (L : ℝ) := 800000000*L^3

theorem log_charge (h : Regime L y z (exp (t*L))) (ht : Tag L t K) (hs : Tag L s J)
    (hq : q ∈ Icc 1 (tagCap L t)) (ha : a ∈ Icc 1 (tagCap L s)) :
    |lam L K q * (lam L J a * logSlice (cutoff L β) (top L t y) y z q a)| ≤
      outerCost L * freeCost L (a*q) := by
  obtain ⟨hr,hn⟩ := free_gates h hq (mem_Icc.mp ha).1
  have hh := free_log h.ends hr hn (cutoff L β / a)
  rw [abs_mul,abs_mul,logSlice]
  exact (mul_le_mul (lam_limit h.large ht q)
    (mul_le_mul (lam_limit h.large hs a) hh (abs_nonneg _) (by norm_num)) (by positivity)
    (by norm_num)).trans_eq (by unfold outerCost;ring)

theorem cut_charge (h : Regime L y z (exp (t*L))) (ht : Tag L t K) (hs : Tag L s J)
    (hq : q ∈ Icc 1 (tagCap L t)) (ha : a ∈ Icc 1 (tagCap L s)) (hv : v ∈ Icc 1 (cutV L t s y)) :
    |lam L K q * (lam L J a * Λ v *
      cutSlice (cutoff L β) (top L t y) (cutoff L s) y z q a v)| ≤
      outerCost L * freeCost L (↑(v*a)*q) := by
  obtain ⟨hr,hn⟩ := free_gates h hq (Nat.mul_pos (mem_Icc.mp hv).1 (mem_Icc.mp ha).1)
  have hlog : |Λ v| ≤ 2*L := by
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    have hp : 0 < v := (mem_Icc.mp hv).1
    simpa only [log_exp] using log_le_log (by positivity)
      ((Nat.cast_le.mpr (mem_Icc.mp hv).2).trans (cutV_height h ht s))
  have hh := free_inner h.ends hr hn (max (cutoff L β) (cutoff L s*v) / (v*a))
  rw [abs_mul,abs_mul,abs_mul,cutSlice]
  have hL := h.pos
  exact (mul_le_mul (lam_limit h.large ht q)
    (mul_le_mul (mul_le_mul (lam_limit h.large hs a) hlog (abs_nonneg _) (by norm_num))
      hh (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)).trans_eq
      (by unfold outerCost;ring)

theorem log_total (h : Regime L y z (exp (t*L))) (ht : Tag L t K) (hs : Tag L s J) :
    |∑ q ∈ Icc 1 (tagCap L t), lam L K q *
      ∑ a ∈ Icc 1 (tagCap L s), lam L J a * logSlice (cutoff L β) (top L t y) y z q a| ≤
      outerCost L * cube L (tagCap L t) (tagCap L s) 1 := by
  unfold cube
  simp only [Icc_self,sum_singleton,one_mul,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => log_charge h ht hs hq ha))

theorem cut_total (h : Regime L y z (exp (t*L))) (ht : Tag L t K) (hs : Tag L s J) :
    |∑ q ∈ Icc 1 (tagCap L t), lam L K q *
      ∑ a ∈ Icc 1 (tagCap L s), ∑ v ∈ Icc 1 (cutV L t s y), lam L J a * Λ v *
        cutSlice (cutoff L β) (top L t y) (cutoff L s) y z q a v| ≤
      outerCost L * cube L (tagCap L t) (tagCap L s) (cutV L t s y) := by
  unfold cube
  simp only [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => cut_charge h ht hs hq ha hv)))

end PrimeGaps.Sharp
