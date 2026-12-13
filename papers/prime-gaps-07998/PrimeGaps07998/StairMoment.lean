import PrimeGaps07998.PrimeStair

/-! Compare the discrete measure of primes, transported by log p / L,
with the moments of the uniform measure, from below. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Height
open Finset Real

theorem power_step {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (k : ℕ) :
    x^(k+1) - y^(k+1) ≤ (k+1:ℝ) * (x-y) * x^k := by
  have hx := hy.trans h
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have hp := sub_nonneg.mpr h
    have hh := mul_le_mul_of_nonneg_left ih hy
    have hs := mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ ((k:ℝ)+1)*(x-y)*x^k)
    rw [pow_succ x (k+1),pow_succ y (k+1),pow_succ x k]
    rw [pow_succ x k] at hh
    linarith only [hh,hs]

def remaining (L : ℝ) (i : ℕ) := max (1-(stairs i+40)/L) 0

theorem remain_step {L : ℝ} (hl : 0 < L) (i k : ℕ) :
    L * (remaining L i ^ (k+1) - remaining L (i+1) ^ (k+1)) ≤
      (k+1:ℝ)*step (i+1)*(remaining L i)^k := by
  have he : stairs (i+1) = stairs i + step (i+1) := by
    unfold stairs;rw [sum_Icc_succ_top (by omega : 1 ≤ i+1)]
  have hp := step_nn (i+1)
  have h : remaining L (i+1) ≤ remaining L i := by
    unfold remaining;rw [he]
    exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hl.le) _) le_rfl
  have hd : L * (remaining L i - remaining L (i+1)) ≤ step (i+1) := by
    rw [mul_comm,← le_div_iff₀ hl,sub_le_iff_le_add]
    unfold remaining;rw [he]
    refine max_le ?_ (add_nonneg (by positivity) (le_max_right _ _))
    apply le_trans _ (add_le_add_right (le_max_left _ _) _)
    field_simp
    linarith
  have hp' : 0 ≤ remaining L i := le_max_right _ _
  refine (mul_le_mul_of_nonneg_left (power_step (show 0 ≤ remaining L (i+1) from le_max_right _ _) h k) hl.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ((k:ℝ)+1)*remaining L i^k)]

theorem steps_end {N : ℕ} {L : ℝ} (hl : 0 < L) (h : L ≤ log (N+1:ℝ)) :
    remaining L N = 0 := by
  unfold remaining
  refine max_eq_right (sub_nonpos.mpr ?_)
  exact (one_le_div hl).mpr (h.trans (stairs_lower N))

theorem prefix_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n = ∑ i ∈ range N, f (i+1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),sum_range_succ,ih]

theorem moment {N : ℕ} {L : ℝ} (hl : 40 ≤ L) (h : L = log (N+1:ℝ)) (k : ℕ) :
    L / (k+1:ℝ) - 40 ≤ ∑ p ∈ small N, (log p/p) * (1-log p/L)^k := by
  have hp : 0 < L := by linarith
  have he : remaining L 0 = 1-40/L := by
    simp only [remaining,stairs,Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),sum_empty,zero_add]
    exact max_eq_left (sub_nonneg.mpr ((div_le_one hp).mpr hl))
  have hN := steps_end hp h.le
  have hb := power_step (sub_nonneg.mpr ((div_le_one hp).mpr hl))
    (show 1-40/L ≤ 1 by linarith [show 0 ≤ 40/L by positivity]) k
  rw [one_pow,one_pow,sub_sub_cancel, mul_one] at hb
  have hb' : L - (k+1:ℝ)*40 ≤ L * (1-40/L)^(k+1) := by
    rw [← mul_div_assoc,le_div_iff₀ hp] at hb
    linarith only [hb]
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have hs := sum_le_sum (s:=range N) fun i _ => remain_step hp i k
  rw [← mul_sum,sum_range_sub' (fun i => (remaining L i)^(k+1)),he,hN,
    zero_pow (by omega : k+1 ≠ 0),sub_zero] at hs
  have hb'' : (∑ i ∈ range N, (k+1:ℝ)*step (i+1)*(remaining L i)^k) ≤
      (k+1:ℝ)*(∑ p ∈ small N, (log p/p)*(1-log p/L)^k) := by
    rw [small,sum_filter,prefix_shift,mul_sum]
    apply sum_le_sum
    intro i hi
    have hlo : log (↑(i+1):ℝ) ≤ L := by
      rw [h];apply log_le_log (by positivity)
      push_cast;gcongr;exact (mem_range.mp hi).le
    have hm : remaining L i ≤ 1-log (↑(i+1):ℝ)/L := by
      refine max_le (sub_le_sub_left (div_le_div_of_nonneg_right ?_ hp.le) _)
        (sub_nonneg.mpr ((div_le_one hp).mpr hlo))
      simpa using stairs_lower i
    have h0 : 0 ≤ remaining L i := le_max_right _ _
    rw [mul_assoc]
    simp only [step]
    split
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h0 hm k) (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)))
        (by positivity)
    · simp
  linarith only [hs,hb',hb'']

end PrimeGaps.Height
