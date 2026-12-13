import PrimeGaps07998.FreePrice

/-! Partial summation of log m by nonnegative increments on suffixes,
including the possible empty interval. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real
variable {L y z r : ℝ} {N : ℕ}

def logStep (i : ℕ) := log ↑(i+1) - log i

theorem logStep_pos (i : ℕ) : 0 ≤ logStep i := by
  unfold logStep
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp
  exact sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ i))

theorem logStep_sum (n : ℕ) : ∑ i ∈ range n, logStep i = log n := by
  simpa only [logStep,Nat.cast_zero,log_zero,sub_zero] using
    sum_range_sub (fun i => log (i:ℝ)) n

theorem logStep_lt {m : ℕ} (h : m ≤ N) :
    log m = ∑ i ∈ range N, if i < m then logStep i else 0 := by
  rw [← sum_filter,show (range N).filter (· < m) = range m by
    ext i;simp only [mem_filter,mem_range];omega,logStep_sum]

theorem log_suffix (f : ℕ → ℝ) (l N : ℕ) :
    (∑ m ∈ Ioc l N, log m * f m) =
    ∑ i ∈ range N, logStep i * ∑ m ∈ Ioc (max l i) N, f m := by
  calc
    _ = ∑ m ∈ Ioc l N, ∑ i ∈ range N, if i < m then logStep i * f m else 0 := by
      refine sum_congr rfl fun m hm => ?_
      rw [logStep_lt (mem_Ioc.mp hm).2,sum_mul]
      simp only [ite_mul,zero_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter,← mul_sum]
      congr 1
      refine congrArg (fun t : Finset ℕ => ∑ m ∈ t, f m) ?_
      ext m
      simp only [mem_filter,mem_Ioc,max_lt_iff]
      tauto

theorem free_log (h : Fejer.Ends L y z) (hr : 1 ≤ r)
    (hn : (N:ℝ)*r ≤ 2*exp (1.21*L)) (l : ℕ) :
    |∑ m ∈ Ioc l N, log m * inner y z r m| ≤ 200000000*L^3*freeCost L r := by
  have hl := h.large
  have hw := freeCost_one (by linarith : 0 ≤ L) (zero_lt_one.trans_le hr)
  have hh : log N ≤ 2*L := by
    rcases Nat.eq_zero_or_pos N with rfl|hp
    · simp only [Nat.cast_zero,log_zero];linarith
    simpa using log_le_log (by positivity) (free_length hl hr hn)
  rw [log_suffix]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range N, logStep i * (100000000*L^2*freeCost L r) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (logStep_pos i)]
      exact mul_le_mul_of_nonneg_left (free_inner h hr hn _) (logStep_pos _)
    _ ≤ _ := by
      rw [← sum_mul,logStep_sum]
      have hw' := zero_lt_one.trans_le hw
      exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

end PrimeGaps.Sharp
