import PrimeGaps07998.Words

/-! The three actual word letters. The Möbius letter uses its internal cutoff, and the logarithm remains unaltered. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Truncated
open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {L c C t y z : ℝ} {T m n : ℕ} {a b : AF}

theorem log_letter (hL : 2*L ≤ HB.B L) (ht : (T:ℝ) ≤ p L 2) :
    Single L T ArithmeticFunction.log := by
  refine ⟨Icc 1 T,fun n => log n,⟨fun _ hn => (mem_Icc.mp hn).1,
    fun _ hn => (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans ht,?_,
    fun _ _ _ => ⟨cc_Icc _ _,.inr rfl⟩⟩,fun g => ?_⟩
  · intro n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    rw [abs_of_nonneg (log_nonneg hn')]
    have hn'' : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
    exact (log_le_log hn'' ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans ht)).trans
      ((plog ..).trans_le hL)
  · simp only [ArithmeticFunction.log_apply]

theorem zeta_letter (h : Ample L c C) (ht : (T:ℝ) ≤ p L 2) :
    Single L T (ArithmeticFunction.zeta : AF) := by
  refine ⟨Icc 1 T,fun _ => 1,⟨fun _ hn => (mem_Icc.mp hn).1,
    fun _ hn => (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans ht,
    fun _ _ => (abs_one (α:=ℝ)).trans_le h.one,
    fun _ _ _ => ⟨cc_Icc _ _,.inl rfl⟩⟩,fun g => ?_⟩
  refine sum_congr rfl fun n hn => ?_
  rw [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne
    (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1),Nat.cast_one]

theorem mu_letter (h : Ample L c C) (T : ℕ) :
    Single L T (Truncated.A (cutoff L (1/5))) := by
  let K := cutoff L (1/5)
  let S := (Icc 1 T).filter fun n => n ≤ K
  have hs (n) (hn : n ∈ S) : (n:ℝ) ≤ p L (1/5) :=
    (Nat.cast_le.mpr (mem_filter.mp hn).2).trans (Nat.floor_le (pos _ _).le)
  refine ⟨S,fun n => (μ n : ℝ),⟨fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1,
    fun n hn => (hs n hn).trans (pmono h.lp.le (by norm_num)),?_,?_⟩,fun g => ?_⟩
  · intro n _
    exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)) h.one
  · intro n hn he
    exact False.elim (he.not_ge ((hs n hn).trans (pmono h.lp.le (by norm_num))))
  · simp only [Truncated.A_apply,S,K,sum_filter,ite_mul,zero_mul]

theorem top_plain (be : Regime L y z (exp (t*L))) :
    (top L t y : ℝ) ≤ 2*p L 1.2 := by
  have ht : 4/5 ≤ t := exponent_le be.pos be.dlow
  exact (top_le be).trans (mul_le_mul_of_nonneg_left
    (pmono be.pos.le (by linarith)) (by norm_num))

theorem top_bound (h : Ample L c C) (be : Regime L y z (exp (t*L))) :
    (top L t y : ℝ) ≤ p L 2 := (top_plain be).trans (h.shift
      (by norm_num [δ,ρ,Grouping.α]))

end PrimeGaps.HB
