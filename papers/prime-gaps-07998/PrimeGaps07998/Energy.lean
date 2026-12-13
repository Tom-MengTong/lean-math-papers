import PrimeGaps07998.UnitCore

/-! The cost is genuinely bounded from below. This rules out a default
real-valued limsup when passing through the fixed-grid upper bounds. -/
noncomputable section
open Finset
open scoped ArithmeticFunction
namespace PrimeGaps

def rowSum (N d : ℕ) (L : ℝ) : ℝ :=
  density (Icc 1 (N / d)) L + scale L d

theorem source_by_rows (N : ℕ) (L : ℝ) (f g : Column) :
    sourceDiag N L f g =
      ∑ d ∈ Icc 1 N, density (Icc 1 (N / d)) L * (f d * g d / d) := by
  let A := fun n q : ℕ => Λ q / L * f (n / q) * g (n / q) / (n : ℝ)
  have hd : ∀ n ∈ Icc 1 N, n.divisors = (Icc 1 N).filter (· ∣ n) := by
    intro n hn
    ext q
    rw [mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h,
      (Nat.divisor_le h).trans (mem_Icc.mp hn).2⟩,Nat.dvd_of_mem_divisors h⟩,
      fun h => Nat.mem_divisors.mpr ⟨h.2,Nat.ne_of_gt (mem_Icc.mp hn).1⟩⟩
  have hm : ∀ p ∈ Icc 1 N, (Icc 1 N).filter (fun k => k * p ≤ N) = Icc 1 (N / p) := by
    intro p hp
    ext q
    simp only [mem_filter, mem_Icc, ← Nat.le_div_iff_mul_le (mem_Icc.mp hp).1]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,h.2⟩⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ q ∈ Icc 1 N, if q ∣ n then A n q else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter, ← hd n hn]
    _ = ∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
        if q * d ≤ N then Λ q / q / L * (f d * g d / d) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      have hp := (mem_Icc.mp hq).1
      rw [← sum_filter, sum_multiples hp]
      simp only [sum_filter, A, Nat.mul_div_cancel _ hp, Nat.cast_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [Nat.mul_comm q d]
      split_ifs <;> ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, hm d hd, density, sum_mul]

theorem row_bounds {N d : ℕ} {L : ℝ} (hL : 0 < L) (hd : d ∈ Icc 1 N) :
    rowSum N d L ≤ scale L N + 7 / L := by
  obtain ⟨hd,hN⟩ := mem_Icc.mp hd
  have ha : 1 ≤ N / d := Nat.div_pos hN hd
  have hb := (mangoldtSum_bounds ha).2
  have hc : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (0 : ℝ) < N := by exact_mod_cast hd.trans hN
  have hq := Real.log_le_log (by exact_mod_cast ha : (0 : ℝ) < ↑(N / d : ℕ))
    Nat.cast_div_le
  rw [Real.log_div hN'.ne' hc.ne'] at hq
  rw [rowSum, density, ← sum_div, scale, scale, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hL.le
  unfold mangoldtSum at hb
  linarith only [hb,hq]

theorem cost_coercive {L : ℝ} (hL : 0 < L) (N : ℕ) (f : Column) :
    edge N L f f + (1 - scale L N - 7 / L) * harm N f f ≤ cost N L f f := by
  rw [edge_identity, source_by_rows, add_sub_assoc, add_sub_assoc]
  apply add_le_add_right
  rw [harm, targetDiag, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  have hr := row_bounds hL hd
  unfold rowSum at hr
  unfold scale at hr ⊢
  have hh := mul_le_mul_of_nonneg_right hr
    (div_nonneg (mul_self_nonneg (f d)) (Nat.cast_nonneg d : (0 : ℝ) ≤ d))
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem cost_nonneg {L : ℝ} (hL : 10 ^ 9 ≤ L) (f : Column) :
    0 ≤ cost (cutoff L β) L f f := by
  have h : 0 < L := by linarith
  apply le_trans _ (cost_coercive h _ f)
  have hf : scale L (cutoff L β) ≤ β :=
    (le_cutoff h (cutoff_pos h.le (by norm_num [β] : 0 ≤ β))).mp le_rfl
  have hε : 7 / L ≤ 7 / (10 ^ 9) := by gcongr
  refine add_nonneg ?_ (mul_nonneg (by unfold β at *; linarith) ?_)
  · refine sum_nonneg fun n _ => sum_nonneg fun q _ => ?_
    rw [mul_assoc]
    exact div_nonneg (mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg h.le)
      (mul_self_nonneg _)) (Nat.cast_nonneg _)
  · exact sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)

end PrimeGaps
