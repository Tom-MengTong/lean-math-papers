import PrimeGaps07998.EdgeTuples

/-! The comparison with a frozen gate leaves both endpoints, all other coordinates and every amplitude at their genuine values. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {L c C y z : ℝ} {G : Finset ι} {A : Sets ι} {f : Weights ι} {N T : ℕ}

def frozen (A : Sets ι) (f : Weights ι) (N T : ℕ) (y z : ℝ) (v : Tuple ι → ℕ) :=
  ∑ x ∈ full A, wtAt univ f x * gate N T (v x) * combined y z (prodAt univ x)

theorem gate_difference {m n : ℕ} (hm : n ≤ m) (hr : (m:ℝ) ≤ n*(1+thin L))
    (N T : ℕ) (w a : ℝ) :
    |w*gate N T m*a-w*gate N T n*a| ≤
      (if m ∈ edge L N then |w| * |a| else 0) + (if m ∈ edge L T then |w| * |a| else 0) := by
  have ht : |w*gate N T m*a-w*gate N T n*a| ≤ |w| * |a| := by
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
    have hh : |gate N T m - gate N T n| ≤ 1 := by
      unfold gate;split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hh) (abs_nonneg _)
  by_cases he : gate N T m = gate N T n
  · rw [he,sub_self,abs_zero]
    split_ifs <;> positivity
  have hf := freeze_switch (k:=1) hm hr N T (by simpa using he)
  simp only [one_mul] at hf
  rcases hf with h|h
  · rw [ite_eq_left h]
    exact ht.trans (le_add_of_nonneg_right (by split <;> positivity))
  · rw [ite_eq_left h]
    exact ht.trans (le_add_of_nonneg_left (by split <;> positivity))

theorem freeze_price (h : Ample L c C) (e : Fejer.Ends L y z)
    (hN : Level L N) (hT : Level L T) (hd : Fintype.card ι ≤ 16)
    (ha : Positive A) (hf : Small L A f)
    (hq : ∀ x ∈ full A, (prodAt Gᶜ x:ℝ) ≤ p L 2)
    (v : Tuple ι → ℕ)
    (hv : ∀ x ∈ full A, v x ≤ prodAt G x ∧ (prodAt G x:ℝ) ≤ v x*(1+thin L)) :
    |total A G f N T y z - frozen A f N T y z v| ≤ B L^34 * goal L := by
  rw [total,frozen,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun x hx => gate_difference (hv x hx).1 (hv x hx).2 N T
    (wtAt univ f x) (combined y z (prodAt univ x))).trans ?_
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  refine (add_le_add (edge_charge h e hN hd ha hf hq) (edge_charge h e hT hd ha hf hq)).trans ?_
  have hp := gp L
  have hh := bp L
  have hb := mul_le_mul_of_nonneg_right (by linarith [h.big] : 52 ≤ B L)
    (by positivity : 0 ≤ B L^33 * goal L)
  linarith only [hb]

end PrimeGaps.HB
