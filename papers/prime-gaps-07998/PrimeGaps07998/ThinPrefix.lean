import PrimeGaps07998.ProductColumn

/-! Simultaneous treatment of the entire logarithmic term and of Bv ≤ N,
with the original Möbius coefficient on the q coordinate. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Real Finset

variable {L y z D t : ℝ} {ν : Column} {K : Finset ℕ}

def leftWeight (N : ℕ) (y : ℝ) (ν : Column) (n : ℕ) :=
  packed N ν n - ν n * log (y/n)
def rightWeight (l : Column) (q : ℕ) := l q * log q

def tailSum (L t y z : ℝ) (K : Finset ℕ) (ν : Column) :=
  upperBody (cutoff L β) (cutoff L H) ⌊y/exp (t*L)⌋₊ y z ν (lam L K)

theorem prefix_exact {N Q : ℕ} (hy : 0 < y) (z : ℝ) (ν l : Column) :
    weight N Q (packed N ν) l (kernel y z) - initial N Q y z ν l =
    weight N Q (leftWeight N y ν) l (kernel y z) +
      weight N Q ν (rightWeight l) (kernel y z) := by
  unfold initial weight
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun n hn => ?_)
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun q hq => ?_)
  have hn' : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  have hq' : (0:ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
  simp only [leftWeight,rightWeight]
  rw [← div_div,log_div (by positivity) hq'.ne']
  ring

theorem strip_exact (h : Regime L y z (exp (t*L))) (K : Finset ℕ) (ν : Column) :
    errSum L t y z K ν - tailSum L t y z K ν =
    shortForm L y z (leftWeight (cutoff L β) y ν) (lam L K) +
      shortForm L y z ν (rightWeight (lam L K)) := by
  have hn : cutoff L β ≤ ⌊y/exp (t*L)⌋₊ :=
    Nat.le_floor (h.n_le.trans ((le_div_iff₀ h.d_pos).mpr h.thin))
  rw [errSum,pack_error h,split_body hn,tailSum,shortForm,shortForm,
    sub_right_comm,add_sub_cancel_right,prefix_exact h.y_pos]

theorem index_log {c : ℝ} {n : ℕ} (hl : 0 ≤ L) (hc : c ≤ 1)
    (hn : n ∈ Icc 1 (cutoff L c)) : 0 ≤ log n ∧ log n ≤ L := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have hh := (Nat.le_floor_iff (exp_pos _).le).mp (mem_Icc.mp hn).2
  refine ⟨log_nonneg hp,?_⟩
  rw [← log_exp L]
  exact log_le_log (zero_lt_one.trans_le hp) (hh.trans
    (exp_le_exp.mpr (mul_le_of_le_one_left hl hc)))

theorem left_small (h : Regime L y z D) (hv : Atom L ν ∨ ν = unitCol) :
    ∀ n ∈ Icc 1 (cutoff L β), |leftWeight (cutoff L β) y ν n| ≤ columnLimit L*(4*L) := by
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have hlow : 1 ≤ y/n := by
    refine (h.y_lower hn).trans (div_le_div_of_nonneg_left h.y_pos.le
      (zero_lt_one.trans_le hn') (le_mul_of_one_le_right (by positivity) h.d_one))
  have hu : y ≤ exp (3*L) := by
    have hl : 2 ≤ exp L := by linarith [Real.add_one_le_exp L,h.large]
    refine h.ord.trans (h.high.trans ?_)
    rw [show 3*L=L+(L+L) by ring,exp_add,exp_add,sq]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have hlog : log (y/n) ≤ 3*L := by
    have he := log_le_log (zero_lt_one.trans_le hlow)
      ((div_le_self h.y_pos.le hn').trans hu)
    simpa only [log_exp] using he
  rw [leftWeight]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (log_nonneg hlow)]
  have hp := (column_pos L).le
  refine (add_le_add ((packed_bound h.large hv (mem_Icc.mp hn).1).trans
    (mul_le_mul_of_nonneg_left (index_log h.pos.le (by norm_num [β]) hn).2 hp))
    (mul_le_mul (atom_small h.large hv hn) hlog (log_nonneg hlow) hp)).trans_eq ?_
  ring

theorem right_small (hl : 100 ≤ L) (ht : Tag L t K) :
    ∀ q ∈ Icc 1 (cutoff L H), |rightWeight (lam L K) q| ≤ 2*L := by
  intro q hq
  obtain ⟨h0,h1⟩ := index_log (by linarith) (by norm_num [H]) hq
  rw [rightWeight,abs_mul,abs_of_nonneg h0]
  exact mul_le_mul (lam_limit hl ht q) h1 h0 (by norm_num)

end PrimeGaps.Sharp
