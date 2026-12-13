import PrimeGaps07998.ShellWeight

/-! Changing variables k = q l in the original column. The supplementary l is summed with its actual mass, including the term at one. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction.Moebius
variable {L c C y z : ℝ} {r s a b q n m l : ℕ}

open scoped Classical

def screen (L : ℝ) (l : ℕ) := if light L l then mass L l else 0
def valid (L : ℝ) (l : ℕ) :=
  (Icc 1 (ceiling L)).filter fun q => Clean L l q ∧ q*l ∈ Ioc (ground L) (ceiling L)

theorem divisor_index {K : Finset ℕ} {Q : ℕ} (hk : K ⊆ Icc 1 Q) (hq : 0 < q) (f : ℕ → ℝ) :
    (∑ k ∈ K with q ∈ k.divisors, f k) =
      ∑ l ∈ Icc 1 Q with q*l ∈ K, f (q*l) := by
  have hd (k) (h : k ∈ K.filter (fun k => q ∈ k.divisors)) : q*(k/q) = k :=
    Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_filter.mp h).2).1
  refine sum_bij' (fun k _ => k/q) (fun l _ => q*l) ?_ ?_ hd
    (fun _ _ => Nat.mul_div_cancel_left _ hq) (fun k h => congrArg f (hd k h).symm)
  · intro k h
    obtain ⟨hi,hj⟩ := mem_Icc.mp (hk (mem_filter.mp h).1)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.divisor_le (mem_filter.mp h).2) hq,
      (Nat.div_le_self k q).trans hj⟩,by rw [hd k h];exact (mem_filter.mp h).1⟩
  intro l h
  exact mem_filter.mpr ⟨(mem_filter.mp h).2,Nat.mem_divisors.mpr
    ⟨dvd_mul_right _ _,(Nat.mul_pos hq (mem_Icc.mp (mem_filter.mp h).1).1).ne'⟩⟩

theorem lam_shell (hl : 0 < L) (hq : 0 < q) :
    lam L (shellSet (ceiling L) L) q = ∑ l ∈ Icc 1 (ceiling L), screen L l *
      (if Clean L l q ∧ q*l ∈ Ioc (ground L) (ceiling L) then tagWeight L q else 0) := by
  have hk : shellSet (ceiling L) L ⊆ Icc 1 (ceiling L) := filter_subset ..
  rw [lam,coeff,← sum_filter,divisor_index hk hq,sum_filter]
  refine sum_congr rfl fun l ho => ?_
  simp only [mul_one]
  exact pick_weight hl hq (mem_Icc.mp ho).1

theorem unit_shell (hl : 0 < L) (y z : ℝ) :
    unitSum L β y z (shellSet (ceiling L) L) =
      ∑ l ∈ Icc 1 (ceiling L), screen L l *
        ∑ q ∈ valid L l, tagWeight L q * entry (cutoff L β) (top L β y) y z q := by
  have hc : Covers (shellSet (ceiling L) L) (Icc 1 (ceiling L)) :=
    fun _ hk => covers_Icc _ _ (mem_filter.mp hk).1
  have hg : Tag L β (shellSet (ceiling L) L) := .shell
  rw [unitSum,restrict_lam L (hg.covers hl.le) hc]
  conv_rhs => simp only [valid,sum_filter,mul_sum];rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [lam_shell hl (mem_Icc.mp hq).1,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [entry,ite_mul,zero_mul,mul_assoc]

theorem screen_nn (hl : 0 ≤ L) (l : ℕ) : 0 ≤ screen L l := by
  unfold screen;split
  · exact mass_nonneg hl _
  · exact le_rfl

theorem screen_charge (hl : 100 ≤ L) : (∑ l ∈ Icc 1 (ceiling L), screen L l) ≤ 2 := by
  refine (sum_le_sum (g:=mass L) fun l _ => ?_).trans
    (mass_total_le_two hl (Pair.cutoff_log (by linarith) (by norm_num [H]) (by norm_num [H])))
  unfold screen;split
  · exact le_rfl
  exact mass_nonneg (by linarith) _

end PrimeGaps.HB
