import RZOne

/-! A moment estimate on the ambient integer interval. No primality
condition on the varying integer is needed. -/
open Finset Real FourSelmer.Diag
open scoped Classical
noncomputable section
namespace FourSelmer.Diag.Window

def DenseMask (S : Finset ℕ) (E : Mask) : Prop :=
  ∀ q ∈ S, q.Prime ∧ Balanced E q

variable {S : Finset ℕ} {E : Mask}

lemma all_residues (z : ℝ) (h : DenseMask S E) :
    ∑ i ∈ range (modulus S), ∏ q ∈ S, weight E z q i ≤
      (((S.card:ℝ)+1) * exp (S.card*z^2/2)) * modulus S := by
  have p := fun q hq => (h q hq).1
  rw [complete _ p]
  refine (prod_le_prod₀ (s:=S) (f:=fun q => ∑ i ∈ range q, weight E z q i)
    (g:=fun q : ℕ => ((q:ℝ)+1)*exp (z^2/2))
    (fun q _ => sum_nonneg (fun i _ => (exp_pos (z*sign E q i)).le)) ?_).trans ?_
  · intro q hq
    let _ : NeZero q := ⟨(h q hq).1.ne_zero⟩
    exact at_one E z (h q hq).2
  rw [prod_mul_distrib,prod_const,←exp_nat_mul,←mul_div_assoc]
  apply (mul_le_mul_of_nonneg_right (overhead S fun q e => (p q e).pos)
    (exp_pos _).le).trans_eq
  ring

def side (S : Finset ℕ) (E : Mask) (i : ℕ) := S.filter (fun q => E q i)
def score (S : Finset ℕ) (E : Mask) (i : ℕ) : ℝ :=
  2*((side S E i).card:ℝ)-S.card

lemma factor (S : Finset ℕ) (E : Mask) (i : ℕ) (z : ℝ) :
    exp (z*score S E i) = ∏ q ∈ S, weight E z q i := by
  have k : score S E i = ∑ q ∈ S, sign E q i := by
    have g (q : ℕ) : sign E q i = (if E q i then (2:ℝ) else 0)-1 := by
      rw [sign]
      split <;> norm_num
    simp_rw [g]
    rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      score,side,mul_one,mul_comm]
  simp only [k,mul_sum,Real.exp_sum,weight]

lemma on_range (Y : ℕ) (z : ℝ) (h : DenseMask S E) :
    ∑ i ∈ range Y, exp (z*score S E i) ≤
      (((S.card:ℝ)+1) * exp (S.card*z^2/2))* (Y + (modulus S:ℝ)) := by
  simp_rw [factor S E]
  let d := modulus S
  have hd : 0 < d := prod_pos fun q hq => (h q hq).1.pos
  have t : Y ≤ (Y/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)|>.le
  have l : (Y/d+1)*d ≤ Y+d := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine (sum_le_sum_of_subset_of_nonneg (range_mono t)
    (fun _ _ _ => prod_nonneg (fun _ _ => (exp_pos _).le))).trans ?_
  rw [periods (periodic (weight E z) S)]
  refine (mul_le_mul_of_nonneg_left (all_residues z h) (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by positivity)

#print axioms on_range
end FourSelmer.Diag.Window
