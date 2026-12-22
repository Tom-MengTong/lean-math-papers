import Deletion
import Window

/-! The price of moving a fixed position. The estimates hold for
all intermediate lengths and for the very same pool of actual primes. -/
open Real Finset
namespace FourSelmer.Replace
noncomputable section
variable {Q : Finset ℕ} {h n : ℕ}

theorem loss_small (hn : n ≤ 2*h) : paperLoss h n ≤ exp (-2*(h:ℝ)) := by
  have hi : (n:ℝ) ≤ 2*h := by exact_mod_cast hn
  have hm : 2*(n:ℝ) ≤ exp (4*h : ℝ) := by linarith [add_one_le_exp (4*h:ℝ)]
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(n:ℝ)) hm 2
  calc
    _ = (2*(n:ℝ))^2 * exp (-10*(h:ℝ)) := by unfold paperLoss tolerance; ring
    _ ≤ exp (4*h:ℝ)^2 * exp (-10*(h:ℝ)) := by gcongr
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring

theorem model_step (n : ℕ) (N : ℝ) :
    N * model n N = 2^n * model (n+1) N := by
  rw [model_succ,show N / 2 = (1/2:ℝ)*N by ring,model_scale]
  calc
    _ = (2^n*(1/2)^n:ℝ) * (N * model n N) := by rw [← mul_pow]; norm_num
    _ = _ := by ring

private theorem change_scale {a b c d u v r t : ℝ}
    (ha : a ≤ exp u * b) (hd : d ≤ exp v * c)
    (hb : r * b = t * d) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    r * a ≤ exp (u+v) * (t * c) := by
  calc
    _ ≤ r * (exp u * b) := by gcongr
    _ = exp u * (t * d) := by rw [mul_left_comm,hb]
    _ ≤ exp u * (t * (exp v * c)) := by gcongr
    _ = _ := by rw [exp_add]; ring

theorem tuple_ratio (H : Statistics h Q) (hn : n+1 ≤ 2*h) :
    let u := 2 * exp (-2*(h:ℝ))
    let r := (Q.card:ℝ) * count n Q / (2^n * count (n+1) Q)
    exp (-u) ≤ r ∧ r ≤ exp u := by
  obtain ⟨h1,l1,r1⟩ := H.tuples n (by omega)
  obtain ⟨h2,l2,r2⟩ := H.tuples (n+1) hn
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at l1 l2
  have hu : paperLoss h n + paperLoss h (n+1) ≤ 2 * exp (-2*(h:ℝ)) := by
    linarith [loss_small (n := n) (h := h) (by omega),loss_small hn]
  have hr := change_scale r1 l2 (model_step n (Q.card:ℝ)) (by positivity) (by positivity)
  have hl := change_scale r2 l1 (model_step n (Q.card:ℝ)).symm (by positivity) (by positivity)
  dsimp only
  constructor
  · rw [le_div_iff₀ (by positivity),exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    rw [add_comm (paperLoss h (n+1)) (paperLoss h n)] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (by positivity))
  · rw [div_le_iff₀ (by positivity)]
    exact hr.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (by positivity))

theorem tuple_cost (H : Statistics h Q) (hn : n+1 ≤ 2*h) :
    (Q.card:ℝ) * count n Q ≤ exp 2 * (2^n * count (n+1) Q) := by
  have h2 := (H.tuples (n+1) hn).1
  have h0 : 2 * exp (-2*(h:ℝ)) ≤ 2 := by
    have hc := exp_le_one_iff.mpr (show -2*(h:ℝ) ≤ 0 by
      linarith [Nat.cast_nonneg (α:=ℝ) h])
    linarith
  exact (div_le_iff₀ (by positivity)).mp ((tuple_ratio H hn).2.trans (exp_le_exp.mpr h0))

#print axioms tuple_ratio
#print axioms tuple_cost
end
end FourSelmer.Replace
