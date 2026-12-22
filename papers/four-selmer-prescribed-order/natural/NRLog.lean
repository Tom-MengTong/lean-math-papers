import NQIntegers

/-! Control of the rate at moving local heights. -/
open Filter Real Topology FourSelmer.Natural
noncomputable section
namespace FourSelmer.Change

structure Deep (Y : ℝ) : Prop where
  base : 1 < Y
  two : 4 ≤ log (log Y)
  three : 1 ≤ triple Y

theorem deep : ∀ᶠ Y : ℝ in atTop, Deep Y := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 4),
    triple_grows.eventually (eventually_ge_atTop 1)] with Y a b c
  exact ⟨a,b,c⟩

variable {Y H c : ℝ}

lemma log_compare (y : Deep Y) (h : Deep H) (b : H ≤ Y^4) :
    triple H ≤ 2 * triple Y := by
  have t := log_le_log (zero_lt_one.trans h.base) b
  rw [log_pow,Nat.cast_ofNat] at t
  have a := log_le_log (log_pos h.base) t
  rw [log_mul (by norm_num) (log_pos y.base).ne'] at a
  have u : log (log H) ≤ 2*log (log Y) := by
    linarith only [a,y.two,log_le_self (by norm_num : (0:ℝ)≤4)]
  have v := log_le_log (by linarith [h.two] : 0 < log (log H)) u
  rw [log_mul (by norm_num) (by linarith [y.two] : log (log Y) ≠ 0)] at v
  change triple H ≤ log 2 + triple Y at v
  linarith only [v,y.three,log_two_lt_d9]

theorem speed_compare (hc : 0 < c) (y : Deep Y) (h : Deep H) (b : H ≤ Y^4) :
    speed c Y ≤ speed (c/2) H := by
  have t : √(triple H) ≤ 2*√(triple Y) := by
    refine sqrt_le_iff.2 ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by linarith [y.three])]
    linarith only [y.three,log_compare y h b]
  rw [speed,speed,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left t hc.le]

lemma exp_budget (_hc : 0 < c) (h : Deep H) (b : (4*c)^2 ≤ log H) :
    c * √(triple H) ≤ log H/4 := by
  have a : triple H ≤ log H :=
    (log_le_self (by linarith [h.two] : 0 ≤ log (log H))).trans
      (log_le_self (log_pos h.base).le)
  have l : 4*c ≤ √(log H) := le_sqrt_of_sq_le b
  have u := mul_le_mul l (sqrt_le_sqrt a) (sqrt_nonneg _) (sqrt_nonneg _)
  rw [mul_self_sqrt (log_pos h.base).le] at u
  linarith only [u]

structure Budget (c H : ℝ) : Prop extends Deep H where
  root : √H ≤ H*speed c H
  fourth : 1 / √(√H) ≤ speed c H

theorem budget (hc : 0 < c) : ∀ᶠ H in atTop, Budget c H := by
  filter_upwards [deep,tendsto_log_atTop.eventually (eventually_ge_atTop ((4*c)^2))]
    with H h b
  have p := zero_lt_one.trans h.base
  have r := exp_budget hc h b
  refine ⟨h,?_,?_⟩
  · apply (log_le_log_iff (sqrt_pos.2 p) (mul_pos p (speed_positive _ _))).mp
    rw [log_sqrt p.le,log_mul p.ne' (speed_positive _ _).ne',speed,log_exp]
    linarith [log_pos h.base]
  apply (log_le_log_iff (by positivity : 0 < 1 / √(√H)) (speed_positive _ _)).mp
  rw [log_div one_ne_zero (by positivity),log_one,log_sqrt (by positivity),log_sqrt p.le,
    speed,log_exp]
  linarith

#print axioms speed_compare
#print axioms budget
end FourSelmer.Change
