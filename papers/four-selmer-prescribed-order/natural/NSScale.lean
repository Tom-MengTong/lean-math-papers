import NSCondition

/-! A choice of the growing window for the second theorem of Section 10. -/
open Filter Topology Real
noncomputable section
namespace FourSelmer.Natural

def triple (H : ℝ) := log (log (log H))
def speed (c H : ℝ) := exp (-(c * √(triple H)))
def delta (c : ℝ) := √(c/8)
def allowed (c H : ℝ) (m : ℕ) := (m:ℝ) ≤ delta c * triple H ^ (1/4:ℝ)

variable {H c C : ℝ} {m : ℕ}

lemma triple_grows : Tendsto triple atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)

lemma speed_zero (hc : 0 < c) : Tendsto (speed c) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hc (tendsto_sqrt_atTop.comp triple_grows))

lemma speed_positive (c H : ℝ) : 0 < speed c H := exp_pos _

lemma delta_window (hc : 0 < c) : 0 < delta c ∧ delta c ^ 2 * log 2 < c/4 := by
  unfold delta
  rw [sq_sqrt (by positivity)]
  refine ⟨by positivity,?_⟩
  nlinarith [Real.log_two_lt_d9]

lemma exponent_cost (hc : 0 < c) (ht : 0 ≤ triple H) (hm : allowed c H m) :
    ((m*(m-1)+m^2:ℕ):ℝ)*log 2 ≤ c/2*√(triple H) := by
  have a := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
  rw [mul_pow,delta,sq_sqrt (by positivity),←rpow_mul_natCast ht,
    show (1/4:ℝ)*↑(2:ℕ) = 1/2 by norm_num,←sqrt_eq_rpow] at a
  have z : ((m*(m-1)+m^2:ℕ):ℝ) ≤ (m:ℝ)^2 + (m:ℝ)^2 := by
    have b : m*(m-1) ≤ m^2 := by rw [sq];exact Nat.mul_le_mul_left m (Nat.sub_le _ _)
    exact_mod_cast Nat.add_le_add b (le_refl (m^2))
  refine le_trans (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (m*(m-1)+m^2))
    (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])) ?_
  linarith [mul_nonneg hc.le (sqrt_nonneg (triple H))]

lemma square_loss (hc : 0 < c) (ht : 0 ≤ triple H) (hm : allowed c H m) :
    (2:ℝ)^(m*(m-1)+m^2)*speed c H ≤ speed (c/2) H := by
  let n := m*(m-1)+m^2
  have p : (2:ℝ)^n = exp (n * log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  unfold speed
  rw [p,←exp_add,exp_le_exp]
  linarith only [exponent_cost hc ht hm]

lemma safe (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℕ, allowed c H m →
      risk m (C * speed c H) ≤ ((2:ℝ)⁻¹)^(m^2)/1024 := by
  have l := (speed_zero (half_pos hc)).const_mul C
  rw [mul_zero] at l
  filter_upwards [l.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/1024)),
    triple_grows.eventually (eventually_ge_atTop 0)] with H u h m hm
  have a := (mul_le_mul_of_nonneg_left (square_loss hc h hm) hC).trans u
  rw [inv_pow,inv_eq_one_div,div_right_comm,le_div_iff₀ (by positivity)]
  unfold risk
  rw [pow_add] at a
  linarith only [a]

#print axioms speed_zero
#print axioms safe
end FourSelmer.Natural
