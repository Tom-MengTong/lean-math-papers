import NSScale

/-! The transition to a growing, prescribed order. The input here is
explicitly an error for events of the first two ranks. -/
open Filter Topology Real
noncomputable section
namespace FourSelmer.Natural

variable {H c C : ℝ} {P : ℕ → Measure} {m : ℕ}

def Approx (P : ℕ → Measure) (C c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, Close (P N) (C * speed c N)

lemma scale_relative (hc : 0 < c) (hC : 0 ≤ C) (ht : 0 ≤ triple H)
    (hm : allowed c H m) :
    512 * (2:ℝ)^(m*(m-1)+m^2) * (C*speed c H) ≤ 512*C*speed (c/2) H := by
  have e := mul_le_mul_of_nonneg_left (square_loss hc ht hm) hC
  linarith only [e]

lemma scale_risk (hc : 0 < c) (hC : 0 ≤ C) (ht : 0 ≤ triple H)
    (hm : allowed c H m) :
    risk m (C*speed c H) ≤ C*speed (c/2) H := by
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_add_right (m*(m-1)) (m^2))) (speed_positive c H).le
  rw [risk,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (v.trans (square_loss hc ht hm)) hC

theorem growing (hc : 0 < c) (hC : 0 ≤ C) (H : Approx P C c) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, allowed c N m →
      OrderLaw (P N) m (C*speed c N) ∧
      |conditional (P N) m {m} / predict m {m}-1| ≤ 512*C*speed (c/2) N := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [H,t.eventually (safe hc hC),
    (triple_grows.comp t).eventually (eventually_ge_atTop 0)] with n w f z m hm
  exact ⟨order_law w (f _ hm),(relative w (f _ hm)).trans (scale_relative hc hC z hm)⟩

theorem endpoint_limit (hc : 0 < c) (hC : 0 ≤ C) (H : Approx P C c) {m : ℕ → ℕ}
    (g : ∀ᶠ N : ℕ in atTop, allowed c N (m N)) :
    Tendsto (fun N => conditional (P N) (m N) {m N} / predict (m N) {m N}) atTop (𝓝 1) := by
  have h := ((speed_zero (half_pos hc)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (512*C)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => 1-512*C*speed (c/2) n) _ _ from by
      simpa only [sub_zero,Function.comp_apply] using (tendsto_const_nhds (x:=(1:ℝ))).sub h)
    (show Tendsto (fun n : ℕ => 1+512*C*speed (c/2) n) _ _ from by
      simpa only [add_zero,Function.comp_apply] using (tendsto_const_nhds (x:=(1:ℝ))).add h)
  · filter_upwards [growing hc hC H,g] with n w t
    linarith only [(abs_le.mp (w _ t).2).1]
  · filter_upwards [growing hc hC H,g] with n w t
    linarith only [(abs_le.mp (w _ t).2).2]

#print axioms growing
#print axioms endpoint_limit
end FourSelmer.Natural
