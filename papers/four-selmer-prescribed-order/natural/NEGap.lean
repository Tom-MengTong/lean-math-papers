import NEWindow

/-! At the sparse height itself the natural-order theorem's window
does not meet the central range, for any fixed positive exponent. -/
open Filter Real Topology FourSelmer.Gaussian FourSelmer.Natural
noncomputable section
namespace FourSelmer.Smith

lemma small_triple {h : ℕ} (p : 160 ≤ (h:ℝ)) :
    triple (low h) ≤ 2 * log (log h) := by
  have t : 0 < (h:ℝ) := by linarith
  have e : 3 ≤ log h :=
    (show (3:ℝ) ≤ log (2^5) by rw [log_pow];norm_num;linarith [log_two_gt_d9]).trans
      (log_le_log (by norm_num) (by linarith))
  rw [low,triple,log_exp]
  have a := log_le_log (show 0 < 160*(h:ℝ)^2 by positivity)
    (show 160*(h:ℝ)^2 ≤ (h:ℝ)^3 by
      rw [show (h:ℝ)^3=(h:ℝ)*h^2 by ring]
      exact mul_le_mul_of_nonneg_right p (sq_nonneg _))
  rw [log_pow,Nat.cast_ofNat] at a
  have w : 1 < 160*(h:ℝ)^2 := by nlinarith
  have b := log_le_log (log_pos w) a
  rw [log_mul (by norm_num) (by linarith : log h ≠ 0)] at b
  linarith [log_le_log (by norm_num : 0 < (3:ℝ)) e]

theorem miss {A c : ℝ} (p : 0<c) (a : 0≤A) :
    ∀ᶠ h : ℕ in atTop, ∀ m, centralOrder A h m → ¬allowed c (low h) m := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [interior a,low_tends.eventually Change.deep,
    t.eventually (eventually_ge_atTop 160),
    ((tendsto_pow_atTop (by decide : (3:ℕ)≠0)).comp t).eventually
      (eventually_gt_atTop (32*delta c^4))] with h r s u v m e o
  have j : 32*delta c^4 < (h:ℝ)^3 := v
  have b := (fourth p (zero_le_one.trans s.three)).mp o
  have k := (pow_le_pow_left₀ (by positivity) (middle r e).1 4).trans b
  have t' : triple (low h) ≤ 2*(h:ℝ) := by
    refine (small_triple u).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (log_le_self (by linarith [r.log_ge] : 0 ≤ log h)).trans
      (log_le_self (Nat.cast_nonneg _))
  have x := k.trans (mul_le_mul_of_nonneg_left t' (by positivity))
  linarith only [x,mul_lt_mul_of_pos_right j r.hp]

#print axioms miss
end FourSelmer.Smith
