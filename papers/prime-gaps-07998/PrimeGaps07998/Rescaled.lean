import PrimeGaps07998.CoprimeShift

/-! The gain on the rescaled window is available for every common t,
including divisors as large as the whole shorter coordinate. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Ratios Real Finset

variable {L Y Z x : ℝ} {N Q t : ℕ} {W V : ℕ → ℂ}

theorem scaled_exp (L : ℝ) {t : ℕ} (ht : 0 < t) :
    exp (L - log t) = exp L/t := by rw [exp_sub,exp_log (by positivity)]

theorem Ends.divide (h : Ends L Y Z) (ht : 0 < t) (hs : 4 ≤ L - log t) :
    Ends (L - log t) (Y/t^2) (Z/t^2) := by
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  refine ⟨hs,?_,div_le_div_of_nonneg_right h.order (by positivity),?_,?_⟩
  · rw [scaled_exp L ht,div_pow,div_right_comm]
    exact div_le_div_of_nonneg_right h.low (by positivity)
  · rw [scaled_exp L ht,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.high (by positivity)
  · rw [scaled_exp L ht,← sub_div]
    exact div_le_div₀ (exp_pos _).le h.length (by positivity) (le_self_pow₀ ht1 (by decide))

theorem smaller_length (h : (N:ℝ) ≤ exp (x*L)) (hx : x ≤ 1) (ht : 0 < t) :
    ((N/t:ℕ):ℝ) ≤ exp (x*(L-log t)) := by
  have hlog := log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast ht)
  have hle : ((N/t:ℕ):ℝ)*t ≤ N := by exact_mod_cast Nat.div_mul_le_self N t
  calc
    _ ≤ exp (x*L)/t := (le_div_iff₀ (by positivity)).mpr (hle.trans h)
    _ ≤ _ := by
      rw [← scaled_exp _ ht,exp_le_exp]
      linarith [mul_le_of_le_one_left hlog hx]

theorem step_weight (h : ∀ r ∈ Icc 1 Q, ‖V r‖ ≤ 1) (ht : 0 < t) :
    ∀ r ∈ Icc 1 (Q/t), ‖stepWeight V t r‖ ≤ 1 := by
  intro r hr
  obtain ⟨hl,hu⟩ := mem_Icc.mp hr
  exact h _ (mem_Icc.mpr ⟨Nat.mul_pos hl ht,(Nat.le_div_iff_mul_le ht).mp hu⟩)

theorem divide_price (hl : 6 ≤ L) (ht : 0 < t) (ht' : (t:ℝ) ≤ exp (5/18*L)) :
    4 ≤ L-log t ∧
      (L-log t)^4*exp (0.9975*(L-log t)) ≤ L^4*exp (0.9982*L)*(t:ℝ)⁻¹ := by
  have ht0 : (0:ℝ) < t := by positivity
  have hlog := log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast ht)
  have htop : log t ≤ 5/18*L := by simpa using log_le_log ht0 ht'
  have hk : 4 ≤ L-log t := by linarith
  refine ⟨hk,?_⟩
  rw [mul_assoc,← div_eq_mul_inv,← scaled_exp _ ht]
  refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 4)
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  linarith

theorem step_bound (h : Ends L Y Z) (hl : 6 ≤ L) (hn : (N:ℝ) ≤ exp (17/18*L))
    (hq : (Q:ℝ) ≤ exp (5/18*L)) (hv : ∀ r ∈ Icc 1 Q, ‖V r‖ ≤ 1)
    (hw : ∀ n ∈ Icc 1 N, ‖W n‖ ≤ 1) (ht : t ∈ Icc 1 Q) :
    ‖mu t * rectangle (Y/t^2) (Z/t^2) (stepWeight W t) (stepWeight V t) (N/t) (Q/t)‖ ≤
      25*boundConstant*L^4*exp (0.9982*L)*(t:ℝ)⁻¹ := by
  have ht' : 0 < t := (mem_Icc.mp ht).1
  obtain ⟨hs,hcost⟩ := divide_price hl ht' ((Nat.cast_le.mpr (mem_Icc.mp ht).2).trans hq)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mu_le t)).trans ?_
  refine (outer_rectangle (h.divide ht' hs) (smaller_length hn (by norm_num) ht')
    (smaller_length hq (by norm_num) ht') (step_weight hv ht') (step_weight hw ht')).trans ?_
  have hb : 0 ≤ boundConstant := le_trans (by norm_num) constant_lower
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcost
    (by positivity : 0 ≤ 25*boundConstant)

theorem outer_coprime (h : Ends L Y Z) (hl : 6 ≤ L) (hn : (N:ℝ) ≤ exp (17/18*L))
    (hq : (Q:ℝ) ≤ exp (5/18*L)) (hv : ∀ r ∈ Icc 1 Q, ‖V r‖ ≤ 1)
    (hw : ∀ n ∈ Icc 1 N, ‖W n‖ ≤ 1) :
    ‖coprimeRect Y Z W V N Q‖ ≤ 25*boundConstant*L^5*exp (0.9982*L) := by
  rw [coprime_exact]
  have hb : 0 ≤ boundConstant := le_trans (by norm_num) constant_lower
  have HH : (harmonic Q:ℝ) ≤ L := by
    by_cases hQ : Q = 0
    · simp [hQ];linarith
    have hpl : log Q ≤ 5/18*L := by
      simpa using log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)) hq
    exact (harmonic_le_one_add_log Q).trans (by linarith)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at HH
  simp only [Rat.cast_inv,Rat.cast_natCast] at HH
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t ht => step_bound h hl hn hq hv hw ht)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left HH (by positivity)).trans_eq ?_
  ring

end PrimeGaps.Fejer
