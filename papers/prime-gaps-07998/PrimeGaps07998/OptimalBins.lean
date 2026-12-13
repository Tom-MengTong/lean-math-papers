import PrimeGaps07998.PairedBlock

/-! Width optimization with U = M^(τ/4).  The gain from the path
between the endpoints is essential when F is small. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Real

def width (F A U : ℝ) := min 1 (U^4*A/F)

variable {F A U M K R : ℝ}

theorem width_pos (hf : 0 < F) (ha : 0 < A) (hu : 1 ≤ U) :
    0 < width F A U := lt_min zero_lt_one (by positivity)

theorem loss_pos (hf : 0 < F) (hm : 0 < M) : 0 < loss F M :=
  lt_min zero_lt_one (by positivity)

theorem eq_width (hf : 0 < F) (A U : ℝ) :
    F * width F A U = min F (U^4*A) := by
  unfold width
  rw [mul_comm,min_mul_of_nonneg _ _ hf.le,one_mul,div_mul_cancel₀ _ hf.ne']

theorem loss_sq (hf : 0 < F) (hm : 0 < M) :
    loss F M ^ 2 ≤ 1 ∧ loss F M ^ 2 ≤ F/M := by
  have h1 : loss F M ≤ 1 := min_le_left _ _
  have he : loss F M ^ 2 ≤ loss F M := pow_le_of_le_one (loss_pos hf hm).le h1 (by decide)
  exact ⟨he.trans h1,he.trans (min_le_right _ _)⟩

theorem diagonal_price (hf : 0 < F) (hm : 0 < M) (ha : 0 < A) (hu : 1 ≤ U) :
    loss F M ^ 2 * (M^2*A/(F*width F A U)) ≤ M^2/U^4 + M*A := by
  rw [eq_width hf]
  rcases le_total F (U^4*A) with he|he
  · rw [min_eq_left he]
    refine le_trans (mul_le_mul_of_nonneg_right (loss_sq hf hm).2 (by positivity))
      (le_add_of_nonneg_of_le (by positivity) ?_)
    exact le_of_eq (by field_simp)
  · rw [min_eq_right he]
    refine le_trans (mul_le_mul_of_nonneg_right (loss_sq hf hm).1 (by positivity))
      (le_add_of_le_of_nonneg ?_ (by positivity))
    exact le_of_eq (by field_simp)

theorem small_width (hf : 0 < F) (hm : 0 < M) (ha : 0 < A) (hu : 1 ≤ U)
    (ha' : A ≤ M) :
    loss F M ^ 2 * √A ≤ √(F*width F A U) := by
  have hp := loss_pos hf hm
  have hl : loss F M ^ 2 ≤ loss F M :=
    pow_le_of_le_one hp.le (min_le_left _ _) (by decide)
  refine (mul_le_mul_of_nonneg_right hl (sqrt_nonneg _)).trans ?_
  rw [eq_width hf]
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt ha.le]
  apply le_min
  · exact (mul_le_mul (loss_sq hf hm).2 ha' ha.le (by positivity)).trans_eq (div_mul_cancel₀ _ hm.ne')
  · exact mul_le_mul_of_nonneg_right ((loss_sq hf hm).1.trans (one_le_pow₀ hu)) ha.le

theorem off_price (hf : 0 < F) (hm : 0 < M) (ha : 0 < A) (hu : 1 ≤ U)
    (ha' : A ≤ M) :
    loss F M ^ 2 * (√(F*width F A U)/A + 1/√(F*width F A U)) ≤ 2*U^2/√A := by
  have hw := width_pos hf ha hu
  have h1 : √(F*width F A U) ≤ U^2*√A := by
    rw [eq_width hf,sqrt_le_left (by positivity),mul_pow,sq_sqrt ha.le,← pow_mul]
    exact min_le_right _ _
  have h2 := small_width hf hm ha hu ha'
  have he : loss F M ^ 2 * (√(F*width F A U)/A) ≤ U^2/√A := by
    refine (mul_le_mul (loss_sq hf hm).1 (div_le_div_of_nonneg_right h1 ha.le)
      (by positivity) zero_le_one).trans_eq ?_
    field_simp
    rw [sq_sqrt ha.le]
  have he' : loss F M ^ 2 * (1/√(F*width F A U)) ≤ U^2/√A := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    exact h2.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu))
  rw [mul_add]
  exact (add_le_add he he').trans_eq (by ring)

def optimized (K R A U M : ℝ) :=
  (M^2/U^4 + M*A)*(1+log (2*K)) + 2*U^2*R^2*A*√A

theorem optimized_bound (hk : 1 ≤ K) (hr : 0 < R) (ha : 0 < A)
    (ha' : A ≤ M) (hu : 1 ≤ U) :
    let F := scale M K R A
    loss F M ^ 2 * square K R A F (width F A U) ≤ optimized K R A U M := by
  let F := scale M K R A
  have hm := ha.trans_le ha'
  have hf := scale_pos hm (zero_lt_one.trans_le hk) hr ha
  have hlog : 0 ≤ 1+log (2*K) := add_nonneg zero_le_one (log_nonneg (by linarith))
  have he : A^2*R/(K*width F A U) = M^2*A/(F*width F A U) := by
    have hw : 0 < width F A U := width_pos hf ha hu
    have h0 : F = K*M^2/(A*R) := rfl
    rw [show F*width F A U = K*M^2/(A*R)*width F A U by rw [h0]]
    field_simp
  dsimp only
  rw [square,optimized,mul_add,he,← mul_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_right (diagonal_price hf hm ha hu) hlog)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (off_price hf hm ha hu ha') (sq_nonneg (A*R))).trans_eq ?_
  field_simp
  rw [sq_sqrt ha.le]

end PrimeGaps.Ratios
