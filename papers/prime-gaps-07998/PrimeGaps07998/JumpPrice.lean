import PrimeGaps07998.JumpSum

/-! The cutoff can be chosen after bounding the entire dyadic interval.
No Diophantine hypothesis at either endpoint is used. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Real

variable {P X W M : ℝ} {J : ℕ}

theorem cost_upper (hp : 0 < P) (hj : 0 < J) :
    cost J P X ≤
      512*(1+log J)*(8*(P/J) + 960*(√J*√(|X|/P)) + 480*(P/√(|X|/P))) := by
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hj0 : (0:ℝ) < J := zero_lt_one.trans_le hj'
  have hh : 0 ≤ log J := log_nonneg hj'
  have hs : √(J:ℝ) ≤ J := sqrt_le_left hj0.le |>.mpr (le_self_pow₀ hj' (by decide))
  let z := √(|X|/P)
  have h0 : 0 ≤ z := sqrt_nonneg _
  calc
    _ ≤ 512/J * ((4*P + (4*P + 2*(480*J*√J*z + 120*P/z*(2*J))))*(1+log J)) := by
      rw [add_mul (4*P)]
      unfold cost jumpPrice
      refine mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_right (by positivity) (by linarith)) ?_) (by positivity)
      refine mul_le_mul_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num))
            (by positivity)) _) (by norm_num)) _) (by positivity)
    _ = _ := by
      change _ = 512*(1+log J)*(8*(P/J) + 960*(√J*z) + 480*(P/z))
      rw [div_mul_eq_mul_div,div_eq_iff hj0.ne']
      conv_rhs =>
        rw [mul_assoc]
        rhs
        rw [add_mul,add_mul,mul_assoc 8,div_mul_cancel₀ _ hj0.ne']
      ring

theorem cost_envelope (hp : 0 < P) (hj : 0 < J) (hw : 0 ≤ W)
    (h₁ : P/J ≤ 2*W) (h₂ : √J*√(|X|/P) ≤ 2*W) (h₃ : P/√(|X|/P) ≤ 2*W) :
    cost J P X ≤ 1600000 * (1+log J) * W := by
  have hh : 0 ≤ log J := log_nonneg (by exact_mod_cast hj)
  refine (cost_upper hp hj).trans ?_
  calc
    _ ≤ 512*(1+log J)*(3125*W) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring

theorem cut_bounds (hw : 0 < W) (hp : W ≤ P) :
    0 < ⌊P/W⌋₊ ∧ P/⌊P/W⌋₊ ≤ 2*W ∧ (⌊P/W⌋₊:ℝ) ≤ P/W := by
  have hq : 1 ≤ P/W := (one_le_div hw).mpr hp
  have hj : 1 ≤ ⌊P/W⌋₊ := Nat.le_floor (by simpa using hq)
  have hj' : (1:ℝ) ≤ ⌊P/W⌋₊ := by exact_mod_cast hj
  refine ⟨hj,?_,Nat.floor_le (zero_le_one.trans hq)⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ hw).mp
    (show P/W ≤ 2*⌊P/W⌋₊ by linarith [Nat.lt_floor_add_one (P/W)])]

theorem cut_cost (hm : 0 < M) (hw : 0 < W) (hp : W ≤ P)
    (hl : M^2/2 ≤ X) (hu : X ≤ 2*M^2) (h₂ : M^2 ≤ W^3)
    (h₃ : P^3 ≤ W^2*M^2) :
    cost ⌊P/W⌋₊ P X ≤ 1600000 * (1+log ⌊P/W⌋₊) * W := by
  have hp' := hw.trans_le hp
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hj,h₁,hj'⟩ := cut_bounds hw hp
  refine cost_envelope hp' hj hw.le h₁ ?_ ?_
  · rw [abs_of_pos hx,← sqrt_mul (by positivity),sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ X/P)).trans ?_
    rw [show P/W*(X/P) = X/W by field_simp,div_le_iff₀ hw]
    linarith
  · rw [abs_of_pos hx,div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀ hp']
    linarith only [h₃,mul_le_mul_of_nonneg_left hl (sq_nonneg W),mul_nonneg (sq_nonneg W) (sq_nonneg M)]

end PrimeGaps.Fejer
