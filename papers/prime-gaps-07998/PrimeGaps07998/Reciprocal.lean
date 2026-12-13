import PrimeGaps07998.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The actual reciprocal phase on a dyadic interval or subinterval.
For the zero-frequency case use the point count directly. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc

def reciprocal (X x : ℝ) := X / x
def grad (X x : ℝ) := -X / x^2

theorem reciprocal_deriv (X : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (reciprocal X) (grad X x) x := by
  have h := (hasDerivAt_const x X).div (hasDerivAt_id' x) hx.ne'
  unfold reciprocal grad
  simpa [Pi.div_def] using h

theorem grad_deriv (X : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (grad X) (2*X/x^3) x := by
  have h := (hasDerivAt_const x (-X)).div ((hasDerivAt_id' x).fun_pow 2)
    (pow_ne_zero 2 hx.ne')
  unfold grad
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.div_def] at h
  convert h using 1
  all_goals first | rfl | (field_simp; ring)

theorem dyadic_slopes {X A U V : ℝ} (hx : 0 < X) (ha : 0 < A) (hl : A ≤ U) (hu : V ≤ 4*A) :
    Slopes (grad X) U V (2*X/(4*A)^3) (2*X/A^3) := by
  intro t ht
  have ht0 := hl.trans ht.1
  have ht1 := ht.2.trans hu
  have hp := ha.trans_le ht0
  exact ⟨_,grad_deriv X hp,by gcongr,by gcongr⟩

theorem reciprocal_abs (X : ℝ) (a b : ℤ) :
    ‖segment (sample (reciprocal X)) a b‖ = ‖segment (sample (reciprocal |X|)) a b‖ := by
  rcases le_total 0 X with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,show reciprocal (-X) = -reciprocal X by ext x; simp [reciprocal,neg_div],
    segment_opposite]

theorem reciprocal_second_pos {X A : ℝ} {a b : ℤ} (hx : 0 < X) (ha : 0 < A)
    (hl : A ≤ a) (hu : (b:ℝ)+1 ≤ 4*A) (hab : a ≤ b) :
    ‖segment (sample (reciprocal X)) a b‖ ≤
      480 * Real.sqrt (X/A) + 120 * A / Real.sqrt (X/A) := by
  have he := derivative_second (F := reciprocal X) (g := grad X) hab
    (show 0 < 2*X/(4*A)^3 by positivity)
    (show 2*X/(4*A)^3 ≤ 2*X/A^3 by gcongr; linarith)
    (fun x h => reciprocal_deriv X (ha.trans_le (hl.trans h.1))) (dyadic_slopes hx ha hl hu)
  have hlen : (b:ℝ)-a+1 ≤ 4*A := by linarith
  have hs : Real.sqrt (X/A) ≤ 6*A * Real.sqrt (2*X/(4*A)^3) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith
  have hh : 10 / Real.sqrt (2*X/(4*A)^3) ≤ 60 * A / Real.sqrt (X/A) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine he.trans ?_
  have hlen' : 0 ≤ (b:ℝ)-a+1 := by linarith [Int.cast_le (R := ℝ) |>.mpr hab]
  calc
    _ ≤ (2*X/A^3 * (4*A) + 2) * (60 * A / Real.sqrt (X/A)) := by gcongr
    _ = _ := by
      have hr := Real.sqrt_pos.mpr (div_pos hx ha)
      have hv := Real.sq_sqrt (div_pos hx ha).le
      field_simp
      nlinarith [show A * Real.sqrt (X/A)^2 = X by rw [hv];field_simp]

theorem reciprocal_second {X A : ℝ} {a b : ℤ} (hx : X ≠ 0) (ha : 0 < A)
    (hl : A ≤ a) (hu : (b:ℝ)+1 ≤ 4*A) (hab : a ≤ b) :
    ‖segment (sample (reciprocal X)) a b‖ ≤
      480 * Real.sqrt (|X|/A) + 120 * A / Real.sqrt (|X|/A) := by
  rw [reciprocal_abs]
  exact reciprocal_second_pos (abs_pos.mpr hx) ha hl hu hab

end PrimeGaps.Osc
