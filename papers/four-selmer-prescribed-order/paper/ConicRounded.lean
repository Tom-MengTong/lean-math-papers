import ConicSegment
import ConicBoxError

/-! Centre every class at the same real lengths. Rounding contributes
an explicit lower order term with no logarithmic loss. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {m : ℕ} [NeZero m]

theorem rounded_product (N K : ℕ) {h j : ℝ} (hh : 0 ≤ h)
    (hn : |(N:ℝ)-h| ≤ 1) (hk : |(K:ℝ)-j| ≤ 1) :
    ‖(N*K:ℂ) - (↑(h*j):ℂ)‖ ≤ h+j+1 := by
  have he : (N*K:ℂ) - (↑(h*j):ℂ) = ↑(((N:ℝ)-h)*K+h*((K:ℝ)-j)) := by
    push_cast; ring
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ K from Nat.cast_nonneg K),abs_of_nonneg hh]
  have ha := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg K)
  have hb := mul_le_mul_of_nonneg_left hk hh
  linarith [(abs_le.mp hk).2]

def centre (A b : ℤ) (m : ℕ) [NeZero m] (h j : ℝ) := zeros A b m * (↑(h*j):ℂ)

def roundedErr (m : ℕ) (h j : ℝ) :=
  scaledErr m (h+j+2) + mult m * m * (h+j+1)

theorem centred_error (ho : Odd m) (hs : Squarefree m) (A b : ℤ)
    (hA : IsUnit (A:ZMod m)) (hb : IsUnit (b:ZMod m))
    (x : Pair m) {r : ZMod m} (hr : IsUnit r) (N K : ℕ)
    {h j : ℝ} (hh : 0 ≤ h) (hn : |(N:ℝ)-h| ≤ 1) (hk : |(K:ℝ)-j| ≤ 1) :
    ‖(m:ℂ)^2 * count A b x r N K - centre A b m h j‖ ≤ roundedErr m h j := by
  have hl : (N:ℝ)+K ≤ h+j+2 := by linarith [(abs_le.mp hn).2,(abs_le.mp hk).2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (zeros A b m * (N*K:ℂ)) _).trans
    (add_le_add ((box_error ho hs A b hA hb x hr N K).trans ?_) ?_)
  · have h0 := budget_nonneg m
    unfold scaledErr mult
    gcongr
  · unfold centre
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (zeros_le ho hs A b hA hb) (rounded_product N K hh hn hk)
      (norm_nonneg _) (by unfold mult; positivity)

#print axioms rounded_product
#print axioms centred_error
end
end FourSelmer.Conic
