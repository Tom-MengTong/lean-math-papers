import PrimeGaps07998.OrbitCharge

/-! Total high-determinant contribution before Cauchy is undone. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Real Finset Ratios
open scoped ComplexConjugate

variable {c C U Q H V Y N K R B w : ℝ} {a b : ℕ} {J : Finset ℕ} {f : ℕ → ℂ}

theorem Tower.high_total (h : Tower c C U Q H V Y N K R B w) (g : Frame J a b K N)
    (hf : ∀ t ∈ J, ‖f t‖ ≤ 1) :
    ‖∑ x ∈ carrier J a b, ∑ y ∈ carrier J a b, positivePart Q Y w R f x y‖ ≤
      8*price C H U V*K*N*B := by
  have hh := g.card h.k
  have hp := price_nn (H:=H) (U:=U) h.law.pos h.vp
  have hn := h.np
  have hk := h.kp
  have hb := h.bp
  let T := 2*(price C H U V*N/K)*B
  have ht : 0 ≤ T := by unfold T;positivity
  rw [rearrange Q Y w R f g hn]
  refine (norm_sum_le _ _).trans ?_
  have h₁ (j : ℕ) (hj : j ∈ J) :
      ‖∑ i ∈ J, f j * conj (f i) *
        ∑ p ∈ Icc a b ×ˢ Icc a b with R ≤ delta j i p, peak Q Y w (quotient j i p)‖ ≤ 2*K*T := by
    refine (norm_sum_le _ _).trans (le_trans (b:=∑ _ ∈ J, T) (sum_le_sum ?_) ?_)
    · intro i hi
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        (h.positive g.lo g.hi (g.freq j hj) (g.freq i hi))
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf j hj)).trans (hf i hi)
    · rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right hh ht
  refine (sum_le_sum h₁).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*K*T)).trans_eq
    (by unfold T;field_simp;ring)

def closePart (Q Y w R : ℝ) (f : ℕ → ℂ) (x y : Pair) :=
  if Ratios.dist x y < R then jointTerm Q Y w f x y else 0

theorem term_split (hr : 0 < R) (Q Y w : ℝ) (f : ℕ → ℂ) (x y : Pair) :
    jointTerm Q Y w f x y = closePart Q Y w R f x y + positivePart Q Y w R f x y +
      conj (positivePart Q Y w R f y x) := by
  have he : det y x = -det x y := by unfold det;ring
  rw [closePart,positivePart,positivePart,he,Int.cast_neg,Ratios.dist,swap_term Q Y w f x y]
  rcases le_or_gt R (det x y:ℝ) with h|h
  · have ht := not_lt_of_ge (h.trans (le_abs_self _))
    rw [ite_eq_right ht,ite_eq_left h,ite_eq_right (by linarith : ¬ R ≤ -(det x y:ℝ))];simp
  rcases le_or_gt R (-(det x y:ℝ)) with hh|hh
  · have ht := not_lt_of_ge (hh.trans (neg_le_abs _))
    rw [ite_eq_right ht,ite_eq_right (not_le.mpr h),ite_eq_left hh];simp
  have ht : |(det x y:ℝ)| < R := abs_lt.mpr ⟨by linarith,h⟩
  rw [ite_eq_left ht,ite_eq_right (not_le.mpr h),ite_eq_right (not_le.mpr hh)];simp

end PrimeGaps.Strips
