import ConicRange

/-! The rectangle lemma of §5 in integer-length form. For fixed κ and
C the threshold is independent of every modulus, test, coefficient,
base point and pair of lengths. -/
open Real Filter
namespace FourSelmer.Conic
noncomputable section

theorem rectangle_lemma {κ : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (C : ℝ) (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ (m R H J : ℕ) [NeZero m] [NeZero R],
      let h := ⌊√(κ*log X)⌋₊
      Odd m → Squarefree m → (m:ℝ) ≤ C*√X →
      (m.primeFactors.card:ℝ) ≤ √(h:ℝ) →
      R.Coprime m → (R:ℝ) ≤ X^(1/625:ℝ) → √X ≤ C*H → √X ≤ C*J →
      ∀ A b a c : ℤ, IsUnit (A:ZMod m) → IsUnit (b:ZMod m) →
      (∀ F : Pair R → ℂ, (∀ w, ‖F w‖ ≤ 1) → (∑ w, F w) = 0 →
        ‖rectangle m A b a c H J F‖ ≤ ((H:ℝ)*J/m) * X^(-(1/5):ℝ)) ∧
      ‖rectangle m A b a c H J (fun _ : Pair R => 1)‖ ≤
        ((H:ℝ)*J/m) * (2 * exp (√(h:ℝ))) := by
  filter_upwards [box_uniform hk hu C hc,eventually_ge_atTop 1] with X hx hx1
  intro m R H J _ _
  dsimp only
  intro ho hs hm hd hr hr' hh hj A b a c hA hb
  have he := hx m R H J hs hm hd hr' hh hj
  constructor
  · exact fun F hF h0 => (mean_zero ho hs A b a c hA hb hr H J F hF h0).trans he
  · refine (constant_one ho hs A b a c hA hb hr H J).trans ?_
    have h0 : X^(-(1/5):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have h1 := h0.trans (one_le_exp_iff.mpr (sqrt_nonneg (⌊√(κ*log X)⌋₊:ℝ)))
    exact (add_le_add (mul_le_mul_of_nonneg_right (mult_exp hd) (by positivity))
      (he.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))).trans_eq (by ring)

#print axioms rectangle_lemma
end
end FourSelmer.Conic
