import ConicInterval

/-! Power-saving margins in units of u = log X / 1000.
All thresholds are sufficient, with no claim to optimization. -/
open Real
namespace FourSelmer.Conic
noncomputable section

theorem absorb_log {u : ℝ} (hu : 2000 ≤ u) : 2*(1+503*u) ≤ exp (3*u) := by
  have hp : 0 ≤ u := by linarith
  calc
    _ ≤ (u+1)^2 := by nlinarith
    _ ≤ exp u ^ 2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp u) _
    _ ≤ _ := by rw [sq,← exp_add]; exact exp_le_exp.mpr (by linarith)

theorem coefficient_margin {u R d S L : ℝ} (hu : 2000 ≤ u)
    (hr : R ≤ exp (3*u)) (hd : d ≤ exp (3*u))
    (hs : S ≤ exp (252*u)) (hl : L ≤ exp (3*u))
    (hr0 : 0 ≤ R) (hd0 : 0 ≤ d) (hs0 : 0 ≤ S) (hl0 : 0 ≤ L) :
    2 * R^2 * d^2 * S * L^2 ≤ exp (271*u) := by
  have ht : 2 ≤ exp u := by linarith [add_one_le_exp u]
  calc
    _ ≤ exp u * exp (3*u)^2 * exp (3*u)^2 * exp (252*u) * exp (3*u)^2 := by gcongr
    _ = _ := by
      simp only [sq,← exp_add]
      exact congrArg exp (by ring)

theorem dimension_margin {u M H J : ℝ} (hu : 2000 ≤ u)
    (hm : M ≤ exp (503*u)) (hh : exp (497*u) ≤ H) (hj : exp (497*u) ≤ J) :
    exp (271*u) * (M+H+J+2) ≤ H*J*exp (-200*u) := by
  have hp : 0 ≤ H := (exp_pos _).le.trans hh
  have hq : 0 ≤ J := (exp_pos _).le.trans hj
  have he : M + H + J + 2 ≤ 5 * (H*J*exp (-491*u)) := by
    have hx : 1 ≤ exp (497*u)*exp (-491*u) := by
      rw [← exp_add,one_le_exp_iff]; linarith
    have h0 : exp (503*u) ≤ H*J*exp (-491*u) := by
      calc
        _ = exp (497*u)*exp (497*u)*exp (-491*u) := by
          rw [← exp_add,← exp_add]; exact congrArg exp (by ring)
        _ ≤ _ := by gcongr
    have ha : H ≤ H*J*exp (-491*u) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right hp (hx.trans (mul_le_mul_of_nonneg_right hj (exp_pos _).le))
    have hb : J ≤ H*J*exp (-491*u) := by
      rw [mul_comm H,mul_assoc]
      exact le_mul_of_one_le_right hq (hx.trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le))
    have hone : 1 ≤ exp (503*u) := one_le_exp_iff.mpr (by linarith)
    linarith
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  have hf : 5 ≤ exp (20*u) := by linarith [add_one_le_exp (20*u)]
  calc
    _ ≤ exp (271*u) * (exp (20*u) * (H*J*exp (-491*u))) := by gcongr
    _ = H*J*(exp (271*u)*exp (20*u)*exp (-491*u)) := by ring
    _ = _ := by rw [← exp_add,← exp_add, show 271*u+20*u+ -491*u = -200*u by ring]

#print axioms coefficient_margin
#print axioms dimension_margin
end
end FourSelmer.Conic
