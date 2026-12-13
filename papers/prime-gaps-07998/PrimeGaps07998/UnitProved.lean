import PrimeGaps07998.ShellCompletion

/-! The complete unit-column signed floor estimate, with a fixed saving after all tag, dyadic and mesh costs. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Filter
variable {L c C : ℝ}

theorem bill_bound (h : Ample L c C) : bill L ≤ B L ^ 140 * goal L := by
  have h₁ := bp L
  have h₂ := gp L
  have h₃ := price_pos L
  have h₄ := h.lp
  have hb : shellPrice L ≤ 2540 * (B L ^ 139 * goal L) := by
    unfold shellPrice blockPrice
    calc
      _ ≤ 2*(5*B L*(B L * B L * (B L^2 * (B L^2 * price L + B L^2 * price L)))) := by
        gcongr <;> first | exact h.bl | exact h.bits_le
      _ = _ := by unfold price tuplePrice;ring
  have hp : price L ≤ 127 * (B L ^ 139 * goal L) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide)) h₂.le)
      (by norm_num)
  refine (add_le_add hp hb).trans ?_
  rw [← add_mul,show B L^140*goal L = B L*(B L^139*goal L) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [h.big] : (127:ℝ)+2540 ≤ B L)
    (by positivity)

theorem bill_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, B L ^ 140 * goal L ≤ ε*exp L := by
  have hd : (140:ℝ)*δ+(1-ρ) < 1 := by norm_num [δ,ρ,Grouping.α]
  filter_upwards [power_absorb 0 hd he 1] with L h
  unfold B goal
  rw [ppow,pmul]
  simpa [p] using h

theorem unitFloors : Sharp.UnitFloors := by
  obtain ⟨c,C,hc⟩ := Strips.law
  intro ε he
  filter_upwards [ready hc,bill_small he] with L h h'
  intro y z t be K g
  exact (all_tags h be g).trans ((bill_bound h.toAmple).trans h')

theorem shortPairs : Sharp.ShortPairs := Sharp.unit_iff_short.mp unitFloors

end PrimeGaps.HB
