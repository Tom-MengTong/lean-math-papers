import PrimeGaps07998.FloorCharge
import PrimeGaps07998.UnitReduction

/-! Uniform absorption accounts. Their constants are selected before the real endpoints. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Filter

def ρ : ℝ := Grouping.α/100
def δ : ℝ := ρ / 1000000
def B (L : ℝ) := p L δ
def thin (L : ℝ) := p L (-ρ)
def goal (L : ℝ) := p L (1-ρ)
theorem rho_pos : 0 < ρ := by norm_num [ρ,Grouping.α]
theorem delta_pos : 0 < δ := by norm_num [δ,ρ,Grouping.α]
theorem bp (L : ℝ) : 0 < B L := pos _ _
theorem tp (L : ℝ) : 0 < thin L := pos _ _
theorem gp (L : ℝ) : 0 < goal L := pos _ _
theorem tg (L : ℝ) : exp L * thin L = goal L := by rw [thin,goal,← pe L,pmul,sub_eq_add_neg]

structure Ample (L c C : ℝ) : Prop where
  basic : Basic L c
  law : Strips.Law c C
  larg : 10^14 ≤ L
  bl : L ≤ B L
  fc : Fejer.boundConstant ≤ B L
  cc : coeffCost C ≤ B L
  tau : ∀ {n : ℕ}, (n:ℝ) ≤ p L 4 → (n.divisors.card:ℝ) ≤ B L

theorem ample {c C : ℝ} (hc : Strips.Law c C) : ∀ᶠ L : ℝ in atTop, Ample L c C := by
  have hd := delta_pos
  have hv : 0 < δ/8 := by positivity
  filter_upwards [basic hc.cp,eventually_ge_atTop ((10:ℝ)^14),
    power_absorb 1 hd zero_lt_one 1,power_absorb 0 hd zero_lt_one Fejer.boundConstant,
    power_absorb 0 hd zero_lt_one (coeffCost C),
    power_absorb 0 (show δ/8*4 < δ by linarith) zero_lt_one (SmallDiv.C (δ/8))] with L h h' h₁ h₂ h₃ h₄
  refine ⟨h,hc,h',by simpa [B,p] using h₁,by simpa [B,p] using h₂,by simpa [B,p] using h₃,?_⟩
  intro n hn
  refine (SmallDiv.exp_bound hv hn).trans ?_
  simpa [B,p,mul_assoc] using h₄

variable {L c C a b : ℝ}
namespace Ample
variable (h : Ample L c C)
include h
theorem lp : 0 < L := zero_lt_one.trans_le h.basic.big
theorem big : 10^14 ≤ B L := h.larg.trans h.bl
theorem one : 1 ≤ B L := le_trans (by norm_num) h.big
theorem gap (m : ℕ) (ha : (m:ℝ)*δ+a ≤ b) : B L ^ m * p L a ≤ p L b := by
  rw [B,ppow,pmul];exact pmono h.lp.le ha
theorem small (ha : δ ≤ b) : B L ≤ p L b := pmono h.lp.le ha
theorem thin1 : thin L ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
  (neg_nonpos.mpr rho_pos.le) h.lp.le)
theorem growth : 1 ≤ goal L := pone h.lp.le (by norm_num [ρ,Grouping.α])
theorem expense (m : ℕ) (ha : a + (m:ℝ)*δ ≤ b) : p L a * B L ^ m ≤ p L b :=
  (mul_comm ..).trans_le (h.gap m (by linarith))
end Ample

end PrimeGaps.HB
