import QSharp
/-! With T = 1+|β|P² all indices cost one factor and nonzero real
frequencies gain the extra multiplier R l T/P. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
variable {P D l R : ℕ} [NeZero l] [NeZero R] {β : ℝ} {a : ℤ}

def gain (P R l : ℕ) (β : ℝ) := R*l*T P β/P

lemma gain_nonneg (P R l : ℕ) (β : ℝ) : 0 ≤ gain P R l β :=
  by have := T_pos P β; unfold gain; positivity

variable (g : Band P D l β) (ha : coeff a D) (v : ZMod R)
include g ha

omit [NeZero R] in
theorem Band.total :
    ∑ c : ZMod l, ‖wave P a β (freq v c)‖ ≤ factor P D β := by
  refine (mass_all (g.sufficient ha) g.fits v).trans ?_
  have hh := L_one g.pos
  have hl : 0 ≤ L P := by linarith
  have h1 := amp_pos g.pos (T_pos P β)
  have hd : (1:ℝ) ≤ D := by exact_mod_cast g.scale
  have hb : 1 ≤ (D:ℝ) * L P := one_le_mul_of_one_le_of_one_le hd hh
  have he := mul_le_mul_of_nonneg_left g.small
    (by positivity : 0 ≤ amp P (T P β) * L P)
  unfold factor
  linarith [le_mul_of_one_le_right h1.le hb]

theorem Band.nonzero :
    ∑ c ∈ offZ v l, ‖wave P a β (freq v c)‖ ≤ factor P D β * gain P R l β := by
  refine (mass_off (g.sufficient ha) g.fits v).trans ?_
  have hh := L_one g.pos
  have hl : 0 ≤ L P := by linarith
  have h1 := amp_pos g.pos (T_pos P β)
  have he := gain_nonneg P R l β
  calc
    _ = 408 * amp P (T P β) * D * L P * gain P R l β := by unfold mesh gain; ring
    _ ≤ _ := by unfold factor; gcongr; norm_num

#print axioms Band.total
#print axioms Band.nonzero
end
end FourSelmer.Arc
