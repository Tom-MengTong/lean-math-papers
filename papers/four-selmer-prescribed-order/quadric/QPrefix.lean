import QNorm
import QTensor
import QRectangle

/-! Uniform transform bound on a prefix, including the empty prefix. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
variable {P D l R n : ℕ} [NeZero l] [NeZero R] {β : ℝ} {a : ℤ}

def cutWave (P n : ℕ) (a : ℤ) (β θ : ℝ) :=
  pulse (β*a) θ (-(2*(P:ℝ))) n

lemma Band.cut (g : Band P D l β) (ha : coeff a D) (hn : n ≤ 4*P+1) :
    Envelope P n (-(2*(P:ℝ))) (β*a) (T P β) (mesh P D β) := by
  obtain ⟨a,b,c,d,e,f,h⟩ := g.sufficient ha
  exact ⟨a,b,hn.trans c,d,e,f,h⟩

variable (g : Band P D l β) (ha : coeff a D) (v : ZMod R)
variable (hn : n ≤ 4*P+1)
include g ha hn

omit [NeZero R] in
theorem Band.total_cut :
    ∑ c : ZMod l, ‖cutWave P n a β (freq v c)‖ ≤ factor P D β := by
  refine (mass_all (g.cut ha hn) g.fits v).trans ?_
  have hh := L_one g.pos
  have hl : 0 ≤ L P := by linarith
  have h1 := amp_pos g.pos (T_pos P β)
  have hd : (1:ℝ) ≤ D := by exact_mod_cast g.scale
  have hb : 1 ≤ (D:ℝ) * L P := one_le_mul_of_one_le_of_one_le hd hh
  have he := mul_le_mul_of_nonneg_left g.small
    (by positivity : 0 ≤ amp P (T P β) * L P)
  unfold factor
  linarith [le_mul_of_one_le_right h1.le hb]

theorem Band.nonzero_cut :
    ∑ c ∈ offZ v l, ‖cutWave P n a β (freq v c)‖ ≤ factor P D β * gain P R l β := by
  refine (mass_off (g.cut ha hn) g.fits v).trans ?_
  have hh := L_one g.pos
  have hl : 0 ≤ L P := by linarith
  have h1 := amp_pos g.pos (T_pos P β)
  have he := gain_nonneg P R l β
  calc
    _ = 408 * amp P (T P β) * D * L P * gain P R l β := by unfold mesh gain; ring
    _ ≤ _ := by unfold factor; gcongr; norm_num

#print axioms Band.total_cut
#print axioms Band.nonzero_cut
end
end FourSelmer.Arc
