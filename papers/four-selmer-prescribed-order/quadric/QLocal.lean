import QRegular
import QZeroTensor
/-! Local invariance at coprime moduli and when the modulus is already
fixed by the imposed congruence. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {l R : ℕ} [NeZero l] {G : Rect} {x y : Pt}

lemma coprime_local (hc : R.Coprime l) (a : (ZMod l)ˣ) :
    localFactor G R a x = localFactor G R a y := by
  unfold localFactor
  rw [progress_coprime hc _ _ x.1.1 y.1.1,progress_coprime hc _ _ x.1.2 y.1.2,
    progress_coprime hc _ _ x.2.1 y.2.1,progress_coprime hc _ _ x.2.2 y.2.2]

lemma fixed_local (hd : l ∣ R) (a : (ZMod l)ˣ) (hx : fits G R x) :
    localFactor G R a x = (l:ℂ)^4 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hx.restrict hd)
  have hc : outerConst G a * ((coord (co G).1.1 a x.1.1 * coord (co G).1.2 a x.1.2) *
      (coord (co G).2.1 a x.2.1 * coord (co G).2.2 a x.2.2)) = 1 := by
    simp only [outerConst,coord,←AddChar.map_add_eq_mul]
    trans ZMod.stdAddChar ((a:ZMod l) * ((G.value x - G.b:ℤ):ZMod l))
    · congr 1
      unfold Rect.value co
      push_cast
      ring
    rw [hz,mul_zero,AddChar.map_zero_eq_one]
  simp only [localFactor,progress_fixed hd]
  linear_combination (l:ℂ)^4 * hc

#print axioms fixed_local
end
end FourSelmer.Arc.Expand
