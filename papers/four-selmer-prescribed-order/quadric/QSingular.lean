import QLocal
import QWild
/-! When l has a repeated prime lying over R, all four coordinate
derivatives cannot vanish on a compatible class. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {l R p : ℕ} [NeZero l] {G : Rect} {x : Pt}

lemma repeated_local (hr : G.reg R) (hp : p.Prime) (hd : p ∣ R) (he : p^2 ∣ l)
    (a : (ZMod l)ˣ) (hx : fits G R x) : localFactor G R a x = 0 := by
  by_contra hn
  simp only [localFactor,mul_eq_zero,not_or] at hn
  obtain ⟨_,⟨h₁,h₂⟩,h₃,h₄⟩ := hn
  have e₁ := wild hp hr.1 hd he _ _ _ h₁
  have e₂ := wild hp hr.1 hd he _ _ _ h₂
  have e₃ := wild hp hr.1 hd he _ _ _ h₃
  have e₄ := wild hp hr.1 hd he _ _ _ h₄
  have hh : ((2*G.value x:ℤ):ZMod p) = 0 := by
    unfold co at e₁ e₂ e₃ e₄
    unfold Rect.value
    push_cast at e₁ e₂ e₃ e₄ ⊢
    linear_combination (x.1.1:ZMod p)*e₁ + (x.1.2:ZMod p)*e₂ +
      (x.2.1:ZMod p)*e₃ + (x.2.2:ZMod p)*e₄
  have hv : ((G.value x - G.b:ℤ):ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans (Int.natCast_dvd_natCast.mpr hd) hx)
  rw [Int.cast_sub,sub_eq_zero] at hv
  rw [Int.cast_mul,hv,←Int.cast_mul] at hh
  have hz : p ∣ (2*G.b).natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
  apply hp.coprime_iff_not_dvd.mp (hr.2.of_dvd_left hd)
  unfold Rect.bad
  simp only [Int.natAbs_mul] at hz ⊢
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz _) _) _) _

#print axioms repeated_local
end
end FourSelmer.Arc.Expand
