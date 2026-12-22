import MixedNorm
import MixedRamBase

/-! A rational norm which is a unit at the source gives a nonzero
square after reduction. Use the proven ramified ratio at norm -a*x. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Diag
open Place
noncomputable section
variable {a : ℕ} [Fact a.Prime] {l : ℤ}

lemma safe_chi (ha : a ≠ 2) (h : Safe {a} l) :
    (l:ZMod a) ≠ 0 ∧ chi a (l:ZMod a) = 1 := by
  have hu := h.units a (mem_singleton_self a)
  have hy := unit_red (u:=(l:ℤ_[a])) (by rwa [PadicInt.coe_intCast,←Rat.cast_intCast])
  rw [map_intCast] at hy
  have he := h.has
  rw [show modulus {a} = a by simp [modulus]] at he
  obtain ⟨j,hj⟩ := he
  have hn : (a:ℚ_[a]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : a.Prime).ne_zero
  let v : Point a := ⟨0,1,by
    simp [(Fact.out : a.Prime).ne_zero]⟩
  have hh : ((v.mul j).N:ℚ_[a]) = -(a:ℚ_[a])*(l:ℚ_[a]) := by
    rw [Point.N_mul,hj]
    simp [v,Point.N]
  obtain ⟨z,hz,eh⟩ := ram_ratio (v.mul j) ha (Fact.out : a.Prime).squarefree (dvd_refl _) (by
    rw [hh,neg_mul,neg_div,mul_div_cancel_left₀ _ hn,norm_neg]
    simpa only [Rat.cast_intCast] using hu)
  obtain ⟨u,eu⟩ := integral hz.le
  have hh' : (l:ℤ_[a]) = u^2 := Subtype.ext (by
    rw [PadicInt.coe_intCast,PadicInt.coe_pow,eu]
    exact mul_left_cancel₀ (neg_ne_zero.mpr hn) (hh.symm.trans eh))
  have hs := congrArg (PadicInt.toZMod (p:=a)) hh'
  rw [map_intCast,map_pow] at hs
  exact ⟨hy,by rw [ch_eq,(quadraticChar_one_iff_isSquare hy).mpr ⟨_,hs.trans (sq _)⟩]; simp⟩

#print axioms safe_chi
end
end FourSelmer.Diag
