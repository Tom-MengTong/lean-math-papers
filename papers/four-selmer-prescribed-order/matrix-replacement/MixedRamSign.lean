import MixedSite
import SplitRead
/-! At the ramified source prime the part of the target prime to it
is a square. Only the reduction of x-z is left. -/
open FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {a B : ℕ} [Fact a.Prime]
lemma H_double_self (h8 : a % 8 = 1) : H a (a * 2) a = 1 := by
  have h : a ≠ 2 := by omega
  have hh : (a:ℚ_[a]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : a.Prime).ne_zero
  have h2 : H a 2 a = 1 := by
    have hu : ¬a ∣ 2 := fun k => h ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp k)
    simpa only [Nat.cast_ofNat] using (H_target_nat h hu).trans (jac_two h8)
  have he : (a-1)/2 = 2 * ((a-1)/4) := by omega
  rw [H_mul,h2,mul_one,H_nonzero hh hh,
    TauCeti.Padic.hilbertSymbol_formula_of_ne_two h (α:=1) (β:=1)
      (u:=1) (v:=1) (by simp) (by simp),he,pow_mul]
  simp

lemma H_overlap (h8 : a % 8 = 1) (u : ℤ_[a]) (hu : PadicInt.toZMod u ≠ 0)
    (hn : B ≠ 0) (hd : a ∣ B) (hs : IsSquare ((B/a:ℕ):ℚ_[a])) :
    H a (a*2) B * H a u B = chi a (PadicInt.toZMod u) := by
  have ha : (a:ℚ_[a]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : a.Prime).ne_zero
  have hb : (B:ℚ_[a]) = a * (↑(B/a:ℕ):ℚ_[a]) := by
    rw [←Nat.cast_mul,Nat.mul_div_cancel' hd]
  have hv : (↑(B/a:ℕ):ℚ_[a]) ≠ 0 :=
    right_ne_zero_of_mul (hb ▸ Nat.cast_ne_zero.mpr hn : (a:ℚ_[a]) * (↑(B/a:ℕ):ℚ_[a]) ≠ 0)
  rw [hb,H_mul_right,H_double_self h8,H_square_right (mul_ne_zero ha (by norm_num)) hv hs,
    one_mul,one_mul,H_mul_right,H_square_right (lift_nz hu) hv hs,mul_one,H_target (by omega) hu]

#print axioms H_overlap
end
end FourSelmer.Place
