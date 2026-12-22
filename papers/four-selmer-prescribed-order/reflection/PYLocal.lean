import PYRatio
import NYLabels

/-! Reverse both the sign and a unit residue. At 2 we use the full
test modulo eight. At the odd primes the product reduces to a square. -/
open TauCeti Finset FourSelmer.Sieve
noncomputable section
namespace FourSelmer.Reflection

lemma two_int {z : ℤ} (t : (z:ZMod 8) = 1) : IsSquare (z:ℚ_[2]) := by
  have h : PadicInt.toZModPow 3 (z:ℤ_[2]) = 1 := by rw [map_intCast];exact t
  have u := (PadicInt.isUnit_iff_toZModPow_three_mul_self (z:=(z:ℤ_[2]))).mpr
    (by rw [h,one_mul])
  have q := isSquare_coe_iff_mem_unitsPrincipal_three u.unit
  rw [mem_unitsPrincipal_iff_toZModPow,IsUnit.unit_spec,PadicInt.coe_intCast] at q
  exact q.mpr h

variable {B n : ℕ}

lemma old_negative (L : Level B) (v : n ∈ arena B)
    (p : ℕ) [hp : Fact p.Prime] (u : p ∣ B) :
    IsSquare (-((n:ℚ_[p])*((4*B-n:ℕ):ℚ_[p]))) := by
  obtain ⟨a,_,w⟩ := arena_info L v
  let z := -((n:ℤ)*((4*B-n:ℕ):ℤ))
  change IsSquare _
  have e (m : ℕ) (g : m ∣ 4*B) : (z:ZMod m) = (n:ZMod m)^2 := by
    have i : ((4*B:ℕ):ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr g
    rw [show z = -((n:ℤ)*((4*B-n:ℕ):ℤ)) from rfl,Int.cast_neg,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,Nat.cast_sub w.le,i]
    ring
  suffices t : IsSquare (z:ℚ_[p]) by simpa only [z,Int.cast_neg,Int.cast_mul,Int.cast_natCast] using t
  by_cases g : p=2
  · subst p
    apply two_int
    rw [e _ (mul_dvd_mul_left 4 L.even),← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff (n^2) 1 8).mpr
      (mod_eight (a.of_dvd_right L.even)) |>.trans Nat.cast_one
  have k := e p (u.trans (dvd_mul_left B 4))
  have h : (z:ZMod p) ≠ 0 := by
    rw [k]
    exact pow_ne_zero _ (by simpa using (unit_residue (p:=p) (a.of_dvd_right u)))
  rw [TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one g
    (by simpa only [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd] using h),legendreSym.eq_one_iff p h,k]
  exact IsSquare.sq _

lemma old_tail (L : Level B) (v : n ∈ arena B)
    {x y : ℕ} (i : hit B (key B n) x) (j : hit B (key B (4*B-n)) y)
    (p : ℕ) [hp : Fact p.Prime] (u : p ∣ B) :
    IsSquare (-((x:ℚ_[p])*y)) := by
  have a := (keys L i.1 (arena_info L v).1).mp i.2 p u
  have b := (keys L j.1 (arena_info L (reflect L v)).1).mp j.2 p u
  let c := (n:ℚ_[p])*((4*B-n:ℕ):ℚ_[p])
  have nc : IsUnit c := (mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (arena_info L v).2.1))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (arena_info L (reflect L v)).2.1))).isUnit
  apply (unit_mul nc _).mp
  convert (a.mul b).mul (old_negative L v p u) using 1
  dsimp [c]
  ring

#print axioms old_tail
end FourSelmer.Reflection
