module

public import VisibilityTwins.Support

@[expose] public section

/-! Mismatched exponents of 5 and 13 are impossible at 5. -/

namespace VisibilityTwins.Quartic

open PadicInt
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private lemma fiveDiv {x : ℤ_[5]} (h : toZMod x = 0) : ∃ y, x = 5*y := by
  change (5:ℤ_[5]) ∣ x
  simpa using kernel.mp h

private lemma square_zero {x : ℤ_[5]} (h : toZMod x ^ 2 = 0) : ∃ y, x = 5*y := by
  apply fiveDiv
  by_contra e
  exact pow_ne_zero 2 e h

private lemma no3 : ∀ x y : ZMod 5, 3*x^2 = (3*y^2)^2 → y = 0 ∧ x = 0 := by decide

/-- The case d = 13 or 13q. -/
theorem atFiveUnit {d R : ℕ} (hd : (d : ZMod 5) = 3) (hR : (R:ZMod 5) ≠ 0) :
    ¬ Local 5 d (5*R : ℕ) := by
  rintro ⟨m,n,w,hprim,e⟩
  unfold form at e
  push_cast at e
  have h := congrArg toZMod e
  simp only [map_mul, map_pow, map_natCast, map_sub, map_ofNat, hd] at h
  reduce_mod_char at h
  obtain ⟨hm,hw⟩ := no3 _ _ h
  have hn := hprim.resolve_left (not_not.mpr hm)
  obtain ⟨k,hk⟩ := fiveDiv hm
  obtain ⟨z,hz⟩ := fiveDiv hw
  rw [hk, hz] at e
  have h1 : (d:ℤ_[5])*z^2 =
      25*(d:ℤ_[5])^2*k^4 - 650*d*k^2*R*n^2 + 4160*(R:ℤ_[5])^2*n^4 := by
    apply mul_left_cancel₀ (show (25:ℤ_[5]) ≠ 0 by norm_num)
    linear_combination e
  have h2 := congrArg toZMod h1
  simp only [map_mul, map_pow, map_natCast, map_sub, map_add, map_ofNat, hd] at h2
  reduce_mod_char at h2
  have hz0 : toZMod z ^ 2 = 0 := by
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  obtain ⟨t,ht⟩ := square_zero hz0
  rw [ht] at h1
  have h3 : 5*d*t^2 = 5*(d:ℤ_[5])^2*k^4 - 130*d*k^2*R*n^2 + 832*(R:ℤ_[5])^2*n^4 := by
    apply mul_left_cancel₀ (show (5:ℤ_[5]) ≠ 0 by norm_num)
    linear_combination h1
  have e3 := congrArg toZMod h3
  simp only [map_mul, map_pow, map_natCast, map_sub, map_add, map_ofNat] at e3
  reduce_mod_char at e3
  exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hR)) (pow_ne_zero 4 hn) e3.symm

private lemma no2 : ∀ x y : ZMod 5, y ≠ 0 → x^2 ≠ 2*y^2 := by decide

/-- The case d = 5 or 5q. -/
theorem atFiveRamified {a R : ℕ} (ha : (a : ZMod 5) = 1) (hR : (R:ZMod 5) ≠ 0) :
    ¬ Local 5 (5*a : ℕ) (5*R : ℕ) := by
  intro h
  obtain ⟨m,n,z,hprim,e⟩ := reduce_both (by rw [ha]; decide) h
  unfold form at e
  norm_num at e
  have h1 := congrArg toZMod e
  simp only [map_mul, map_pow, map_natCast, map_sub, map_ofNat, ha] at h1
  reduce_mod_char at h1
  have hm : toZMod m = 0 := by
    by_contra hn
    exact pow_ne_zero 2 (pow_ne_zero 2 hn) h1.symm
  have hn := hprim.resolve_left (not_not.mpr hm)
  obtain ⟨k,hk⟩ := fiveDiv hm
  rw [hk] at e
  have h2 : (a:ℤ_[5])*z^2 =
      125*(a:ℤ_[5])^2*k^4 - 650*a*k^2*R*n^2 + 832*(R*n^2)^2 := by
    apply mul_left_cancel₀ (show (5:ℤ_[5]) ≠ 0 by norm_num)
    linear_combination e
  have h3 := congrArg toZMod h2
  simp only [map_mul, map_pow, map_natCast, map_sub, map_add, map_ofNat, ha] at h3
  reduce_mod_char at h3
  exact no2 _ _ (mul_ne_zero hR (pow_ne_zero 2 hn)) h3

end VisibilityTwins.Quartic
