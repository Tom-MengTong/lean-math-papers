import XSBack
import XSLast

/-! The first-coordinate test for either dyadic depth. Strip the
twisting product and all its subproducts at the dyadic place. -/
namespace FourSelmer.Local.SplitRow
variable {p N D L K r : ℕ} {U V a b c : ℚ}
    (g : SplitRow p N D L K U V)
include g

omit g in
lemma twice_old : 2 ∣ 2*L*K := by simp [mul_assoc]

lemma odd_D : Odd D := Nat.coprime_two_left.mp (g.old.symm.of_dvd_left (twice_old (L:=L) (K:=K)))

lemma depth_U (ho : Odd (L*p)) : (U:ℚ_[2]).valuation = 1 := by
  have dn : (D:ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr g.sf.ne_zero
  have un : ((L*p:ℕ):ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero g.slope g.prime.ne_zero)
  rw [g.left, mul_assoc (2*D) L p,Rat.cast_natCast,Nat.cast_mul (2*D),Nat.cast_mul 2 D,Nat.cast_ofNat,
    Padic.valuation_mul (mul_ne_zero (by norm_num) dn) un,Padic.valuation_mul (by norm_num) dn,
    valuation_two,unit_odd g.odd_D,unit_odd ho,add_zero,add_zero]

lemma deep_W (hd : 8 ∣ K) : 4 ≤ ((U:ℚ_[2])+V).valuation := by
  have x : 2^4 ∣ 2*D*K := by
    rw [mul_right_comm 2 D K]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl 2) hd) _
  have s := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (mul_ne_zero (by decide) g.sf.ne_zero) g.shift)).mp x
  rw [←Rat.cast_add,Padic.valuation_ratCast,Family.val_sign 2 g.outer,
    Nat.multiplicity_eq_factorization Nat.prime_two]
  exact_mod_cast s

lemma transfer (ha : On 2 (strip D a)) (hp : (L*p)%8 = 3 ∨ (L*p)%8 = 5)
    (test : IsSquare (a:ℚ_[2]) ∨ IsSquare ((a:ℚ_[2]) * -(U:ℚ_[2]))) :
    IsSquare (strip D a) := by
  apply ha.dyadic hp
  rcases test with e|e
  · exact .inl ((g.old_iff (twice_old (L:=L) (K:=K)) a).mpr e)
  right
  have u := e.mul (g.old_cut (twice_old (L:=L) (K:=K)) a)
  have dn : (D:ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr g.sf.ne_zero
  rw [strip,Rat.cast_mul,Rat.cast_natCast]
  apply sq_drop dn _ (g.old_twist (twice_old (L:=L) (K:=K)))
  rw [g.left] at u
  push_cast at u ⊢
  convert u using 1
  ring

lemma deep_test (t : EveryTriple U V a b c) (hd : 8 ∣ K)
    (ha : On 2 (strip D a)) (hp : (L*p)%8 = 3 ∨ (L*p)%8 = 5) :
    IsSquare (strip D a) :=
  g.transfer ha hp ((t.at_prime 2).deep (g.depth_U (Nat.odd_iff.mpr (by omega))) (g.deep_W hd))

#print axioms deep_test
end FourSelmer.Local.SplitRow
