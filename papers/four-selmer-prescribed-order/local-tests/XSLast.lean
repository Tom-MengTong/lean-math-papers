import XSUnits
import XDRatio

/-! The two possible first classes in the dyadic calculation force
the trivial rational class on 2-supported inputs. -/
namespace FourSelmer.Local
variable {p : ℕ} {a : ℚ}

lemma nonresidue_two [f : Fact p.Prime] (hp : p % 8 = 3 ∨ p % 8 = 5) :
    ¬ IsSquare (2:ℚ_[p]) := by
  have h : p ≠ 2 := by omega
  have k := nat_symbol h (not_two f.out h)
  rw [Nat.cast_ofNat,Nat.cast_ofNat,jacobiSym.at_two (f.out.odd_of_ne_two h),
    ZMod.χ₈_nat_eq_if_mod_eight,ite_eq_right (show p % 2 ≠ 0 by omega),
    ite_eq_right (show ¬(p % 8 = 1 ∨ p % 8 = 7) by omega)] at k
  intro e
  have := k.mp e
  norm_num at this

lemma On.exclude_pm (h : On 1 a) {x : ℚ_[2]}
    (hx : ¬ IsSquare x) (hn : ¬ IsSquare (-x)) :
    ¬ IsSquare ((a:ℚ_[2])*x) := by
  intro s
  rcases h.one_signed with r|r
  · exact hx (sq_drop (Rat.cast_ne_zero.mpr h.1) (by rw [mul_comm];exact s) (sq_map r))
  have v := sq_map (K:=ℚ_[2]) r
  rw [Rat.cast_neg] at v
  exact hn (sq_drop (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr h.1))
    (by rw [neg_mul_neg,mul_comm];exact s) v)

lemma On.dyadic_trivial (h : On 2 a) (hs : IsSquare (a:ℚ_[2])) : IsSquare a := by
  rcases h.one_of_two with g|g
  · rcases g.one_signed with u|u
    · exact u
    have v := sq_map (K:=ℚ_[2]) u
    rw [Rat.cast_neg,←neg_one_mul] at v
    exact False.elim (two_neg_one (sq_drop (Rat.cast_ne_zero.mpr h.1) v hs))
  have u : (2:ℚ_[2]).valuation = 1 := valuation_two
  have n : (a:ℚ_[2]) ≠ 0 := Rat.cast_ne_zero.mpr h.1
  have d := even_square hs
  have e : (((a*2:ℚ):ℚ_[2])).valuation % 2 = 0 := by
    rw [Padic.valuation_ratCast];exact g.2 2 Nat.prime_two (by decide)
  rw [Rat.cast_mul,Rat.cast_ofNat,Padic.valuation_mul n (by norm_num)] at e
  omega

theorem On.dyadic (h : On 2 a) (hp : p%8 = 3 ∨ p%8 = 5)
    (hs : IsSquare (a:ℚ_[2]) ∨ IsSquare ((a:ℚ_[2]) * -(2*p))) : IsSquare a := by
  rcases hs with s|s
  · exact h.dyadic_trivial s
  exfalso
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have pn : (p:ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases h.one_of_two with g|g
  · have u : ¬ IsSquare ((2:ℚ_[2])*p) := by
      intro v
      have e := even_square v
      rw [Padic.valuation_mul (by norm_num) pn,unit_odd ho,valuation_two] at e
      norm_num at e
    have v : ¬ IsSquare (-((2:ℚ_[2])*p)) := by
      intro v
      have e := even_square v
      rw [neg_val,Padic.valuation_mul (by norm_num) pn,unit_odd ho,valuation_two] at e
      norm_num at e
    exact g.exclude_pm v (by rw [neg_neg];exact u) s
  obtain ⟨u,v⟩ := mod_eight hp
  apply g.exclude_pm v (by rw [neg_neg];exact u)
  rw [Rat.cast_mul,Rat.cast_ofNat,mul_assoc,mul_neg]
  exact s

#print axioms nonresidue_two
#print axioms On.dyadic
end FourSelmer.Local
