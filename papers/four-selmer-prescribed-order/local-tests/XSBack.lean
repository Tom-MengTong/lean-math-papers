import XDRatio
import DyadicInput

/-! Every twist divisor splits at every old prime, in both signs of
the family. The dyadic assertion uses the stronger pool restriction. -/
namespace FourSelmer.Local
variable {p N D L K q r : ℕ} {U V a b c : ℚ}

lemma eight_square (h : q%8=1) : IsSquare (q:ℚ_[2]) := by
  have hn : (q:ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Units.isSquare_coe_iff.mpr (target_square h (u:=Units.mk0 _ hn) rfl)

namespace SplitRow
variable (g : SplitRow p N D L K U V) [f : Fact r.Prime] (e : r ∣ 2*L*K)
include g e

lemma old_out : ¬ r ∣ D := f.out.coprime_iff_not_dvd.mp (g.old.symm.of_dvd_left e)

lemma reciprocal (hq : q ∈ D.primeFactors) : IsSquare (q:ℚ_[r]) := by
  have he := g.pool q hq
  by_cases ht : r = 2
  · subst r
    exact eight_square he
  have h := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨h⟩
  have qr : ¬ q ∣ r := fun d => g.outer_old h (Nat.mem_primeFactors.mp hq).2.1 (d.trans e)
  have rq : ¬ r ∣ q := fun d => g.old_out e (d.trans (Nat.mem_primeFactors.mp hq).2.1)
  rw [nat_symbol ht rq,jacobiSym.quadratic_reciprocity_one_mod_four
    (by omega : q%4=1) (f.out.odd_of_ne_two ht)]
  exact (nat_symbol (by omega) qr).mp (g.common q hq r f.out e)

lemma old_cut (a : ℚ) : IsSquare (modulus (cut D a):ℚ_[r]) :=
  modulus_square fun _ hq => g.reciprocal e (cut_sub D a hq)

lemma old_twist : IsSquare (D:ℚ_[r]) := by
  have t := modulus_square (T:=D.primeFactors) (q:=r) (fun _ h => g.reciprocal e h)
  rwa [show modulus D.primeFactors = D from Nat.prod_primeFactors_of_squarefree g.sf] at t

lemma old_iff (a : ℚ) :
    IsSquare ((strip D a):ℚ_[r]) ↔ IsSquare (a:ℚ_[r]) := by
  rw [strip,Rat.cast_mul,Rat.cast_natCast]
  have sq := g.old_cut e a
  exact ⟨fun h => sq_drop (Nat.cast_ne_zero.mpr (cut_free _ _).ne_zero) h sq,fun h => h.mul sq⟩

#print axioms reciprocal
#print axioms old_iff
end SplitRow
end FourSelmer.Local
