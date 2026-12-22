import XSFlip
import XSDepth

/-! The shift is a power of two in the second family. At each odd
slope prime the third class excludes the node in the middle chart. -/
namespace FourSelmer.Local
variable {p N D L K : ℕ} {U V a b c : ℚ}

lemma On.power_two (h : On (2*K) a) (e : ∃ j, K = 2^j) : On 2 a := by
  obtain ⟨j,rfl⟩ := e
  exact ⟨h.1,fun r hr he => h.2 r hr (no_pair hr he (fun z => he (hr.dvd_of_dvd_pow z)))⟩

namespace SplitRow
variable (g : SplitRow p N D L K U V)
    (w : -(U+V) = ↑(2*D*K))
include g w

omit g in
lemma at_shift (r : ℕ) [Fact r.Prime] :
    -((U:ℚ_[r])+V) = (2:ℚ_[r])*D*K := by
  rw [←Rat.cast_add,←Rat.cast_neg,w];push_cast;rfl

lemma gap_test (t : EveryTriple U V a b c)
    (hs : K = 2) (ha : On 2 (strip D a))
    (hp : (L*p)%8 = 3 ∨ (L*p)%8 = 5) (sc : IsSquare (strip D c)) :
    IsSquare (strip D a) := by
  have ho : Odd (L*p) := Nat.odd_iff.mpr (by omega)
  have z := at_shift w 2
  rw [hs,Nat.cast_ofNat,show (2:ℚ_[2])*D*2 = 2^2*D by ring] at z
  have h2 : 2 ∣ 2*L*K := twice_old
  apply g.transfer ha hp
  refine (t.at_prime 2).gap_dyadic (g.depth_U ho) ?_ ?_ ((g.old_iff h2 c).mp (sq_map sc))
  · rw [←neg_val,z,Padic.valuation_mul (by norm_num) (Nat.cast_ne_zero.mpr g.sf.ne_zero),
      Padic.valuation_pow,valuation_two,unit_odd g.odd_D]
    norm_num
  rw [z]
  exact (IsSquare.sq _).mul (g.old_twist h2)

lemma remove_slope (t : EveryTriple U V a b c)
    (hs : (L = 1 ∧ K = 2) ∨ (8 ∣ K ∧ IsSquare K))
    (hk : ∃ j, K = 2^j)
    (hb : ∀ r : ℕ, r.Prime → r ∣ L → r%8=3 ∨ r%8=5)
    (ha : On (2*L) (strip D a)) (sc : IsSquare (strip D c)) :
    On 2 (strip D a) := by
  have co : L.Coprime K := by
    obtain ⟨j,rfl⟩ := hk
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr (by
        by_contra bad
        have h := hb 2 Nat.prime_two (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
        omega)))
  apply g.eliminate_L t co ha sc
  intro r f hr e test
  have he : r ∣ 2*L*K := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e 2) K
  rw [at_shift w r,mul_assoc] at test
  rcases hs with ⟨h,_⟩ | ⟨_,⟨x,hx⟩⟩
  · rw [h] at e
    exact f.out.ne_one (Nat.eq_one_of_dvd_one e)
  have sq : IsSquare (K:ℚ_[r]) := ⟨x,by exact_mod_cast hx⟩
  have hn : (D:ℚ_[r])*K ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr g.sf.ne_zero)
    (Nat.cast_ne_zero.mpr g.shift)
  exact nonresidue_two (hb r f.out e) (sq_drop hn test ((g.old_twist he).mul sq))

#print axioms gap_test
#print axioms remove_slope
end SplitRow
end FourSelmer.Local
