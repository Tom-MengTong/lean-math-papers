import XSParameters

/-! The coprimalities used by the normalized rows follow from the
fixed slope conditions and the elementary row bounds. -/
open Finset FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.Pick
variable {p d : ℕ} {ν : Bool} {l k : ℤ} (s : RowSize l k p d)
include s

lemma RowSize.noP : ¬p ∣ l.natAbs*k.natAbs := by
  apply Local.no_pair s.prime s.lp
  intro e
  apply s.np
  have h : (p:ℤ) ∣ k := Int.natAbs_dvd_natAbs.mp (by simpa)
  have v : (p:ℤ) ∣ affineValue l k p := by
    rw [show (affineValue l k p:ℤ) = l*p+k from Int.toNat_of_nonneg s.pos.le]
    exact dvd_add (dvd_mul_left _ _) h
  exact_mod_cast v

lemma RowSize.noN (a : Application ν l k p) :
    (affineValue l k p).Coprime (l.natAbs*k.natAbs) := by
  apply Nat.coprime_of_dvd
  intro r hr hd he
  have h : (r:ℤ) ∣ l*p+k := by
    rw [←show (affineValue l k p:ℤ) = l*p+k from Int.toNat_of_nonneg s.pos.le]
    exact_mod_cast hd
  rcases hr.dvd_mul.mp he with hl|hk
  · have v : (r:ℤ) ∣ l := Int.natAbs_dvd_natAbs.mp (by simpa)
    have z := (dvd_add_right (dvd_mul_of_dvd_left v (p:ℤ))).mp h
    exact hr.coprime_iff_not_dvd.mp (a.co.of_dvd_left hl)
      (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr z)
  have v : (r:ℤ) ∣ k := Int.natAbs_dvd_natAbs.mp (by simpa)
  have z := Int.natAbs_dvd_natAbs.mpr ((dvd_add_left v).mp h)
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at z
  rcases hr.dvd_mul.mp z with t|t
  · exact hr.coprime_iff_not_dvd.mp (a.co.symm.of_dvd_left hk) t
  exact s.np ((Nat.prime_dvd_prime_iff_eq hr s.prime).mp t ▸ hd)

#print axioms RowSize.noP
#print axioms RowSize.noN
end FourSelmer.Pick
