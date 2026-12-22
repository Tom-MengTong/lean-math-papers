import PadicLift

/-! Odd denominator primes must split. A ramified prime is excluded
using squarefreeness of A, even when it is itself a target. -/
open FourSelmer.Short FourSelmer.Short.Polar FourSelmer.NormGrid
namespace FourSelmer.Place
variable {A U p : ℕ} {d : Short.Local A U} (a : Reduced d)
  [Fact p.Prime]

lemma denom_coprime (hz : p ∣ a.z) : ¬ p ∣ A := by
  intro ha
  have pp : p.Prime := Fact.out
  have hx : (p:ℤ) ∣ a.x := by
    have he := a.norm_mod p
    rw [(CharP.cast_eq_zero_iff (ZMod p) p _).mpr ha,
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hz] at he
    simp only [zero_mul,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero he)
  have hy : ¬ (p:ℤ) ∣ a.y := fun e => a.not_both _ pp hx e
  have hp2 : (p:ℤ)^2 ∣ (A:ℤ)*a.y^2 := by
    rw [show (A:ℤ)*a.y^2 = a.x^2-U*(a.z:ℤ)^2 from by rw [←a.eq]; ring]
    exact dvd_sub (pow_dvd_pow_of_dvd hx _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by exact_mod_cast hz) _) _)
  have hd : p^2 ∣ A*a.y.natAbs^2 := by
    have h := Int.natAbs_dvd_natAbs.mpr hp2
    simpa [Int.natAbs_mul,Int.natAbs_pow] using h
  have hcop := pp.coprime_iff_not_dvd.mpr (show ¬p ∣ a.y.natAbs from
    fun h => hy (Int.natCast_dvd.mpr h))
  have he := (hcop.pow 2 2).dvd_of_dvd_mul_right hd
  exact Nat.squarefree_iff_prime_squarefree.mp d.freeA _ pp (by rwa [sq] at he)

lemma denom_split (hp : p ≠ 2) (hz : p ∣ a.z) : SplitAt A p := by
  have ha := mt (CharP.cast_eq_zero_iff (ZMod p) p A).mp (denom_coprime a hz)
  have he := a.norm_mod p
  rw [(CharP.cast_eq_zero_iff (ZMod p) p _).mpr hz,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_eq_zero] at he
  have hy : (a.y:ZMod p) ≠ 0 := fun h => together a
    (eq_zero_of_pow_eq_zero (he.trans (by simp [h]))) h
  apply split_of_root hp ha (δ := (a.x:ZMod p) / (a.y:ZMod p))
  rw [div_pow,div_eq_iff (pow_ne_zero _ hy),he]

omit [Fact p.Prime] in
lemma norm_split (d : Short.Local A U) (hp : p ∈ U.primeFactors) :
    SplitAt A p := by
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hn : p ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr d.oddU (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  exact split_of_root hn (Reduced.unitA d hp) (d.hr p hp)

#print axioms denom_split
#print axioms norm_split
end FourSelmer.Place
