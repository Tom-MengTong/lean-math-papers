import ShortPrimitive
import Mathlib.Algebra.Field.ZMod

/-! On the prime factors of the right-hand norm, primitivity forces
exactly one branch to vanish modulo the prime. This identifies the
finite correction even when the content is not coprime to U. -/
namespace FourSelmer.Short
variable {A U p : ℕ} {d : Local A U} (a : Reduced d)

namespace Reduced
lemma not_both (p : ℕ) (pp : p.Prime) (hx : (p:ℤ) ∣ a.x) (hy : (p:ℤ) ∣ a.y) :
    False := by
  have h : (p:ℤ)^2 ∣ (U:ℤ)*(a.z:ℤ)^2 := by
    rw [←a.eq]
    exact dvd_sub (pow_dvd_pow_of_dvd hx _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy _) _)
  have hn : p^2 ∣ U*a.z^2 := by exact_mod_cast h
  have hd := a.prim p pp hx hy
  have hpz := pp.coprime_iff_not_dvd.mpr hd
  have hu := (hpz.pow 2 2).dvd_of_dvd_mul_right hn
  exact Nat.squarefree_iff_prime_squarefree.mp d.freeU p pp (by rwa [sq] at hu)

lemma norm_mod (p : ℕ) : (a.x:ZMod p)^2 - (A:ZMod p)*(a.y:ZMod p)^2 = (U:ZMod p)*(a.z:ZMod p)^2 := by
  have he := congrArg (fun x : ℤ => (x:ZMod p)) a.eq
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow] using he

lemma modU (hp : p ∈ U.primeFactors) : (a.x:ZMod p)^2 = (A:ZMod p)*(a.y:ZMod p)^2 := by
  have h := a.norm_mod p
  rw [(CharP.cast_eq_zero_iff (ZMod p) p U).mpr (Nat.dvd_of_mem_primeFactors hp),
    zero_mul,sub_eq_zero] at h
  exact h

lemma unitA (d : Local A U) (hp : p ∈ U.primeFactors) : (A:ZMod p) ≠ 0 := by
  intro h
  have hd := d.cop.gcd_eq_one
  have h1 := Nat.dvd_gcd ((CharP.cast_eq_zero_iff _ p A).mp h) (Nat.dvd_of_mem_primeFactors hp)
  rw [hd] at h1
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1

lemma nonzero (hp : p ∈ U.primeFactors) : (a.x:ZMod p) ≠ 0 ∧ (a.y:ZMod p) ≠ 0 := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hp'⟩
  have h := a.modU hp
  have hy : (a.y:ZMod p) ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
    exact a.not_both p hp' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (eq_zero_of_pow_eq_zero h)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  exact ⟨fun he => (mul_ne_zero (unitA d hp) (pow_ne_zero 2 hy))
    (h.symm.trans (by rw [he]; norm_num)),hy⟩

lemma two_ne (d : Local A U) (hp : p ∈ U.primeFactors) : (2:ZMod p) ≠ 0 := by
  intro h
  have hd := (Nat.coprime_two_left.mpr d.oddU).gcd_eq_one
  have h1 := Nat.dvd_gcd ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h))
    (Nat.dvd_of_mem_primeFactors hp)
  rw [hd] at h1
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1

lemma branches (hp : p ∈ U.primeFactors) {r : ZMod p} (hr : r^2 = A) :
    ((a.x:ZMod p)+r*a.y = 0 ↔ (a.x:ZMod p) ≠ r*a.y) := by
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have he := a.modU hp
  rw [← hr,← mul_pow] at he
  constructor
  · intro h hx
    rw [←hx,←two_mul] at h
    exact (mul_ne_zero (two_ne d hp) (a.nonzero hp).1) h
  · intro h
    exact eq_neg_iff_add_eq_zero.mp ((sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h)

#print axioms branches
end Reduced
end FourSelmer.Short
