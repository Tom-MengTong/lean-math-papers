import RCFinite
import LCLink
import Mathlib.Data.Nat.Factorization.Induction

/-! The rational first entry may have either sign, denominators,
and common factors with the second entry. -/
open Finset FourSelmer.NormGrid
open scoped Classical
noncomputable section
namespace FourSelmer.Place.Recip
variable {b q p n : ℕ} {x y : ℚ} {I : Finset ℕ}

lemma mul (a c : ℚ) (b p : ℕ) :
    factor (a*c) b p = factor a b p * factor c b p := by
  by_cases h : p.Prime
  · let : Fact p.Prime := ⟨h⟩
    rw [prime,prime,prime,Rat.cast_mul,H_mul]
  rw [other h,other h,other h,one_mul]

lemma div (a : ℚ) (hy : y ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    factor (a/y) b p = factor a b p * factor y b p := by
  by_cases h : p.Prime
  · let : Fact p.Prime := ⟨h⟩
    rw [prime,prime,prime,Rat.cast_div,H_div _ (by exact_mod_cast hy) (by exact_mod_cast hb)]
  rw [other h,other h,other h,one_mul]

lemma mul_right (a : ℚ) (b c p : ℕ) :
    factor a (b*c) p = factor a b p * factor a c p := by
  by_cases h : p.Prime
  · let : Fact p.Prime := ⟨h⟩
    rw [prime,prime,prime,Nat.cast_mul,H_mul_right]
  rw [other h,other h,other h,one_mul]

lemma minus (hq : q.Prime) (h8 : q%8=1) (p : ℕ) : factor (-1) q p = 1 := by
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    by_cases h : p=2
    · subst p; exact two (by norm_num) h8
    rw [prime,Rat.cast_neg,Rat.cast_one]
    by_cases e : p=q
    · subst p
      exact H_square_left (by norm_num) (Nat.cast_ne_zero.mpr hq.ne_zero)
        (Family.Residue.split_minus h8)
    exact atm_units h (by simp) (outside_unit (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp e))
  exact other hp _ _

lemma natural (hq : q.Prime) (h8 : q%8=1) (hn : n ≠ 0) :
    ∏ᶠ p : ℕ, factor n q p = 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one =>
    apply finprod_eq_one_of_forall_eq_one
    intro p
    by_cases h : p.Prime
    · let : Fact p.Prime := ⟨h⟩
      rw [Nat.cast_one,prime,Rat.cast_one]
      exact H_square_left one_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero) (by simp)
    exact other h _ _
  | prime r hr => exact primes hr hq h8
  | mul a b ha hb =>
    have ha' := left_ne_zero_of_mul hn
    have hb' := right_ne_zero_of_mul hn
    rw [Nat.cast_mul]
    simp_rw [mul]
    rw [finprod_mul_distrib (finite (by exact_mod_cast ha') hq.ne_zero)
      (finite (by exact_mod_cast hb') hq.ne_zero),ha ha',hb hb',one_mul]

lemma integer (hq : q.Prime) (h8 : q%8=1) {z : ℤ} (hz : z ≠ 0) :
    ∏ᶠ p : ℕ, factor z q p = 1 := by
  have h := natural hq h8 (Int.natAbs_ne_zero.mpr hz)
  rcases le_total 0 z with hz'|hz'
  · rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hz'] at h
    exact h
  have e : (z:ℚ) = -1*(z.natAbs:ℚ) := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos hz',Int.cast_neg,neg_one_mul,neg_neg]
  simp_rw [e,mul,minus hq h8,one_mul]
  exact h

lemma rational (hq : q.Prime) (h8 : q%8=1) (hx : x ≠ 0) :
    ∏ᶠ p : ℕ, factor x q p = 1 := by
  have hn : x.num ≠ 0 := by simp [hx]
  obtain ⟨z,k,hz,hk,rfl⟩ : ∃ z : ℤ, ∃ k : ℕ, z ≠ 0 ∧ k ≠ 0 ∧ x = z/(k:ℚ) :=
    ⟨x.num,x.den,hn,x.den_nz,(Rat.num_div_den x).symm⟩
  simp_rw [div _ (Nat.cast_ne_zero.mpr hk) hq.ne_zero]
  rw [finprod_mul_distrib (finite (by exact_mod_cast hz) hq.ne_zero)
    (finite (by exact_mod_cast hk) hq.ne_zero),integer hq h8 hz,natural hq h8 hk,one_mul]

def Allowed (I : Finset ℕ) := ∀ q ∈ I, q.Prime ∧ q%8=1

lemma Allowed.nz (h : Allowed I) : modulus I ≠ 0 :=
  prod_ne_zero_iff.mpr fun q hq => (h q hq).1.ne_zero

lemma Allowed.minus (h : Allowed I) (p : ℕ) : factor (-1) (modulus I) p = 1 := by
  induction I using Finset.induction_on with
  | empty =>
    rw [show modulus ∅ = 1 by simp [modulus]]
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      rw [prime,Nat.cast_one,Rat.cast_neg,Rat.cast_one]
      exact H_square_right (by norm_num) one_ne_zero (by simp)
    exact other hp _ _
  | @insert q I hn ih =>
    have e := h _ (mem_insert_self _ _)
    rw [show modulus (insert q I) = q * modulus I from prod_insert hn,mul_right,
      Recip.minus e.1 e.2,one_mul]
    exact ih fun _ ha => h _ (mem_insert_of_mem ha)

theorem law (h : Allowed I) (hx : x ≠ 0) : ∏ᶠ p : ℕ, factor x (modulus I) p = 1 := by
  induction I using Finset.induction_on with
  | empty =>
    apply finprod_eq_one_of_forall_eq_one
    intro p
    rw [show modulus ∅ = 1 by simp [modulus]]
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      rw [prime,Nat.cast_one]
      exact H_square_right (by exact_mod_cast hx) one_ne_zero (by simp)
    exact other hp _ _
  | @insert q I hn ih =>
    have e := h _ (mem_insert_self _ _)
    have g : Allowed I := fun _ ha => h _ (mem_insert_of_mem ha)
    rw [show modulus (insert q I) = q * modulus I from prod_insert hn]
    simp_rw [mul_right]
    rw [finprod_mul_distrib (finite hx e.1.ne_zero) (finite hx g.nz),
      rational e.1 e.2 hx,ih g,one_mul]

#print axioms law
end FourSelmer.Place.Recip
