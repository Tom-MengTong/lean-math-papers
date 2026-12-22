import PointProduct
import MixedRamSign

/-! Rational Hilbert reciprocity for a second entry supported at
primes 1 modulo 8. The archimedean place is trivial by positivity.
We first prove the case of two primes. -/
open Finset FourSelmer.NormGrid
open scoped Classical
noncomputable section
namespace FourSelmer.Place.Recip
variable {q b p r : ℕ} {x y : ℚ}

def factor (x : ℚ) (b p : ℕ) : ℂ :=
  if h : p.Prime then
    let : Fact p.Prime := ⟨h⟩
    H p x b
  else 1

lemma prime [f : Fact p.Prime] (x : ℚ) (b : ℕ) : factor x b p = H p x b :=
  dite_eq_left f.out

lemma other (hp : ¬p.Prime) (x : ℚ) (b : ℕ) : factor x b p = 1 := dite_eq_right hp

lemma two (hx : x ≠ 0) (h8 : b%8=1) : factor x b 2 = 1 := by
  have hb : (b:ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [prime]
  exact H_square_right (by exact_mod_cast hx) hb
    (Units.isSquare_coe_iff.mpr (FourSelmer.Local.target_square h8 (u:=Units.mk0 _ hb) rfl))

lemma finite (hx : x ≠ 0) (hb : b ≠ 0) : (factor x b).HasFiniteMulSupport := by
  refine (Set.finite_Iic (x.den + x.num.natAbs + b + 2)).subset ?_
  intro p h
  by_contra he
  have hi := lt_of_not_ge (show ¬p ≤ x.den + x.num.natAbs + b + 2 from he)
  apply h
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [prime]
    exact atm_units (by omega) (rat_unit hx (by omega) (by omega)) (large_unit hb (by omega))
  exact other hp _ _

lemma at_prime [hq : Fact q.Prime] (h8 : q%8=1) (hr : r.Prime) (ne : r ≠ q) :
    factor r q q = factor r q r := by
  let : Fact r.Prime := ⟨hr⟩
  have h : ¬q ∣ r := fun e => ne ((Nat.prime_dvd_prime_iff_eq hq.out hr).mp e).symm
  rw [prime,Rat.cast_natCast,H_target_nat (by omega) h]
  by_cases he : r=2
  · subst r
    rw [two (by norm_num) h8,jac_two h8]
  have h' : ¬ r ∣ q := fun e => ne ((Nat.prime_dvd_prime_iff_eq hr hq.out).mp e)
  rw [prime,Rat.cast_natCast,H_free he (by omega) h' hr.squarefree,ite_eq_left]
  exact Nat.mem_primeFactors.mpr ⟨hr,dvd_refl _,hr.ne_zero⟩

lemma loop [hq : Fact q.Prime] (h8 : q%8=1) : factor q q q = 1 := by
  have h : ¬q ∣ 2 := fun e => (show q ≠ 2 by omega)
    ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp e)
  have h2 : H q 2 q = 1 := by
    simpa only [Nat.cast_ofNat] using (H_target_nat (by omega) h).trans (jac_two h8)
  rw [prime,Rat.cast_natCast]
  simpa only [H_mul,h2,mul_one] using H_double_self h8

lemma primes (hr : r.Prime) (hq : q.Prime) (h8 : q%8=1) :
    ∏ᶠ p : ℕ, factor r q p = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hs : Function.mulSupport (factor r q) ⊆ (↑({r,q} : Finset ℕ) : Set ℕ) := by
    intro p h
    simp only [mem_coe,mem_insert,mem_singleton]
    by_contra! he
    apply h
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      by_cases e : p = 2
      · subst p; exact two (by exact_mod_cast hr.ne_zero) h8
      rw [prime,Rat.cast_natCast]
      exact H_units_nat e (mt (Nat.prime_dvd_prime_iff_eq hp hr).mp he.1)
        (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp he.2)
    exact other hp _ _
  rw [finprod_eq_prod_of_mulSupport_subset _ hs]
  by_cases ne : r=q
  · subst r
    simp [loop h8]
  rw [prod_insert (by simpa using ne),prod_singleton,←at_prime h8 hr ne,prime]
  exact H_self (by exact_mod_cast hr.ne_zero) (by exact_mod_cast hq.ne_zero)

#print axioms primes
end FourSelmer.Place.Recip
