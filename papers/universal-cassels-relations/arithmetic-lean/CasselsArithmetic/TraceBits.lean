module

public import CasselsArithmetic.MixedTriangular
public import CasselsArithmetic.BlockRows

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

/-- Valuation parity. The value at zero is never used for factorization. -/
def parity (p : ℕ) (a : ℤ) : F := (a.natAbs.factorization p : F)

theorem mult {a b : ℤ} (p : ℕ) (u : a ≠ 0) (v : b ≠ 0) :
    parity p (a*b) = parity p a + parity p b := by
  unfold parity
  rw [Int.natAbs_mul,Nat.factorization_mul (Int.natAbs_ne_zero.mpr u)
    (Int.natAbs_ne_zero.mpr v),Finsupp.add_apply,Nat.cast_add]

theorem sum {f : J → ℤ} (p : ℕ) (n : ∀ i, f i ≠ 0) :
    parity p (∏ i, f i) = ∑ i, parity p (f i) := by
  unfold parity
  rw [Int.natAbs_prod,Nat.factorization_prod
    (fun i _ => Int.natAbs_ne_zero.mpr (n i)), Finsupp.finsetSum_apply,Nat.cast_sum]

theorem square (p : ℕ) (z : ℤ) : parity p (z^2) = 0 := by
  by_cases e : z = 0
  · simp [e,parity]
  rw [sq,mult p e e,twice]

theorem zero_of_coprime {p : ℕ} {z : ℤ} (pr : p.Prime) (e : p.Coprime z.natAbs) :
    parity p z = 0 := by
  rw [parity,Nat.factorization_eq_zero_of_not_dvd (pr.coprime_iff_not_dvd.mp e),Nat.cast_zero]

theorem prime_bit {p l : ℕ} (pr : p.Prime) (lr : l.Prime) :
    parity p l = if p = l then 1 else 0 := by
  by_cases q : p = l
  · subst p
    simp [parity,lr.factorization_self]
  rw [ite_eq_right q,zero_of_coprime pr]
  simpa using (Nat.coprime_primes pr lr).mpr q

theorem square_of_all {z : ℤ} (n : 0 < z) (h : ∀ p, p.Prime → parity p z = 0) :
    ∃ a : ℤ, z = a^2 := by
  have f (p : z.natAbs.primeFactors) :
      Even (z.natAbs.factorization p.val) := by
    have w := h p (Nat.mem_primeFactors.mp p.property).1
    have q := congrArg ZMod.val w
    rw [parity,ZMod.val_natCast,ZMod.val_zero] at q
    exact Nat.even_iff.mpr q
  choose k hk using f
  have e : z.natAbs = (∏ p : z.natAbs.primeFactors, (p.val:ℕ)^k p)^2 := by
    calc
      _ = ∏ p : z.natAbs.primeFactors, (p.val:ℕ)^z.natAbs.factorization p.val :=
        Nat.prod_primeFactors_coe_pow_factorization (Int.natAbs_ne_zero.mpr n.ne')
      _ = _ := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun p _ => by rw [hk,pow_add,sq (_ ^ _)]
  refine ⟨((∏ p : z.natAbs.primeFactors, (p.val:ℕ)^k p):ℕ),?_⟩
  have t := congrArg (fun u : ℕ => (u:ℤ)) e
  rwa [Int.natCast_natAbs,abs_of_pos n,Nat.cast_pow] at t

theorem congruent_square {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (e : ∀ p : ℕ, p.Prime → parity p x = parity p y) :
    ∃ a : ℤ, x*y = a^2 := by
  apply square_of_all (mul_pos hx hy)
  intro p pr
  rw [mult p hx.ne' hy.ne',e p pr,twice]

theorem padic (p : ℕ) [Fact p.Prime] (z : ℤ) :
    (↑((z:ℚ_[p]).valuation) : F) = parity p z := by
  have q := Fact.out (p := p.Prime)
  rw [parity,Nat.factorization_def _ q]
  rcases le_total 0 z with h|h
  · have e : (z:ℚ_[p]) = (z.natAbs:ℚ_[p]) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
    rw [e,Padic.valuation_natCast,Int.cast_natCast]
  have e : (z:ℚ_[p]) = -(z.natAbs:ℚ_[p]) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,neg_neg]
  have v (a : ℚ_[p]) : (-a).valuation = a.valuation := by
    have f := congrArg Padic.valuation (neg_sq a)
    rw [Padic.valuation_pow,Padic.valuation_pow] at f
    omega
  rw [e,v,Padic.valuation_natCast,Int.cast_natCast]

end Trace
end
end CasselsRelations.Arith
