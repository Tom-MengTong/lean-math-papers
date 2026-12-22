import NYUnit
import NQIntegers

/-! Equality at all places of the fixed finite set, including the real
place. On the punctured line we can test the product in place of the ratio. -/
open Finset
open scoped Classical
noncomputable section
namespace FourSelmer.Sieve

def Agree (B : ℕ) (x y : ℤ) : Prop :=
  IsSquare ((x:ℝ)*y) ∧
    ∀ (p : ℕ) [Fact p.Prime], p ∣ B → IsSquare ((x:ℚ_[p])*y)

variable {B n m p : ℕ}

lemma keys (L : Level B) (u : n.Coprime B) (v : m.Coprime B) :
    key B n = key B m ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ B → IsSquare ((n:ℚ_[p])*m) := by
  rw [key,key,Prod.mk.injEq]
  have a := two_units (u.of_dvd_right L.even) (v.of_dvd_right L.even)
  constructor
  · rintro ⟨e,t⟩ p hp y
    by_cases g : p=2
    · subst p
      exact a.mpr e
    rw [odd_units g (u.of_dvd_right y) (v.of_dvd_right y)]
    have z := Finset.ext_iff.mp t p
    have b := Nat.mem_primeFactors.mpr ⟨hp.out,y,L.pos.ne'⟩
    simpa [b,g] using z
  · intro h
    refine ⟨a.mp (h 2 L.even),?_⟩
    ext p
    rw [mem_filter,mem_filter]
    refine and_congr_right fun d => and_congr_right fun e => ?_
    have i := Nat.mem_primeFactors.mp d
    let : Fact p.Prime := ⟨i.1⟩
    exact (odd_units e (u.of_dvd_right i.2.1) (v.of_dvd_right i.2.1)).mp (h p i.2.1)

lemma fact_iff {z : ℕ} (t : z ≠ 0) (h : p.Prime) :
    p ∣ z ↔ 0 < z.factorization p := by
  refine ⟨h.factorization_pos_of_dvd t,fun e => ?_⟩
  by_contra a
  rw [Nat.factorization_def z h,multiplicity_eq_zero_of_not_dvd a] at e
  exact (lt_irrefl 0) e

lemma valuation_test {x y : ℤ} (a : Squarefree x.natAbs) (b : Squarefree y.natAbs)
    [hp : Fact p.Prime] (t : IsSquare ((x:ℚ_[p])*y)) :
    p ∣ x.natAbs ↔ p ∣ y.natAbs := by
  have s : (x:ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_pos.mp (Nat.pos_of_ne_zero a.ne_zero))
  have u : (y:ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_pos.mp (Nat.pos_of_ne_zero b.ne_zero))
  obtain ⟨z,h⟩ := (isSquare_iff_exists_sq _).mp t
  have f := congrArg Padic.valuation h
  rw [Padic.valuation_mul s u,Padic.valuation_pow,Padic.valuation_intCast,
    Padic.valuation_intCast,padicValInt,padicValInt,
    ← Nat.factorization_def x.natAbs hp.out,← Nat.factorization_def y.natAbs hp.out] at f
  have l := (Nat.squarefree_iff_factorization_le_one a.ne_zero).mp a p
  have r := (Nat.squarefree_iff_factorization_le_one b.ne_zero).mp b p
  rw [fact_iff a.ne_zero hp.out,fact_iff b.ne_zero hp.out]
  omega

lemma agree_old {x y : ℤ} (a : Squarefree x.natAbs) (b : Squarefree y.natAbs)
    (t : Agree B x y) :
    x.natAbs.gcd B = y.natAbs.gcd B := by
  have u := a.squarefree_of_dvd (Nat.gcd_dvd_left x.natAbs B)
  have v := b.squarefree_of_dvd (Nat.gcd_dvd_left y.natAbs B)
  have z : (x.natAbs.gcd B).primeFactors = (y.natAbs.gcd B).primeFactors := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
    rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,and_iff_left u.ne_zero,and_iff_left v.ne_zero]
    refine and_congr_right fun h => ?_
    let : Fact p.Prime := ⟨h⟩
    by_cases g : p ∣ B
    · rw [valuation_test a b (t.2 p g)]
    simp [g]
  rw [← Nat.prod_primeFactors_of_squarefree u, ← Nat.prod_primeFactors_of_squarefree v,z]

#print axioms keys
#print axioms agree_old
end FourSelmer.Sieve
