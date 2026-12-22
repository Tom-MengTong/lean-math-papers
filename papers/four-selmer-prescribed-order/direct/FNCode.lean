import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.PrimeFin

/-! A finite signature for rational squareclasses with specified support.
We allow a superset of the places where the valuation is odd. -/
noncomputable section
namespace FourSelmer.Local

def primes (u : ℚ) := u.num.natAbs.primeFactors ∪ u.den.primeFactors

def bad (U V : ℚ) := primes U ∪ primes V ∪ primes (U+V)

lemma outside_primes {p : ℕ} (hp : p.Prime) {u : ℚ} (hn : u ≠ 0) (e : p ∉ primes u) :
    padicValRat p u = 0 := by
  have a : u.num.natAbs ≠ 0 := by simpa using hn
  have h : ¬p ∣ u.num.natAbs := fun h => e (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,h,a⟩))
  have k : ¬p ∣ u.den := fun k => e (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,k,u.den_nz⟩))
  rw [padicValRat_def,padicValInt,multiplicity_eq_zero_of_not_dvd h,multiplicity_eq_zero_of_not_dvd k]
  simp

abbrev Code (S : Finset ℕ) := Bool × (↥S → Bool)

def code (S : Finset ℕ) (a : ℚ) : Code S :=
  (decide (0 ≤ a),fun p => decide (padicValRat p.val a % 2 = 1))

def Small (S : Finset ℕ) (a : ℚ) : Prop :=
  a ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p a % 2 = 0

variable {S : Finset ℕ} {a b : ℚ}

lemma code_like (ha : Small S a) (hb : Small S b) (e : code S a = code S b) :
    ∃ u, b = a*u^2 := by
  have sign : 0 ≤ a ↔ 0 ≤ b := by simpa [code] using congrArg Prod.fst e
  have hs : IsSquare (b/a) := by
    apply Rat.isSquare_iff_even_factorization.mpr
    constructor
    · by_cases h : 0 ≤ a
      · exact div_nonneg (sign.mp h) h
      · rw [← neg_div_neg_eq]
        exact div_nonneg (neg_nonneg.mpr (le_of_not_ge (mt sign.mpr h))) (neg_nonneg.mpr (le_of_not_ge h))
    · intro p hp
      let _ : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.div hb.1 ha.1,Int.even_iff]
      by_cases h : p ∈ S
      · have same : padicValRat p a % 2 = 1 ↔ padicValRat p b % 2 = 1 := by
          simpa [code] using congrArg (fun x : Code S => x.2 ⟨p,h⟩) e
        omega
      · have := ha.2 p hp h
        have := hb.2 p hp h
        omega
  obtain ⟨x,hx⟩ := hs
  exact ⟨x,by rw [sq,mul_comm a]; exact (div_eq_iff ha.1).mp hx⟩

#print axioms code_like
end FourSelmer.Local
