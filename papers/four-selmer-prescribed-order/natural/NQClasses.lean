import NQEstimate
import Mathlib.Data.ZMod.Basic

/-! Away from the primes of the finite product B, local unit tests
are the residue modulo 8 and one square test at every odd prime of B. -/
open Finset
noncomputable section
open scoped Classical
namespace FourSelmer.Sieve

structure Level (B : ℕ) : Prop where
  sf : Squarefree B
  even : 2 ∣ B

lemma Level.pos {B : ℕ} (L : Level B) : 0 < B := Nat.pos_of_ne_zero L.sf.ne_zero
lemma Level.modulus {B : ℕ} (L : Level B) : 0 < 4*B := mul_pos (by decide) L.pos

abbrev Label := ℕ × Finset ℕ

def key (B n : ℕ) : Label :=
  (n%8,B.primeFactors.filter fun p => p ≠ 2 ∧ IsSquare (n:ZMod p))

def hit (B : ℕ) (u : Label) (n : ℕ) : Prop := n.Coprime B ∧ key B n = u

lemma mod_eight {n : ℕ} (h : n.Coprime 2) : n^2 ≡ 1 [MOD 8] := by
  have d := Nat.odd_iff.mp (Nat.coprime_two_right.mp h)
  have a : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  have v := (show n ≡ n % 8 [MOD 8] from (Nat.mod_mod _ _).symm).pow 2
  apply v.trans
  rcases a with g|g|g|g <;> rw [g] <;> decide

lemma unit_mul {R : Type} [CommMonoid R] {e : R} (h : IsUnit e) (v : R) :
    IsSquare (e^2*v) ↔ IsSquare v := by
  obtain ⟨d,a⟩ := h.exists_right_inv
  constructor
  · intro u
    have t := u.mul (IsSquare.sq d)
    rwa [show e^2*v*d^2 = v by rw [mul_right_comm,←mul_pow,a,one_pow,one_mul]] at t
  exact fun u => (IsSquare.sq e).mul u

variable {B : ℕ} (L : Level B)
include L

lemma key_congr {n m : ℕ} (d : n ≡ m [MOD 4*B]) : key B n = key B m := by
  have a : 8 ∣ 4*B := mul_dvd_mul_left 4 L.even
  refine Prod.ext (d.of_dvd a) ?_
  change B.primeFactors.filter _ = B.primeFactors.filter _
  apply filter_congr
  intro p hp
  rw [(ZMod.natCast_eq_natCast_iff n m p).2
    (d.of_dvd (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (dvd_mul_left B 4)))]

lemma key_square {e : ℕ} (h : e.Coprime B) (n : ℕ) : key B (e^2*n) = key B n := by
  have a := (mod_eight (h.of_dvd_right L.even)).mul_right n
  rw [one_mul] at a
  refine Prod.ext a ?_
  change B.primeFactors.filter _ = B.primeFactors.filter _
  apply filter_congr
  intro p hp
  have u := (ZMod.isUnit_iff_coprime e p).2 (h.of_dvd_right (Nat.dvd_of_mem_primeFactors hp))
  rw [Nat.cast_mul,Nat.cast_pow,unit_mul u]

theorem residue_rule (u : Label) : Rule B (4*B) (hit B u) := by
  refine ⟨L.modulus,?_,?_⟩
  · intro m n w
    rw [hit,hit,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
      (w.of_dvd (dvd_mul_left B 4)).gcd_eq,key_congr L w]
  intro e n
  rw [hit,hit,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0<2),and_assoc]
  exact and_congr_right fun b => by rw [key_square L b]

#print axioms residue_rule
end FourSelmer.Sieve
