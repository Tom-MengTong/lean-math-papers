import PAFixed

/-! Recover the analytic sample conditions for the complete set of
primes with a squarefree affine value. The auxiliary CRT address was
only used for a lower bound, not to thin the sample. -/
open Finset Real Filter
namespace FourSelmer.PrimeSample
noncomputable section

structure Ready (B P : Finset ℕ) (l k : ℤ) (A X : ℝ) : Prop where
  affine : AffineSample B P l k A X
  low_p : ∀ p ∈ P, X ≤ A*p
  low_n : ∀ p ∈ P, X ≤ A*affineValue l k p
  ne : k ≠ 0
  slope : (l.natAbs:ℝ) ≤ A
  shift : (k.natAbs:ℝ) ≤ A*X
  factors : ∀ q : ℕ, q.Prime → q ∣ l.natAbs*k.natAbs → q ∣ modulus B

variable {a b c p : ℕ} {X : ℝ}

lemma control_large (B : Finset ℕ) (a : ℕ) : 4 ≤ control B a :=
  (show (4:ℝ) ≤ 2*a+4 by simp).trans (control_ge B a).2

lemma two_power_prime {q w : ℕ} (hq : q.Prime) (h : q ∣ 2^w) : q = 2 :=
  ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one

lemma Shift.factors (S : Shift a b) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ a*b) : q ∣ modulus a.primeFactors := by
  rcases hq.dvd_mul.mp hd with e|e
  · exact hit_mod (Nat.mem_primeFactors.mpr ⟨hq,e,S.pos.ne'⟩)
  obtain ⟨w,rfl⟩ := S.power
  rw [two_power_prime hq e]
  exact dvd_trans (by decide : 2 ∣ 8) (dvd_mul_right _ _)

lemma fixed_ready (S : Shift a b) (hc : c = 3 ∨ c = 5) :
    ∀ᶠ X : ℝ in atTop, Ready a.primeFactors (fixed a b c X) a b
      (control a.primeFactors a) X := by
  let A := control a.primeFactors a
  have hl : 2*(a:ℝ)+4 ≤ A := (control_ge _ _).2
  have hA : 4 ≤ A := control_large _ _
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast S.pos
  have h2 : 0 < b := S.nonzero
  have nz : (b:ℤ) ≠ 0 := by exact_mod_cast S.nonzero.ne'
  filter_upwards [fixed_size S hc,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (b:ℝ)] with X e hx hb
  have x0 : 0 ≤ X := by linarith
  have bk : (b:ℝ) ≤ A*X := by nlinarith
  have E (p) (hp : p ∈ fixed a b c X) := (fixed_mem hc).mp hp
  have lo (p) (hp : p ∈ fixed a b c X) : X ≤ A*p := by
    have h := (E p hp).2.1
    nlinarith
  refine ⟨⟨by exact_mod_cast S.pos.ne',e,fun p hp => (E _ hp).1,?_,?_,?_,?_,?_,?_⟩,
    lo,?_,nz,?_,?_,?_⟩
  · intro p hp
    change (p:ℝ) ≤ A*X
    nlinarith [(E p hp).2.2.1]
  · intro p _
    positivity
  · intro p hp
    rw [affine_nat]
    push_cast
    change (a:ℝ)*p+b ≤ A*X
    nlinarith [mul_le_mul_of_nonneg_left (E p hp).2.2.1 (Nat.cast_nonneg a)]
  · intro p hp
    rw [affine_nat]
    exact (E _ hp).2.2.2.2
  · intro p hp
    rw [affine_nat]
    have ho : Odd p := Nat.odd_iff.mpr (by have := (E _ hp).2.2.2.1; omega)
    exact (S.odd.mul ho).add_even S.even
  · intro p _ q hq
    rw [affine_nat]
    obtain ⟨u,v,_⟩ := Nat.mem_primeFactors.mp hq
    exact u.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left v (S.cop p))
  · intro p hp
    rw [affine_nat]
    exact (lo p hp).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left p S.pos).trans (Nat.le_add_right _ _)))
      (show 0 ≤ A by linarith))
  · rw [Int.natAbs_natCast]
    change (a:ℝ) ≤ A
    linarith
  · rw [Int.natAbs_natCast]
    exact bk
  · simp only [Int.natAbs_natCast]
    exact S.factors

#print axioms fixed_ready
end
end FourSelmer.PrimeSample
