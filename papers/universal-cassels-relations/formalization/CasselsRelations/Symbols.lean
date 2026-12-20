module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import CasselsRelations.Separation

@[expose] public section

/-! Nonsquare bits for rational integers. We use multiplicativity only
on units. The prime in the denominator is the first argument. -/
namespace CasselsRelations.Primes
noncomputable section
open Classical

def nb (p x : ℕ) : F := if IsSquare (x : ZMod p) then 0 else 1

def eps (p : ℕ) : F := if p % 4 = 3 then 1 else 0

theorem binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide

theorem nb_zero {p x : ℕ} : nb p x = 0 ↔ IsSquare (x : ZMod p) := by
  unfold nb
  split <;> simp_all

theorem nb_one {p x : ℕ} : nb p x = 1 ↔ ¬IsSquare (x : ZMod p) := by
  unfold nb
  split <;> simp_all

theorem nb_congr {p x y : ℕ} (h : x ≡ y [MOD p]) : nb p x = nb p y := by
  rw [nb,nb,(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]

theorem nz {p x : ℕ} (pr : p.Prime) (h : p.Coprime x) : (x : ZMod p) ≠ 0 :=
  fun e => pr.coprime_iff_not_dvd.mp h ((ZMod.natCast_eq_zero_iff _ _).mp e)

def sign (a : F) : ℤ := if a = 0 then 1 else -1

theorem sign_inj : Function.Injective sign := by
  intro a b
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;> decide

theorem sign_add (a b : F) : sign (a+b) = sign a * sign b := by
  revert a b; decide

theorem sign_nb {p x : ℕ} [pr : Fact p.Prime] (h : p.Coprime x) :
    sign (nb p x) = legendreSym p x := by
  unfold sign
  split
  · exact ((legendreSym.eq_one_iff' p (nz pr.out h)).mpr (nb_zero.mp ‹_›)).symm
  · exact ((legendreSym.eq_neg_one_iff' p).mpr (mt nb_zero.mpr ‹_›)).symm

theorem nb_mul {p x y : ℕ} (pr : p.Prime) (hx : p.Coprime x) (hy : p.Coprime y) :
    nb p (x*y) = nb p x + nb p y := by
  let _ : Fact p.Prime := ⟨pr⟩
  apply sign_inj
  rw [sign_add,sign_nb hx, sign_nb hy,sign_nb (Nat.coprime_mul_iff_right.mpr ⟨hx,hy⟩),
    Nat.cast_mul,legendreSym.mul]

theorem eps_neg {p : ℕ} (pr : p.Prime) :
    eps p = 0 ↔ IsSquare (-1 : ZMod p) := by
  let _ : Fact p.Prime := ⟨pr⟩
  rw [ZMod.exists_sq_eq_neg_one_iff]
  unfold eps
  split <;> simp_all

theorem reciprocity {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (hp : 2 < p) (hq : 2 < q) (ne : p ≠ q) :
    nb q p = eps p * eps q + nb p q := by
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Fact q.Prime := ⟨pq⟩
  have co := (Nat.coprime_primes pp pq).mpr ne
  have op := pp.eq_two_or_odd.resolve_left (by omega)
  have oq := pq.eq_two_or_odd.resolve_left (by omega)
  apply sign_inj
  rw [sign_add,sign_nb co,sign_nb co.symm]
  by_cases a : p % 4 = 3
  · by_cases b : q % 4 = 3
    · rw [legendreSym.quadratic_reciprocity_three_mod_four a b]
      simp [eps,a,b,sign]
    · rw [legendreSym.quadratic_reciprocity_one_mod_four
        (show q%4=1 by omega) (show p ≠ 2 by omega)]
      simp [eps,b,sign]
  · rw [legendreSym.quadratic_reciprocity_one_mod_four
      (show p%4=1 by omega) (show q ≠ 2 by omega)]
    simp [eps,a,sign]

theorem residue {p : ℕ} (pr : p.Prime) (hp : 2 < p) (b : F) :
    ∃ a : ℕ, a.Coprime p ∧ nb p a = b := by
  let _ : Fact p.Prime := ⟨pr⟩
  rcases binary b with rfl|rfl
  · exact ⟨1, Nat.coprime_one_left p, nb_zero.mpr (by simp)⟩
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; omega)
  have h : ¬ IsSquare (a.val : ZMod p) := by rwa [ZMod.natCast_zmod_val]
  refine ⟨a.val,(pr.coprime_iff_not_dvd.mpr ?_).symm,nb_one.mpr h⟩
  intro dvd
  exact h (by rw [(ZMod.natCast_eq_zero_iff _ _).mpr dvd]; exact IsSquare.zero)

theorem coprime_congr {m a b : ℕ} (h : a ≡ b [MOD m]) (u : b.Coprime m) :
    a.Coprime m := h.gcd_eq.trans u

theorem inverse {m a : ℕ} (hm : m ≠ 0) (ha : a.Coprime m) :
    ∃ b, b.Coprime m ∧ a*b ≡ 1 [MOD m] := by
  let _ : NeZero m := ⟨hm⟩
  let b := ((a : ZMod m)⁻¹).val
  have h : a*b ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
    simp only [b,ZMod.natCast_zmod_val,ZMod.coe_mul_inv_eq_one _ ha]
  exact ⟨b,Nat.coprime_of_mul_modEq_one a (by rwa [mul_comm]),h⟩

end
end CasselsRelations.Primes
