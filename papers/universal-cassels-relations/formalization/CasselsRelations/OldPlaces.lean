module

public import CasselsRelations.Fresh
public import Mathlib.NumberTheory.Padics.Hensel

@[expose] public section
/-! The multiplier is a square at all old places, including at two.
Using 4p in the modulus gives the strict Hensel inequality at 1
even when the derivative 2 fails to be a unit. -/
namespace CasselsRelations.Primes
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem padic_square {m : ℕ} (h : m ≡ 1 [MOD 4*p]) : IsSquare (m : ℤ_[p]) := by
  obtain ⟨k,hk⟩ := h.dvd
  have d : (1 : ℤ_[p]) - (m : ℤ_[p]) = (2 : ℤ_[p]) ^ 2 * ((↑p * k : ℤ) : ℤ_[p]) := by
    have e := congrArg (fun z : ℤ => (z : ℤ_[p])) hk
    push_cast at e ⊢
    rw [e]
    ring
  have u : ‖((↑p * k : ℤ) : ℤ_[p])‖ < 1 :=
    (PadicInt.norm_int_lt_one_iff_dvd _).mpr (dvd_mul_right _ _)
  let f : ℤ_[p][X] := X ^ 2 - C (m : ℤ_[p])
  have hsmall : ‖aeval (1 : ℤ_[p]) f‖ < ‖aeval (1 : ℤ_[p]) f.derivative‖ ^ 2 := by
    simp [f]
    rw [d,norm_mul,norm_pow,one_add_one_eq_two]
    have hp : 0 < ‖(2 : ℤ_[p])‖ := norm_pos_iff.mpr (by norm_num)
    exact mul_lt_of_lt_one_right (pow_pos hp 2) u
  obtain ⟨x,hx,_⟩ := hensels_lemma hsmall
  have r : x^2 - m = 0 := by simpa [f] using hx
  exact ⟨x, by rw [← sq,sub_eq_zero.mp r]⟩

variable {N b : ℕ} {S : Finset ℕ}

theorem Batch.square_at (s : Batch N b S) (e : 8 ∣ N) (d : p ∣ N) :
    IsSquare ((∏ l ∈ S, l : ℕ) : ℚ_[p]) := by
  have a : 4*p ∣ N := by
    rcases (Fact.out : Nat.Prime p).eq_two_or_odd with h|h
    · rwa [h]
    have co : (4 : ℕ).Coprime p := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h)).pow_left 2
    exact co.mul_dvd_of_dvd_of_dvd (dvd_trans (by decide : 4 ∣ 8) e) d
  obtain ⟨x,hx⟩ := padic_square (s.fixed.of_dvd a)
  exact ⟨(x : ℚ_[p]), by rw [← PadicInt.coe_natCast, hx,PadicInt.coe_mul]⟩

theorem Batch.real_square (s : Batch N b S) :
    IsSquare ((∏ l ∈ S, l : ℕ) : ℝ) :=
  Real.isSquare_iff.mpr (le_of_lt (by exact_mod_cast s.pos))

/-- The two twists have square ratio at every old place. -/
structure FixedPlaces (N m : ℕ) : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], p ∣ N → IsSquare (m : ℚ_[p])
  real : IsSquare (m : ℝ)

theorem Batch.old_places (s : Batch N b S) (e : 8 ∣ N) :
    FixedPlaces N (∏ l ∈ S, l) :=
  ⟨fun _ _ d => s.square_at e d, s.real_square⟩

end CasselsRelations.Primes
