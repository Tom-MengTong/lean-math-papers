import RootMatrix
import Mathlib.Data.Nat.Squarefree

namespace FourSelmer.Family

theorem fresh_prime {N d : ℕ} (hd : d ≠ 0) (hlt : d < N) (hf : Squarefree N) :
    ∃ s : ℕ, s.Prime ∧ s ∣ N ∧ ¬ s ∣ d := by
  by_contra! h
  apply hlt.not_ge
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
  apply (Nat.factorization_le_iff_dvd hf.ne_zero hd).mp
  intro s
  by_cases hp : s.Prime
  · by_cases hn : s ∣ N
    · exact le_trans (hf.natFactorization_le_one s)
        ((hp.dvd_iff_one_le_factorization hd).mp (h s hp hn))
    · simp [Nat.factorization_eq_zero_of_not_dvd hn]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma val_sign (p : ℕ) {a : ℚ} {b : ℕ} (h : a = b ∨ a = -(b : ℚ)) :
    padicValRat p a = multiplicity p b := by
  rcases h with h|h <;> simp [h]

theorem triangular {p d N l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : d ≠ 0) (hdp : d < p) (hdN : d < N) (hf : Squarefree N)
    (ho : ¬ 2 ∣ N) (hpl : ¬ p ∣ l) (hpn : ¬ p ∣ N)
    {P M : ℚ} (hP : P = ↑(l*p) ∨ P = -↑(l*p)) (hM : M = N ∨ M = -(N:ℚ)) :
    ∃ s : ℕ, s.Prime ∧ padicValRat p (-(2*(d:ℚ)*P)) = 1 ∧
      padicValRat p (2*(d:ℚ)*M) = 0 ∧ padicValRat s (2*(d:ℚ)*M) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,hs,hsn,hsd⟩ := fresh_prime hd hdN hf
  have ht : s ≠ 2 := by rintro rfl; exact ho hsn
  have hu (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬r ∣ d) :
      ¬r ∣ 2*d := fun e => (hr.dvd_mul.mp e).elim
        (fun e' => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp e')) hrd
  have hpd := hu p hp hp2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd) hdp)
  have hsd' := hu s hs ht hsd
  have h₁ : -(2*(d:ℚ)*P) = ↑(2*d*l*p) ∨ -(2*(d:ℚ)*P) = -↑(2*d*l*p) := by
    rcases hP with rfl|rfl
    · right; push_cast; ring
    · left; push_cast; ring
  have h₂ : 2*(d:ℚ)*M = ↑(2*d*N) ∨ 2*(d:ℚ)*M = -↑(2*d*N) := by
    rcases hM with rfl|rfl
    · left; push_cast; ring
    · right; push_cast; ring
  have hl : l ≠ 0 := by rintro rfl; exact hpl (dvd_zero _)
  have h0 : 2*d ≠ 0 := by positivity
  refine ⟨s,hs,?_,?_,?_⟩
  · rw [val_sign p h₁,Nat.multiplicity_eq_factorization hp,
      Nat.factorization_mul (mul_ne_zero h0 hl) hp.ne_zero,
      Finsupp.add_apply,← Nat.multiplicity_eq_factorization hp,← Nat.multiplicity_eq_factorization hp,
      multiplicity_eq_zero_of_not_dvd (fun e => (hp.dvd_mul.mp e).elim hpd hpl),
      Nat.Prime.multiplicity_self]
    norm_num
  · rw [val_sign p h₂,multiplicity_eq_zero_of_not_dvd (fun e => (hp.dvd_mul.mp e).elim hpd hpn)]
    norm_num
  · rw [val_sign s h₂,Nat.multiplicity_eq_factorization hs,
      Nat.factorization_mul h0 hf.ne_zero,
      Finsupp.add_apply,← Nat.multiplicity_eq_factorization hs,
      multiplicity_eq_zero_of_not_dvd hsd',
      Nat.factorization_eq_one_of_squarefree hf hs hsn]
    norm_num
#print axioms triangular
end FourSelmer.Family
