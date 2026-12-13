import PrimeGaps07998.Compute

/-! Small, disjoint blocks for the kernel computations. All integer
comparisons below have a separate mathematical interpretation. -/
namespace PrimeGaps.Fourier.Cert
open Finset

theorem nsum_eq (f : ℕ → ℕ) (n : ℕ) : nsum f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => rw [nsum,ih,sum_range_succ]

theorem isum_eq (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,ih,sum_range_succ]

theorem allBelow_eq (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true,ih]
    exact Nat.forall_lt_succ_right.symm

def PhaseBatch (a m : ℕ) := allBelow (fun k => matchPhase (a+k)) m = true

theorem PhaseBatch.merge {a m n : ℕ} (h : PhaseBatch a m) (g : PhaseBatch (a+m) n) :
    PhaseBatch a (m+n) := by
  simp only [PhaseBatch,allBelow_eq] at *
  intro k hk
  by_cases hl : k < m
  · exact h k hl
  · have he := g (k-m) (by omega)
    rwa [show a+m+(k-m)=a+k by omega] at he

def Bill (a m u : ℕ) := nsum (fun k => checkCell (a+k)) m * 10^9 ≤ u * cap

theorem Bill.merge {a m n u v : ℕ} (h : Bill a m u) (g : Bill (a+m) n v) :
    Bill a (m+n) (u+v) := by
  simp only [Bill,nsum_eq] at *
  rw [sum_range_add,Nat.add_mul,Nat.add_mul u]
  simpa only [Nat.add_assoc] using Nat.add_le_add h g

end PrimeGaps.Fourier.Cert
