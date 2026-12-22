import WeilPrime
import Sieve
import Interval

open RML.ExpSum.Weil

theorem primeInput (p : ℕ) [Fact p.Prime] (m n : ZMod p) (hm : m ≠ 0) (hn : n ≠ 0) :
    ‖weilKloostermanPrime p m n‖ ≤ 2 * Real.sqrt p :=
  weil1948_bound p m n hm hn

open Finset
theorem sieveInput (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 0 < M → 0 < N → ∀ a : ℕ → ℂ,
      ∑ m ∈ (Icc 1 M).filter (fun m => Odd m ∧ Squarefree m),
          ‖∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n),
              a n * ((jacobiSym (n : ℤ) m : ℤ) : ℂ)‖ ^ 2 ≤
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) *
          ∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n), ‖a n‖ ^ 2 :=
  QuadraticLargeSieve.quadratic_large_sieve ε hε

#print axioms primeInput
#print axioms sieveInput
#check atQuarter
#print axioms atQuarter
#check intervalInput
#print axioms intervalInput
