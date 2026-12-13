import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
Standalone statements. This file imports only Mathlib, not the solution or
the two external proof developments. Each definition names a proposition.
None asserts it. The export check compares each body to the corresponding
theorem type, including the numeral denominators and the binding structure.
-/
set_option autoImplicit false
open Filter

namespace PaperStatement

def consecutivePrimeGaps : Prop :=
  let p : ℕ → ℝ := fun i => (Nat.nth Nat.Prime i : ℝ)
  let u := fun i => (p (i + 1) - p i) / (Real.sqrt (p i) * Real.log (p i))
  IsBoundedUnder (· ≤ ·) atTop u ∧
  limsup u atTop ≤ 7997711387038939 / 10000000000000000 ∧
  limsup u atTop < 7998 / 10000

def primeInShortInterval : Prop :=
  ∀ᶠ t : ℝ in atTop, ∃ q : ℕ, Nat.Prime q ∧ t < (q : ℝ) ∧
    (q : ℝ) ≤ t + (7998 / 10000) * Real.sqrt t * Real.log t

def eventuallyConsecutive : Prop :=
  ∀ᶠ i : ℕ in atTop,
    let a : ℝ := Nat.nth Nat.Prime i
    (Nat.nth Nat.Prime (i + 1) : ℝ) - a ≤ (7998 / 10000) * Real.sqrt a * Real.log a

end PaperStatement
