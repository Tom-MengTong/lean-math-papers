module

public import CasselsArithmetic.ConclusionValues
public import CasselsArithmetic.StatementEach

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Conclusion
open Primes CasselsRelations.Frame Atlas Statement MainResult Module LinearMap
variable {I : Type} [Fintype I] {x y : I → ℤ} {d : ℕ}
    (h : Paper.Input x y d) (j : I)
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 86000
local notation "O" => Paper.old h
local notation "L" => Paper.setup h j
local notation "U" => I → F
local notation "R" => Paper.rows x y

theorem membership (T : ℕ → Prop) (u : U) :
    u ∈ across h j T ↔ ∀ m (a : Admissible O m),
      T (finrank F (V (twist L a))) → Holds (twist L a) u := by
  simp only [mem_across,holds_iff,Statement.kernel]

/-- The test on every admissible twist, evaluated by summing the
individual Q/Z-valued cochain readings over the selected curves. -/
theorem universal (u : U) :
    (∀ m (a : Admissible O m), Holds (twist L a) u) ↔
      SquareTest.last R Paper.five u := by
  rw [← (Statement.tests h u).2.2,← (Statement.intersections h j).2.2,membership]
  simp

def Only (k : ℕ) (u : U) : Prop :=
  ∀ m (a : Admissible O m), finrank F (V (twist L a)) = k → Holds (twist L a) u

def Fail (k : ℕ) (u : U) : Set ℕ :=
  {m | ∃ a : Admissible O m, finrank F (V (twist L a)) = k ∧
    ∃ x y z, Values (twist L a) x y z ∧ ∑ i : Trace.Pick u, z i.val ≠ 0}

theorem exceptions (k : ℕ) (u : U) : Fail h j k u = Statement.detects h j k u := by
  ext
  simp only [Fail,Statement.detects,Set.mem_ofPred_eq,obstruction]

/-- A relation on all pure planes needs just the even support, norm
and quadratic field tests. Every failure occurs infinitely often. -/
theorem planes (u : U) :
    (Only h j 2 u ↔ SquareTest.middle R Paper.five u) ∧
    (¬ SquareTest.middle R Paper.five u → (Fail h j 2 u).Infinite) := by
  rw [exceptions,← (Statement.tests h u).2.1]
  refine ⟨?_, (Statement.witnesses h j u).1⟩
  rw [← (Statement.intersections h j).1,membership]
  rfl

/-- The full squareclass criterion holds at every fixed even dimension
at least four. For each excluded coefficient there are infinitely many
integer twists with a nonzero sum of local invariants. -/
theorem fixed_dimension (u : U) {k : ℕ} (p : Even k) (q : 4 ≤ k) :
    (Only h j k u ↔ SquareTest.last R Paper.five u) ∧
    (¬ SquareTest.last R Paper.five u → (Fail h j k u).Infinite) := by
  rw [exceptions,← (Statement.tests h u).2.2]
  refine ⟨?_, (Statement.every h j p q).2 u⟩
  rw [← (Statement.every h j p q).1,membership]
  rfl

end Conclusion
end
end CasselsRelations.Arith
