module

public import CasselsArithmetic.StatementAcross

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Statement
open Primes CasselsRelations.Frame Atlas MainResult Module LinearMap
variable {I : Type} [Fintype I] {x y : I → ℤ} {d : ℕ}
    (h : Paper.Input x y d) (j : I)
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
local notation "O" => Paper.old h
local notation "A₀" => Trace.flag (Paper.old h) (Paper.rows x y)
local notation "L" => Paper.setup h j
local notation "U" => I → F

/-- The three intrinsic square tests determine the flag of subspaces. -/
theorem tests (u : U) :
    (u ∈ (A₀).J ↔ SquareTest.norms (Paper.rows x y) u) ∧
    (u ∈ (A₀).J₀ ↔ SquareTest.middle (Paper.rows x y) Paper.five u) ∧
    (u ∈ (A₀).J₁ ↔ SquareTest.last (Paper.rows x y) Paper.five u) := by
  let c := fun i => Paper.certified (h.row_ok i)
  exact ⟨SquareTest.first_iff c (Paper.cover h) u,
    SquareTest.middle_iff Paper.five_sq c (Paper.cover h) u,
    SquareTest.last_iff Paper.five_sq c (Paper.cover h) u⟩

/-- Theorem 1.1, as equalities of submodules. The reference index
is arbitrary and the quantifiers run over all admissible twists. -/
theorem intersections :
    across h j (fun n => n = 2) = (A₀).J₀ ∧
    across h j (fun n => n = 2 ∨ n = 4) = (A₀).J₁ ∧
    across h j (fun _ => True) = (A₀).J₁ := by
  refine ⟨Submodule.ext fun u => (fixed h j 2 u).trans (MainResult.classification L u).1,?_,?_⟩
  · apply Submodule.ext
    intro u
    rw [← (MainResult.classification L u).2.1,← fixed,← fixed,mem_across,mem_across,mem_across]
    exact ⟨fun f => ⟨fun m a t => f m a (.inl t),fun m a t => f m a (.inr t)⟩,
      fun ⟨g,k⟩ m a t => t.elim (g m a) (k m a)⟩
  · apply Submodule.ext
    intro u
    rw [mem_across,← (MainResult.classification L u).2.2]
    simp

/-- Every failed test has infinitely many witnesses in its first
detecting dimension. -/
theorem witnesses (u : U) :
    (u ∉ (A₀).J₀ → (detects h j 2 u).Infinite) ∧
    (u ∈ (A₀).J₀ → u ∉ (A₀).J₁ → (detects h j 4 u).Infinite) := by
  rw [failures,failures]
  exact ⟨MainResult.two L u, MainResult.four L u⟩

end Statement
end
end CasselsRelations.Arith
