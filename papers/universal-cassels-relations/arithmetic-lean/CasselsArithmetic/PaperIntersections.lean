module

public import CasselsArithmetic.PaperInstalled

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Paper
open Primes CasselsRelations.Frame Blocks42 Atlas MainResult Module
variable {I : Type} [Fintype I] {x y : I → ℤ} {d D : ℕ}
    (h : Input x y d) (j : I)
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 60000

local notation "R" => rows x y
local notation "O" => old h
local notation "U" => I → F
local notation "A₀" => Trace.flag (old h) (rows x y)

local notation "L" => setup h j

/-- Theorem 1.1 with intrinsic square tests, and infinitely many
witnesses in the first detecting dimension for each failed relation. -/
theorem intersections (u : U) :
    (Failures L 2 u = ∅ ↔ SquareTest.middle R five u) ∧
    (Failures L 2 u = ∅ ∧ Failures L 4 u = ∅ ↔ SquareTest.last R five u) ∧
    ((∀ m (a : Admissible O m), Rel (twist L a) u) ↔ SquareTest.last R five u) ∧
    (¬SquareTest.middle R five u → (Failures L 2 u).Infinite) ∧
    (SquareTest.middle R five u → ¬SquareTest.last R five u → (Failures L 4 u).Infinite) :=
  products L u

/-- First part of Theorem 1.2, with a single common twist at each witness. -/
theorem one_twist {n r : ℕ} (le : r ≤ n) (ev : Even (n-r))
    (a₁ : finrank F (I → F) - finrank F (A₀).J ≤ n.choose 2)
    (a₂ : finrank F (A₀).J - finrank F (A₀).J₀ ≤ n*r)
    (a₃ : finrank F (A₀).J₀ - finrank F (A₀).J₁ ≤ r.choose 2) :
    Set.Infinite {m | ∃ a : Admissible O m, Nat.card (Pure (twist L a)) = 2^(n+r) ∧
      ∀ u, Rel (twist L a) u ↔ SquareTest.last R five u} := by
  apply (MainResult.simultaneous L le ev a₁ a₂ a₃).mono
  rintro m ⟨a,e,v⟩
  exact ⟨a,e,fun u => (v u).trans
    (SquareTest.last_iff five_sq (setup h j).cert (setup h j).support u)⟩

end Paper
end
end CasselsRelations.Arith
