module

public import CasselsArithmetic.MainResultClassification
public import CasselsArithmetic.SquareTestCriteria

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MainResult
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Atlas Module LinearMap

variable (h : ListData o b g τ)
local notation "U" => I → F
local notation "A₀" => Trace.flag o b
local notation "T₀" => actual o b h.ref g τ


/-- The actual three square tests. They are in ℚ, ℚ(√5), ℚ, in that
order. This reformulation does not use any chosen prime factor lists. -/
theorem products (u : U) :
    (Failures h 2 u = ∅ ↔ SquareTest.middle b g u) ∧
    (Failures h 2 u = ∅ ∧ Failures h 4 u = ∅ ↔ SquareTest.last b g u) ∧
    ((∀ D (a : Admissible o D), Rel (twist h a) u) ↔ SquareTest.last b g u) ∧
    (¬SquareTest.middle b g u → (Failures h 2 u).Infinite) ∧
    (SquareTest.middle b g u → ¬SquareTest.last b g u → (Failures h 4 u).Infinite) := by
  rw [← SquareTest.middle_iff h.root h.cert h.support,
      ← SquareTest.last_iff h.root h.cert h.support]
  obtain ⟨e,f,s⟩ := classification h u
  exact ⟨e,f,s,two h u,four h u⟩

end MainResult
end
end CasselsRelations.Arith
