module

public import CasselsArithmetic.IllustrationParameters
public import CasselsArithmetic.MainResultClassification

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Illustration
open Primes CasselsRelations.Frame SquareTest
variable {rs : List Row} {d : ℕ} {g : Closure}
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 42000

open Atlas MainResult
variable {τ : Places} (c : Certificate rs d) (h : ListData (oldData c) rs.get g τ)
local notation "T₀" => actual (oldData c) rs.get h.ref g τ
local notation "A₀" => Trace.flag (oldData c) rs.get
local notation "oneLine" => CasselsRelations.line rs

/-- Exact relation space on the whole pure Selmer quotient. -/
def detects_all (m : ℕ) : Set ℕ :=
  {D | ∃ a : Admissible (oldData c) D, Nat.card (Pure (twist h a)) = 2^m ∧
    ∀ u, Atlas.Rel (twist h a) u ↔ u ∈ oneLine}

/-- The abstract optimal test is realized on infinitely many actual twists. -/
theorem attain {m : ℕ} (p : Optimal rs m) : (detects_all c h m).Infinite := by
  have q : Realization (sameLine rs) T₀ := by
    rw [← flags c]
    exact blocks h
  apply (p.attain q).mono
  rintro D ⟨Z,f,e⟩
  obtain ⟨a,s,v⟩ := identify_table h f
  refine ⟨a,s,fun u => ?_⟩
  rw [← e, LinearMap.mem_ker,v]

/-- Every relation other than the two constant vectors is already
detected in pure dimension two on infinitely many twists. -/
theorem line_only (u : Coeff rs) :
    ((∀ D (a : Admissible (oldData c) D), Atlas.Rel (twist h a) u) ↔ u ∈ oneLine) ∧
    (u ∉ oneLine → (Failures h 2 u).Infinite) := by
  exact ⟨(MainResult.classification h u).2.2.trans (third c u),
    fun e => MainResult.two h u (fun m => e ((second c u).mp m))⟩

end Illustration
end
end CasselsRelations.Arith
