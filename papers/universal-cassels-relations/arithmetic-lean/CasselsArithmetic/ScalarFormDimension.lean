module

public import CasselsArithmetic.DomainEvaluation
public import CasselsArithmetic.StatementDegree

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarForm
open Primes CasselsRelations.Frame Blocks42 Atlas Coordinate GlobalTag
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable (t : Data o b D g τ) (s : Split D q l)
local notation "X" => Xcurve (b t.ref) D
local notation "Y" => model (coeffA (b t.ref) D) (coeffB (b t.ref) D)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b
local notation "G" => t.good t.ref
local notation "ε" => eps ∘ q

open Statement Domain LinearMap Module

/-- Dimensions in the exact sequence. The right side of the
sequence is the radical in the indicated right-kernel coordinates. -/
theorem dimension {n : ℕ} {p : Vec n →ₗ[F] (J → F)}
    {A : Vec n →+ S} {L : Alt n} (ip : Function.Injective p)
    (ij : Function.Injective (inclusion t A)) (e : range (inclusion t A) = K t)
    (z : range (primary t s) = (ker L.val).map p) :
    finrank F (K t) = n ∧ finrank F (ker L.val) ≤ n ∧
    finrank F (V t) = n + finrank F (ker L.val) ∧ Even (n - finrank F (ker L.val)) := by
  have m : finrank F (K t) = n := by
    rw [← e,finrank_range_of_inj ij]
    simp [Vec]
  have a : finrank F (ker L.val) ≤ n := by
    simpa [Vec] using (ker L.val).finrank_le
  have u := (primary t s).finrank_range_add_finrank_ker
  rw [← equals t s,m,z,← (Submodule.equivMapOfInjective p ip (ker L.val)).finrank_eq] at u
  have w := Statement.even t
  refine ⟨m,a,by omega,?_⟩
  obtain ⟨j,h⟩ := w
  exact ⟨j - finrank F (ker L.val),by omega⟩

end ScalarForm
end
end CasselsRelations.Arith
