module

public import CasselsArithmetic.PaperFamily
public import CasselsArithmetic.FourLiftHasse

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

omit [Fintype I] in
/-- The global lifts used in the cochain formula are theorems.
No common-lift axiom or local-to-global hypothesis is required. -/
theorem lifts {P : Type} [Fintype P] (o : Old P) (b : I → Row)
    (τ : Places) : Atlas.Lifts o b τ := by
  intro m _ i p
  let _ : (Xcurve (b i) m).IsElliptic := p.elliptic.2
  exact fun s z e => FourLift.exists_global p five_sq τ s e

/-- No arithmetic data other than the list, the class, and a reference
index. Both the square root and the local embeddings can be fixed once. -/
def setup : ListData O R five chosenPlaces :=
  ⟨j,five_sq,fun i => certified (h.row_ok i),cover h,lifts O R chosenPlaces⟩

end Paper
end
end CasselsRelations.Arith
