module

public import CasselsArithmetic.PaperIntersections
public import CasselsArithmetic.MainResultStatements
public import CasselsArithmetic.CoordinateAdapted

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

variable {n r : ℕ}

/-- Proposition 4.2 with coordinates of the two isogeny spaces identified
by the local tests, and H identified with an r-dimensional subspace. -/
theorem prescribe (le : r ≤ n) (ev : Even (n-r)) :
    Prescribes L (A₀) n r := prescribed L le ev

/-- The second part of Theorem 1.2. In fact the prescription on U/J is
available for every list; when J=J₁ this is the full universal quotient. -/
theorem all_forms {m : ℕ} (ev : Even m) : AllForms L (A₀) m := all_prescribed L ev

end Paper
end
end CasselsRelations.Arith
