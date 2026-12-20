module

public import CasselsArithmetic.PaperModulus
public import CasselsArithmetic.MainResultProducts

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

include h in
theorem cover (i : I) : covered O (R i) := by
  intro p pr q
  have hp := (support_iff h p).mpr ⟨pr,i,q⟩
  exact (old h).old_dvd ⟨p,hp⟩

theorem admissible : Admissible O D ↔
    0 < D ∧ Squarefree D ∧ D ≡ d [MOD modulus x y] := by
  rw [Admissible,old_eq]
  rfl

def five : Closure := (IsAlgClosed.exists_pow_nat_eq (5:Closure)
  (show 0 < 2 by decide)).choose

theorem five_sq : five^2 = 5 := (IsAlgClosed.exists_pow_nat_eq (5:Closure)
  (show 0 < 2 by decide)).choose_spec

end Paper
end
end CasselsRelations.Arith
