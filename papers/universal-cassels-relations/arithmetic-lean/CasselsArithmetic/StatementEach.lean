module

public import CasselsArithmetic.StatementSeparate
public import CasselsArithmetic.StatementIntersections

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

/-- A single fixed even dimension at least four already gives the
unrestricted intersection, with infinitely many witnesses for each failure. -/
theorem every {s : ℕ} (ev : Even s) (ge : 4 ≤ s) :
    across h j (fun k => k = s) = (A₀).J₁ ∧
    ∀ u, u ∉ (A₀).J₁ → (detects h j s u).Infinite := by
  obtain ⟨m,rfl⟩ := ev
  have many (u : U) (n : u ∉ (A₀).J₁) : (detects h j (m+m) u).Infinite := by
    rw [failures]
    exact (detect_even (MainResult.blocks L) (m:=m) (by omega) n).mono (MainResult.detects L)
  refine ⟨Submodule.ext fun u => ?_,many⟩
  constructor
  · intro e
    by_contra n
    exact (many u n).nonempty.ne_empty ((failures _ _ _ _).trans ((fixed h j _ u).mp e))
  intro v
  rw [mem_across]
  exact fun D a _ => (MainResult.classification L u).2.2.mpr v D a

end Statement
end
end CasselsRelations.Arith
