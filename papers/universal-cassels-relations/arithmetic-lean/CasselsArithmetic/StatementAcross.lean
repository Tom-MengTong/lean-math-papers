module

public import CasselsArithmetic.StatementDegree
public import CasselsArithmetic.PaperPrescription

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

/-- Intersection over the indicated pure dimensions, in the fixed progression. -/
def across (T : ℕ → Prop) : Submodule F U :=
  ⨅ m : ℕ, ⨅ a : Admissible O m, ⨅ _ : T (finrank F (V (twist L a))),
    ker (Φ (twist L a))

theorem mem_across (T : ℕ → Prop) (u : U) :
    u ∈ across h j T ↔ ∀ m (a : Admissible O m),
      T (finrank F (V (twist L a))) → Rel (twist L a) u := by
  simp only [across,Submodule.mem_iInf,kernel]

/-- Failure witnesses in the prescribed dimension. -/
def detects (k : ℕ) (u : U) : Set ℕ :=
  {m | ∃ a : Admissible O m, finrank F (V (twist L a)) = k ∧ u ∉ ker (Φ (twist L a))}

theorem failures (k : ℕ) (u : U) : detects h j k u = Failures L k u := by
  ext m
  simp only [detects,Failures,Set.mem_ofPred_eq,kernel,size]

theorem fixed (k : ℕ) (u : U) :
    u ∈ across h j (fun n => n = k) ↔ Failures L k u = ∅ := by
  rw [mem_across,← failures,Set.eq_empty_iff_forall_notMem]
  simp only [detects,Set.mem_ofPred_eq,kernel,not_exists,not_and,not_not]

end Statement
end
end CasselsRelations.Arith
