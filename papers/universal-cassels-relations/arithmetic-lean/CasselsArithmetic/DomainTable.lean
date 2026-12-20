module

public import CasselsArithmetic.DomainTests

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Domain
open Primes CasselsRelations.Frame Atlas MainResult Module LinearMap
variable {I : Type} [Fintype I] {x y : I → ℤ} {d : ℕ}
    (h : Paper.Input x y d) (j : I)
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
local notation "O" => Paper.old h
local notation "A₀" => Trace.flag (Paper.old h) (Paper.rows x y)
local notation "L" => Paper.setup h j
local notation "U" => I → F

open Statement
/-- The final column of the table in the introduction. ZeroKV tests the
whole second variable, so it is independent of any choice of section. -/
theorem table_tests (u : U) :
    ((∀ D (a : Admissible O D), ZeroKK (twist L a) u) ↔ u ∈ (A₀).J) ∧
    ((∀ D (a : Admissible O D), ZeroKV (twist L a) u) ↔ u ∈ (A₀).J₀) ∧
    ((∀ D (a : Admissible O D), Φ (twist L a) u = 0) ↔ u ∈ (A₀).J₁) := by
  have f : (∀ D (a : Admissible O D), ZeroKK (twist L a) u) ↔ u ∈ (A₀).J := by
    refine ⟨fun z => ?_,fun e D a => vanishKK (twist L a) e⟩
    by_contra n
    obtain ⟨D,a,_,g⟩ := (not_first h j n).nonempty
    exact g (z D a)
  refine ⟨f,⟨fun z => ?_,fun e D a => vanishKV (twist L a) e⟩,?_⟩
  · have p := f.mp (fun D a x hx y _ => z D a x hx y)
    by_contra n
    obtain ⟨D,a,_,g⟩ := (not_second h j p n).nonempty
    exact g (z D a)
  rw [← (intersections h j).2.2,mem_across]
  simp only [← Statement.kernel,LinearMap.mem_ker,forall_const]

end Domain
end
end CasselsRelations.Arith
