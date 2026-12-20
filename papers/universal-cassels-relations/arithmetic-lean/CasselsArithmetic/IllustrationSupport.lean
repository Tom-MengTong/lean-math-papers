module

public import CasselsArithmetic.SquareTestCriteria
public import CasselsRelations.Dimensions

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

theorem selected_prod {M : Type} [CommMonoid M] (u : Coeff rs) (f : Index rs → M) :
    (∏ i ∈ CasselsRelations.selected u, f i) = ∏ i : Trace.Pick u, f i.val :=
  Finset.prod_subtype (p := fun i => u i ≠ 0) (CasselsRelations.selected u) (by simp [CasselsRelations.selected]) f

theorem length (u : Coeff rs) : (CasselsRelations.selected u).card = Fintype.card (Trace.Pick u) := by
  rw [Fintype.card_subtype]
  rfl

theorem norms_iff (u : Coeff rs) : norms rs.get u ↔ EvenNorm rs (CasselsRelations.selected u) := by
  unfold norms EvenNorm
  rw [length,selected_prod,← Trace.total_zero,Trace.total_eq]

theorem oriented_iff (g : Closure) (u : Coeff rs) : SquareTest.middle rs.get g u ↔
    Oriented (root g) rs (CasselsRelations.selected u) := by
  unfold SquareTest.middle Oriented
  rw [norms_iff,selected_prod]
  rfl

theorem final_iff (g : Closure) (u : Coeff rs) : SquareTest.last rs.get g u ↔
    Final (root g) rs (CasselsRelations.selected u) := by
  unfold SquareTest.last Final
  rw [oriented_iff,selected_prod]
  have e (z : ℤ) : (z.natAbs:ℚ) = |(z:ℚ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [e]

end Illustration
end
end CasselsRelations.Arith
