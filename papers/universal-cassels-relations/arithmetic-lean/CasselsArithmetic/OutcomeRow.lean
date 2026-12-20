module

public import CasselsArithmetic.ScalarPatchGlobal
public import CasselsArithmetic.MiddlePatchResult
public import CasselsArithmetic.BalanceParity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Outcome
open Primes CasselsRelations.Frame
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P}
  {b : I → Row} {D : ℕ} {g : Closure} {τ : Places}
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 110000

variable {r : Row} (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
  (v : covered o r)
local notation "X" => Xcurve r D
local notation "Y" => model (coeffA r D) (coeffB r D)
include h c a v in
/-- Exactness at the restricted product of the local two-torsion groups
for a row, for every admissible twist. -/
theorem local_global (τ : Places) [(Xcurve r D).IsElliptic] :
    LiftFour.Exact X τ := by
  let _ : (Y).IsElliptic := h.elliptic.1
  obtain ⟨φ,e,_⟩ := h.pure (L := Loc) τ
  change Isogeny (X).toAffine (Y).toAffine at φ
  obtain ⟨l,s⟩ := Flexible.indexing a
  have t := ScalarPatch.equal_orders τ h c a s v φ e
  have fin := t.2.1
  have onto : Function.Surjective (selmerReads φ τ e (real_full h φ e)) := by
    have z : ReadCover o D (Flexible.axis D) := by
      refine ⟨a,s.all,⟨l,s.sp⟩,?_⟩
      intro r' m i
      let _ : Fact (Flexible.axis D i).Prime := ⟨s.sp.pr i⟩
      exact avoid_admissible a m (s.sp.dv i)
    apply reads_onto φ τ e h c z v
    intro w test
    exact (Flexible.local_iff h c a v s w 0).1.mpr ⟨rfl,test⟩
  exact MiddlePatch.exact_of_two φ τ e (real_full h φ e)
    (Balance.perfect h c a v s τ φ e) onto (ScalarPatch.right_patch τ h c a s v φ e)

end Outcome
end
end CasselsRelations.Arith
