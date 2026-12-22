import ZTDetect
import ZTArea
import ZTPools

/-! The degree-two Cassels local-to-global exactness statement on a
split elliptic curve. Finiteness is used only to choose detecting places. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Patch
open Plane MiddlePatch Filter
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (D : Flat X) (ρ : Places)

include D in
theorem exact_split [Finite (X.selmerGroup (L:=Loc) ρ 2)] : LiftFour.Exact X ρ := by
  obtain ⟨S,h⟩ := enough_places D ρ
  have v := eventually_cofinite.mp (almost X)
  apply exact_of_tables X ρ (S ∪ v.toFinset)
  intro P i
  have j : ∀ p, p ∉ P → Regular X p := by
    intro p e
    by_contra k
    exact e (i (Finset.mem_union_right _ (v.mem_toFinset.mpr k)))
  let z : Seed P := ⟨false,∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  refine ⟨(table_bound D P).1,?_,Seeds P,⟨(z,z)⟩,inferInstance,(table_bound D P).2,
    signedPair D,pair_injective D P,pair_confined D ρ j⟩
  exact fun y a => h y (fun p hp => a p (i (Finset.mem_union_left _ hp)))

include D in
theorem exact_radical [Finite (X.selmerGroup (L:=Loc) ρ 2)] (u : Absolute.Complete X ρ) :
    (Absolute.pairing u).ker = (LiftFour.project X ρ).range :=
  LiftFour.equality u (exact_split D ρ)

#print axioms exact_split
#print axioms exact_radical
end FourSelmer.Patch
