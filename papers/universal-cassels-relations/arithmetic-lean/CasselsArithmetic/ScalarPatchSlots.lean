module

public import CasselsArithmetic.CTSum
public import CasselsArithmetic.ErrorCharacters

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "B" => ψ.dual.selmerGroup (L := Loc) τ
local notation "A" => ψ.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

abbrev Raw (ψ : Isogeny W.toAffine V.toAffine) (v : Place) :=
  rawKernel (ψ.baseChange (Loc v)).dual
abbrev Slot (ψ : Isogeny W.toAffine V.toAffine) (v : Place) :=
  Raw ψ v ⧸ (ψ.baseChange (Loc v)).dual.kummerMap.range

def forget (ψ : Isogeny W.toAffine V.toAffine) (v : Place) : Raw ψ v →+ Slot ψ v :=
  mk' _

def fromSelmer (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (v : Place) :
    ψ.selmerGroup (L := Loc) τ →+ (ψ.baseChange (Loc v)).kummerMap.range :=
  ((ψ.kerRes (τ v)).comp (ψ.selmerGroup (L := Loc) τ).subtype).codRestrict _
    (fun y => (ψ.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap (L := Loc) τ).mp
      y.property v)

include d in
theorem killed (v : Place) (x : Slot ψ v) : (2:ℕ) • x = 0 := by
  obtain ⟨a,rfl⟩ := mk'_surjective (ψ.baseChange (Loc v)).dual.kummerMap.range x
  rw [← map_nsmul,h1_killed _ ((ψ.baseChange (Loc v)).degree_dual.trans
    ((local_degree ψ _).trans d)),map_zero]

theorem diag_zero (v : Place) (c : rawKernel ψ.dual) :
    forget ψ v (rightRes ψ (τ v) c) = 0 ↔ diagonal ψ.dual τ c v = 0 := by
  change mk' _ (rightRes ψ (τ v) c) = 0 ↔
    mk' (ψ.dual.baseChange (Loc v)).kummerMap.range (ψ.dual.kerRes (τ v) c) = 0
  rw [mk'_apply,mk'_apply,eq_zero_iff,eq_zero_iff,Isogeny.range_kummerMap,
    Isogeny.range_kummerMap,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
  change kernelClass _ (rightRes ψ (τ v) c) = 0 ↔ kernelClass _ _ = 0
  rw [← rightRes_point]
  exact iff_of_eq (congrArg (· = 0) (ψ.dual.pointRes_kerCoeffIncl (τ v) c))

end ScalarPatch
end
end CasselsRelations.Arith
