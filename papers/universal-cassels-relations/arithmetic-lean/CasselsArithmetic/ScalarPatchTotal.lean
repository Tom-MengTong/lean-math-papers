module

public import CasselsArithmetic.ScalarPatchTable
public import CasselsArithmetic.ExactSumAdd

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
variable (P : Finset Nat.Primes)

open Delta

theorem at_kummer (a : (∀ v, Raw ψ v)) (y : A) (v : Place) (e : forget ψ v (a v) = 0) :
    cups ψ τ d a y v = 0 := by
  let φ := ψ.baseChange (Loc v)
  exact (φ.kerWeilBrauerPairing_eq_zero_iff (placeUnit ψ d v) _ _).mpr
    (φ.kerH1WeilPairing_eq_zero_of_mem_range_kummerMap (placeUnit ψ d v)
      (fromSelmer ψ τ v y).property ((eq_zero_iff _).mp e))

theorem sum_table (a : (∀ v, Raw ψ v)) (j : confined ψ P a) (y : A) :
    total (cups ψ τ d a y) = ZMod.toRatAddCircle 2 (table ψ τ d P (pack ψ P a) y) := by
  rw [total,at_kummer ψ τ d a y _ j.1,map_zero,zero_add,
    finsum_eq_sum_of_support_subset _ (s := P) (by
      intro p hp
      by_contra n
      exact hp ((ExactSum.finite_zero _ p).mpr (at_kummer ψ τ d a y _ (j.2 p n))))]
  rw [table,BinaryCount.combine_apply,map_sum,← Finset.sum_attach P (MS.finiteInv (cups ψ τ d a y))]
  exact Finset.sum_congr rfl (fun i _ => at_finite ψ τ d a y i.val)

theorem zero_table (a : (∀ v, Raw ψ v)) (j : confined ψ P a)
    (z : ∀ y : A, total (cups ψ τ d a y) = 0) :
    table ψ τ d P (pack ψ P a) = 0 := by
  apply AddMonoidHom.ext
  intro y
  apply ZMod.toRatAddCircle_injective 2
  rw [← sum_table ψ τ d P _ j,z,AddMonoidHom.zero_apply,map_zero]

end ScalarPatch
end
end CasselsRelations.Arith
