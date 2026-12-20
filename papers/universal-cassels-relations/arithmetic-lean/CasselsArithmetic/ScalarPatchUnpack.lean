module

public import CasselsArithmetic.ScalarPatchReciprocity
public import CasselsArithmetic.SignedReal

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

theorem unpack {a b : (∀ v, Raw ψ v)} (i : confined ψ P a) (j : confined ψ P b)
    (k : pack ψ P a = pack ψ P b) (v : Place) :
    forget ψ v (a v) = forget ψ v (b v) := by
  cases v with
  | real => exact i.1.trans j.1.symm
  | finite n hn =>
    let p : Nat.Primes := ⟨n,hn⟩
    by_cases e : p ∈ P
    · exact congrFun k ⟨p,e⟩
    · exact (i.2 p e).trans (j.2 p e).symm

theorem identical {x y : rawKernel ψ.dual} (i : confined ψ P (diag ψ τ x))
    (j : confined ψ P (diag ψ τ y))
    (k : pack ψ P (diag ψ τ x) = pack ψ P (diag ψ τ y)) : x-y ∈ B := by
  apply (ψ.dual.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap (L := Loc) τ).mpr
  intro v
  apply (eq_zero_iff _).mp
  apply (diag_zero ψ τ v _).mp
  rw [map_sub,map_sub,sub_eq_zero]
  exact unpack ψ P i j k v

include d in
theorem at_real (a : (∀ v, Raw ψ v)) : ∃ z : rawKernel ψ.dual,
    forget ψ .real ((a - diag ψ τ z) .real) = 0 := by
  have t : ∀ x : rawKernel (ψ.baseChange ℝ).dual, ∃ z : rawKernel ψ.dual,
      kernelClass (ψ.baseChange ℝ).dual x = V.pointRes (τ .real) (kernelClass ψ.dual z) := by
    have ge : (ψ.baseChange ℝ).dual = ψ.dual.baseChange ℝ :=
      (Isogeny.dual_map ψ (algebraMap ℚ ℝ)).symm
    rw [ge]
    intro y
    obtain ⟨c,rfl⟩ := Signed.res_onto ψ.dual (ψ.degree_dual.trans d) (τ .real) y
    exact ⟨_,(ψ.dual.pointRes_kerCoeffIncl (τ .real) c).symm⟩
  obtain ⟨z,hz⟩ := t (a .real)
  refine ⟨z,?_⟩
  rw [Pi.sub_apply,map_sub,sub_eq_zero]
  exact (error_eq _ _ _).mpr (hz.trans (rightRes_point _ _ _))

end ScalarPatch
end
end CasselsRelations.Arith
