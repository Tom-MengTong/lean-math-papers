module

public import CasselsArithmetic.MiddlePatchImage
public import CasselsArithmetic.MiddleKummer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MiddlePatch
open Primes CasselsRelations.Frame Plane LiftFour Filter
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "Sq" => W.selmerGroup (L := Loc) τ 2
local notation "Sm" => ψ.selmerGroup (L := Loc) τ
local notation "Sp" => ψ.dual.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000


theorem combine {G : Type} [AddCommGroup G] (H : AddSubgroup G) {x y z w : G}
    (a : x-y-z ∈ H) (b : w-y ∈ H) : x-(w+z) ∈ H := by
  convert H.sub_mem a b using 1
  abel

theorem add (b c : (∀ i, rawKernel (ψ.baseChange (Loc i)))) (z : rawMiddle ψ) (h : Represents ψ τ z c)
    (p : tupleClass ψ b - tupleClass ψ c ∈ (diagonal ψ τ).range) :
    Global τ (image ψ d b) := by
  obtain ⟨m,e⟩ := p
  refine ⟨idx W d z + promote ψ d m,fun i => ?_⟩
  let φ := ψ.baseChange (Loc i)
  let l := (local_degree ψ (Loc i)).trans d
  have f : b i - c i - ψ.kerRes (τ i) m ∈ φ.kummerMap.range := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' φ.kummerMap.range (b i - c i - ψ.kerRes (τ i) m) = 0
    rw [map_sub,map_sub,sub_eq_zero]
    exact (congrFun e i).symm
  have j : W.torsionRes (τ i) 2 (idx W d z) - image ψ d c i ∈ (ordMap W (Loc i)).range := by
    rw [idx_loc]
    rw [image,promote,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,← map_sub]
    exact (idx_kummer l (placeUnit ψ d i) _).mpr
      (middle_kummer ψ τ h i (placeUnit ψ d i))
  rw [map_add,promote_res]
  apply combine _ _ j
  exact (show image ψ d b i - image ψ d c i - promote φ l (ψ.kerRes (τ i) m) ∈
      (ordMap W (Loc i)).range by
    have g := (promoted φ l _).mpr f
    rw [map_sub,map_sub] at g
    exact g)

end MiddlePatch
end
end CasselsRelations.Arith
