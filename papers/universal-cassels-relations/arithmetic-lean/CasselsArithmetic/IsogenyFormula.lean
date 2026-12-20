module

public import CasselsArithmetic.CTSum

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace MS
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "R" => Isogeny.Hom.KerCoeff (ofIsogeny ψ.dual)
local notation "π₁" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ.dual)
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)


/-- Morgan–Smith Definition 3.2 in the case of a global cocycle lift.
The local difference belongs to the kernel and the local lift is Kummer.
The real term is required to split. -/
def IsoValue (x y : rawKernel ψ.dual) (t : AddCircle (1:ℚ)) : Prop :=
  ∃ z : rawMiddle ψ, rawOut ψ z = x ∧
  ∃ a : ∀ v, rawKernel (ψ.baseChange (Loc v)),
    (∀ v, middleRes ψ (τ v) z - explicitCoeff1 _ _ (ψ.baseChange (Loc v)).kerCoeffToTorsionCoeff continuous_of_discreteTopology (a v) ∈
      ((W⁄(Loc v)).kummerMap (ψ.baseChange (Loc v)).degree (placeUnit ψ d v)).range) ∧
    Total (fun v => (ψ.baseChange (Loc v)).kerWeilBrauerPairing (placeUnit ψ d v)
      (a v) (rightRes ψ (τ v) y)) t

variable (x y : ψ.dual.selmerGroup (L := Loc) τ)
    (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

theorem represents_iff (z : rawMiddle ψ) (a : ∀ v, rawKernel (ψ.baseChange (Loc v))) :
    Represents ψ τ z a ↔ ∀ v, middleRes ψ (τ v) z - explicitCoeff1 _ _ (ψ.baseChange (Loc v)).kerCoeffToTorsionCoeff continuous_of_discreteTopology (a v) ∈
      ((W⁄(Loc v)).kummerMap (ψ.baseChange (Loc v)).degree (placeUnit ψ d v)).range := by
  refine ⟨fun r v => middle_kummer ψ τ r v _,fun h v => ?_⟩
  have k := h v
  rw [WeierstrassCurve.range_kummerMap,AddMonoidHom.mem_ker,map_sub,sub_eq_zero] at k
  rw [middle_point]
  exact ((ψ.baseChange (Loc v)).explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff
    (a v)).symm.trans k.symm

set_option maxHeartbeats 1200000 in
/-- Exact value in ℚ/ℤ, with both directions and all choices of local errors. -/
theorem iso_iff (t : AddCircle (1:ℚ)) :
    IsoValue ψ τ d x.val y.val t ↔
      ZMod.toRatAddCircle 2 (fullTate ψ τ d (right_of_real ψ τ d s) x y) = t := by
  have E (a : ∀ v, rawKernel (ψ.baseChange (Loc v))) :
      (fun v => (ψ.baseChange (Loc v)).kerWeilBrauerPairing (placeUnit ψ d v)
        (a v) (rightRes ψ (τ v) y.val)) = cups ψ τ d a y := by
    funext v
    rw [cups,localArgument_val]
  constructor
  · rintro ⟨z,e,a,h,w⟩
    rw [E] at w
    exact (cup_total ψ τ d a y s (x:=x) e ((represents_iff ψ τ d z a).mpr h)).sum.symm.trans w.sum
  rintro rfl
  obtain ⟨z,e⟩ := global_lift ψ τ d x
  obtain ⟨a,r⟩ := local_tuple ψ τ x z e
  refine ⟨z,e,a,(represents_iff ψ τ d z a).mp r,?_⟩
  rw [E]
  exact cup_total ψ τ d a y s e r

end MS

end
end CasselsRelations.Arith
