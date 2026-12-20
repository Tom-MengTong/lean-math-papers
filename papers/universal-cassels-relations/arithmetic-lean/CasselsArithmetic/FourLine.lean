module

public import CasselsArithmetic.FourReverse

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


/-- Ordinary four-torsion formula evaluated using cocycles on the
dual kernel line. The lift f is arbitrary subject to the zero-correction
condition. No middle lift, isogeny cup or Tate sum appears in the test. -/
def LineValue (x y : rawKernel ψ.dual) (t : AddCircle (1:ℚ)) : Prop :=
  ∃ (a b : Z1 G R) (f : G → V.PointCoeff),
    H1pi _ _ a = x ∧ H1pi _ _ b = y ∧
    ZeroCorrection V (fun g => (a.val g).val) (fun g => (b.val g).val) f ∧
    ∃ C : LocalBr, (∀ v, AtPlace V τ (fun g => (a.val g).val) (fun g => (b.val g).val) f C v) ∧
      Total C t

variable (x y : ψ.dual.selmerGroup (L := Loc) τ)
    (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

include d in
theorem ordinary {t : AddCircle (1:ℚ)} (h : LineValue ψ τ x.val y.val t) :
    FourValue V τ (ψ.dual.selmerGroupToTorsion (L := Loc) τ x)
      (ψ.dual.selmerGroupToTorsion (L := Loc) τ y) t := by
  obtain ⟨a,b,f,u,v,l,C,r,w⟩ := h
  exact ⟨ψ.degree_dual.trans d,_,_,f,on_right ψ τ x a u,on_right ψ τ y b v,l,C,r,w⟩

theorem from_middle (z : Z1 G (W.TorsionCoeff ψ.degree)) :
    ∃ a : Z1 G R, H1pi _ _ a = rawOut ψ (H1pi _ _ z) ∧
      (fun g => (a.val g).val) = (fun g => π₂ (z.val g).val) := by
  rw [rawOut,QuotientAddGroup.mk'_apply,explicitCoeff1_mk]
  refine ⟨_,rfl,?_⟩
  funext g
  erw [cocyclesMap1_apply,Isogeny.coe_torsionCoeffToDualKerCoeff]
  rfl

set_option maxHeartbeats 900000 in
theorem line_exists :
    LineValue ψ τ x.val y.val
      (ZMod.toRatAddCircle 2 (fullTate ψ τ d (right_of_real ψ τ d s) x y)) := by
  obtain ⟨w,hw⟩ := global_lift ψ τ d x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ w
  obtain ⟨a,ha,m⟩ := from_middle ψ z
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective _ y.val
  obtain ⟨u,r⟩ := local_tuple ψ τ x _ hw
  obtain ⟨f,c,e⟩ := raise_cochain ψ z
  refine ⟨a,b,f,ha.trans hw,hb,?_⟩
  rw [m]
  exact ⟨zero_correction ψ d z b f c e,cups ψ τ d u y,four_place ψ τ d z b y hb f e u r,
    cup_total ψ τ d u y s hw r⟩

end MS

end
end CasselsRelations.Arith
