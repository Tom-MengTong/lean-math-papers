module

public import CasselsArithmetic.FourLocal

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


def restrictPoint (τ : Places) (v : Place) (f : G → V.PointCoeff)
    (g : AbsoluteGaloisGroup (Loc v)) : (V⁄(Loc v)).PointCoeff :=
  V.pointCoeffBaseChange (τ v) (f (absoluteGaloisGroupMap (τ v) g))

def zAt (v : Place) (z : Z1 G (W.TorsionCoeff ψ.degree)) :=
  cocyclesMap1 _ _ _ _ (absoluteGaloisGroupMap (τ v)) (middleChange ψ (τ v))
    continuous_of_discreteTopology (middleChange_smul ψ (τ v)) z

def yAt (v : Place) (b : Z1 G R) :=
  cocyclesMap1 _ _ _ _ (absoluteGaloisGroupMap (τ v)) (rightChange ψ (τ v))
    continuous_of_discreteTopology (rightChange_smul ψ (τ v)) b

variable (v : Place) (z : Z1 G (W.TorsionCoeff ψ.degree))
local notation "Gv" => AbsoluteGaloisGroup (Loc v)
local notation "λv" => Isogeny.Hom.pointCoeffMap (ofIsogeny (ψ.baseChange (Loc v)))
local notation "φv" => Isogeny.Hom.pointCoeffMap (ofIsogeny (Isogeny.dual (ψ.baseChange (Loc v))))

omit [W.IsElliptic] [V.IsElliptic] in
theorem zAt_val (g : Gv) :
    ((zAt ψ τ v z).val g).val = restrictPoint τ v (fun i => (z.val i).val) g := by
  rw [zAt,cocyclesMap1_apply]
  rfl

theorem local_raise (f : G → V.PointCoeff) (e : ∀ g, π₁ (f g) = (z.val g).val)
    (g : Gv) : φv (restrictPoint τ v f g) = ((zAt ψ τ v z).val g).val := by
  have j : (ψ.baseChange (Loc v)).dual = ψ.dual.baseChange (Loc v) := (Isogeny.dual_map ψ _).symm
  rw [zAt_val,j]
  unfold restrictPoint
  exact (ψ.dual.pointCoeffMap_baseChange_pointCoeffBaseChange (τ v) _).trans
    (congrArg (W.pointCoeffBaseChange (τ v)) (e _))

theorem local_proj :
    (fun g => λv ((zAt ψ τ v z).val g).val) =
      restrictPoint τ v (fun g => π₂ (z.val g).val) := by
  funext g
  rw [zAt_val]
  unfold restrictPoint
  exact ψ.pointCoeffMap_baseChange_pointCoeffBaseChange (τ v) _

theorem yAt_val (b : Z1 G R) :
    (fun g => ((yAt ψ τ v b).val g).val) =
      restrictPoint τ v (fun g => (b.val g).val) := by
  funext g
  rw [yAt,cocyclesMap1_apply]
  rfl

theorem local_delta (a : Z1 Gv (ofIsogeny (ψ.baseChange (Loc v))).KerCoeff)
    (r : kernelClass (ψ.baseChange (Loc v)) (H1pi _ _ a) =
      W.pointRes (τ v) (pointClass ψ (H1pi _ _ z))) :
    ∃ P : (W⁄(Loc v)).PointCoeff, ∀ g : Gv,
      ((zAt ψ τ v z).val g).val - (a.val g).val = g • P - P := by
  rw [middle_point, kernelClass, middleRes,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply,explicitMap1_mk,explicitCoeff1_mk,explicitCoeff1_mk] at r
  have e := sub_eq_zero.mpr r.symm
  erw [← map_sub (H1pi Gv (W⁄(Loc v)).PointCoeff),QuotientAddGroup.mk'_apply,H1pi_eq_zero_iff,mem_B1_iff] at e
  obtain ⟨P,t⟩ := e
  refine ⟨P,fun g => ?_⟩
  have p := t g
  simp only [AddSubgroup.coe_sub,Pi.sub_apply] at p
  erw [cocyclesMap1_apply,cocyclesMap1_apply,cocyclesMap1_apply] at p
  rw [zAt,cocyclesMap1_apply]
  erw [WeierstrassCurve.torsionCoeffIncl_apply,Isogeny.Hom.kerCoeffIncl_apply] at p
  exact p.symm

end MS

end
end CasselsRelations.Arith
