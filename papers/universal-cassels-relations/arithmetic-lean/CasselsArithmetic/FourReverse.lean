module

public import CasselsArithmetic.FourUnwind
public import CasselsArithmetic.FourFormula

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


theorem projected_class (z : Z1 G (W.TorsionCoeff ψ.degree)) (b : Z1 G R)
    (e : ∀ g, ψ.torsionCoeffToDualKerCoeff (z.val g) = b.val g) :
    rawOut ψ (H1pi _ _ z) = H1pi _ _ b := by
  rw [rawOut,QuotientAddGroup.mk'_apply,explicitCoeff1_mk]
  apply congrArg (H1pi _ _)
  apply Subtype.ext
  funext g
  erw [cocyclesMap1_apply]
  exact e g

theorem empty_cup (x f : G → V.PointCoeff) (C : LocalBr)
    (r : ∀ v, AtPlace V τ x (fun _ => 0) f C v) (t : AddCircle (1:ℚ))
    (h : Total C t) : t = 0 := by
  have k (v : Place) : C v = 0 := by
    obtain ⟨P,γ,l,e⟩ := r v
    have z : restrictPoint τ v (fun _ => (0:V.PointCoeff)) = fun _ => 0 := by
      funext g
      simp only [restrictPoint,map_zero]
    rw [z] at l
    rw [← e,local_zero _ _ P γ l,map_zero,map_zero]
  rw [← h.sum]
  have m : finiteInv C = 0 := by
    funext p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    rw [finiteInv,k]
    exact map_zero (invMap ℚ_[p.val])
  rw [m];exact finsum_zero

set_option maxHeartbeats 1100000 in
theorem recover_place (z : Z1 G (W.TorsionCoeff ψ.degree)) (b : Z1 G R)
    (y : ψ.dual.selmerGroup (L := Loc) τ) (ey : H1pi _ _ b = y.val)
    (f : G → V.PointCoeff) (e : ∀ g, π₁ (f g) = (z.val g).val)
    (C : LocalBr) (v : Place)
    (r : AtPlace V τ (fun g => π₂ (z.val g).val) (fun g => (b.val g).val) f C v) :
    ∃ a : rawKernel (ψ.baseChange (Loc v)),
      kernelClass (ψ.baseChange (Loc v)) a = W.pointRes (τ v) (pointClass ψ (H1pi _ _ z)) ∧
      C v = (ψ.baseChange (Loc v)).kerWeilBrauerPairing (placeUnit ψ d v) a
        (localArgument ψ τ v y).val := by
  obtain ⟨P,γ,l,j⟩ := r
  rw [← local_proj ψ τ v z,← yAt_val ψ τ v b] at l
  obtain ⟨a,k,i⟩ := unwind (ψ.baseChange (Loc v)) ((local_degree ψ _).trans d)
    (placeUnit ψ d v) (zAt ψ τ v z) (yAt ψ τ v b) (restrictPoint τ v f)
    (local_raise ψ τ v z f e) P γ l
  refine ⟨a,?_,j.symm.trans (i.trans ?_)⟩
  · rw [middle_point,middleRes,QuotientAddGroup.mk'_apply,explicitMap1_mk]
    exact k
  rw [localArgument_val,← ey,rightRes]
  have eq : H1pi _ _ b = (b : rawKernel ψ.dual) := rfl
  rw [eq,explicitMap1_mk]
  rfl

end MS

end
end CasselsRelations.Arith
