module

public import CasselsArithmetic.FourRestriction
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


/-- Local summand in the ordinary four-torsion formula. Neither the isogeny
nor a choice of splitting occurs in this predicate. -/
def AtPlace (V : WeierstrassCurve ℚ) [V.IsElliptic] (τ : Places)
    (x y f : G → V.PointCoeff) (C : LocalBr) (v : Place) : Prop :=
  ∃ (P : (V⁄(Loc v)).PointCoeff)
    (γ : Z2 (AbsoluteGaloisGroup (Loc v)) (UnitsCoeff (Loc v))),
    LocalFour (V⁄(Loc v)) (restrictPoint τ v x) (restrictPoint τ v y)
      (restrictPoint τ v f) P γ ∧ unitsRepH2Equiv (Loc v) (H2pi _ _ γ) = C v

set_option maxHeartbeats 1000000 in
theorem four_place (z : Z1 G (W.TorsionCoeff ψ.degree)) (b : Z1 G R)
    (y : ψ.dual.selmerGroup (L := Loc) τ) (ey : H1pi _ _ b = y.val)
    (f : G → V.PointCoeff) (e : ∀ g, π₁ (f g) = (z.val g).val)
    (a : ∀ v, rawKernel (ψ.baseChange (Loc v))) (h : Represents ψ τ (H1pi _ _ z) a)
    (v : Place) :
    AtPlace V τ (fun g => π₂ (z.val g).val) (fun g => (b.val g).val) f
      (cups ψ τ d a y) v := by
  obtain ⟨c,r⟩ := QuotientAddGroup.mk'_surjective _ (a v)
  have j := h v
  rw [← r] at j
  have t := realize_local (ψ.baseChange (Loc v)) ((local_degree ψ _).trans d)
    (placeUnit ψ d v) (zAt ψ τ v z) c (yAt ψ τ v b) (restrictPoint τ v f)
    (local_raise ψ τ v z f e) (local_delta ψ τ v z c j)
  rw [local_proj,yAt_val] at t
  obtain ⟨P,γ,m,k⟩ := t
  refine ⟨P,γ,m,k.trans ?_⟩
  rw [cups,localArgument_val,← ey,rightRes,← r]
  have eq : H1pi _ _ b = (b : rawKernel ψ.dual) := rfl
  rw [eq,explicitMap1_mk]
  rfl

end MS

end
end CasselsRelations.Arith
