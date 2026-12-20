module

public import CasselsArithmetic.FourInputs
public import CasselsArithmetic.FourPlace
public import CasselsArithmetic.IsogenyFormula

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


/-- An evaluation by Morgan–Smith Definition 3.2 for the ordinary [4]
sequence with zero global correction and split real summand. This
predicate mentions no isogeny, no error tuple and no Tate sum. -/
def FourValue (V : WeierstrassCurve ℚ) [V.IsElliptic] (τ : Places) {m : ℕ}
    (x y : V.selmerGroup (L := Loc) τ m) (t : AddCircle (1:ℚ)) : Prop :=
  m = 2 ∧ ∃ ξ ζ f : G → V.PointCoeff,
    Presents V τ x ξ ∧ Presents V τ y ζ ∧ ZeroCorrection V ξ ζ f ∧
    ∃ C : LocalBr, (∀ v, AtPlace V τ ξ ζ f C v) ∧ Total C t

variable (x y : ψ.dual.selmerGroup (L := Loc) τ)
    (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

set_option maxHeartbeats 1200000 in
/-- A single global four-cochain realizes the ordinary pairing formula
on the images of both Selmer inputs, with exactly the local classes
used by the isogeny formula. -/
theorem four_value :
    FourValue V τ (ψ.dual.selmerGroupToTorsion (L := Loc) τ x)
      (ψ.dual.selmerGroupToTorsion (L := Loc) τ y)
      (ZMod.toRatAddCircle 2 (fullTate ψ τ d (right_of_real ψ τ d s) x y)) := by
  obtain ⟨w,hw⟩ := global_lift ψ τ d x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ w
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective _ y.val
  obtain ⟨a,ha⟩ := local_tuple ψ τ x _ hw
  obtain ⟨f,c,e⟩ := raise_cochain ψ z
  exact ⟨ψ.degree_dual.trans d,_,_,f,on_left ψ τ x z hw,on_right ψ τ y b hb,
    zero_correction ψ d z b f c e,cups ψ τ d a y,four_place ψ τ d z b y hb f e a ha,
    cup_total ψ τ d a y s hw ha⟩

/-- The only input about a separately defined ordinary pairing is its
evaluation rule at the admissible choices above. -/
theorem restrict_pairing
    (B : V.selmerGroup (L := Loc) τ ψ.dual.degree →
      V.selmerGroup (L := Loc) τ ψ.dual.degree → AddCircle (1:ℚ))
    (rule : ∀ u v t, FourValue V τ u v t → B u v = t) :
    B (ψ.dual.selmerGroupToTorsion (L := Loc) τ x) (ψ.dual.selmerGroupToTorsion (L := Loc) τ y) =
      ZMod.toRatAddCircle 2 (fullTate ψ τ d (right_of_real ψ τ d s) x y) :=
  rule _ _ _ (four_value ψ τ d x y s)

end MS

end
end CasselsRelations.Arith
