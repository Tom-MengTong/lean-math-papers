module

public import CasselsArithmetic.FormulaValues
public import CasselsArithmetic.AbsoluteSupport
public import CasselsArithmetic.DeltaAnchor

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Formula
open Delta FourLift Filter
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (τ : Places)
  {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "QZ" => AddCircle (1:ℚ)
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-- The Morgan–Smith representative formula using zero correction and
the full sum over the places of the rationals. -/
def Rule (s t : S) (v : QZ) : Prop :=
  ∃ ξ ζ f : G → X.PointCoeff,
    MS.Presents X τ s ξ ∧ MS.Presents X τ t ζ ∧ MS.ZeroCorrection X ξ ζ f ∧
    ∃ c : MS.LocalBr, (∀ i, MS.AtPlace X τ ξ ζ f c i) ∧
      Function.HasFiniteSupport (MS.finiteInv c) ∧ total c = v

omit [X.IsElliptic] in
theorem at_ambient (i : Place) (f : Lift x) :
    ambient (Quarta.loc (τ i) f) = MS.restrictPoint τ i (ambient f) := by
  funext σ
  unfold ambient Quarta.loc MS.restrictPoint
  erw [cocyclesMap1_apply]
  exact X.coe_torsionCoeffBaseChange (τ i) 4 _

omit [X.IsElliptic] in
theorem at_forget (i : Place) (z : Z) :
    forget (localRep (τ i) z) = MS.restrictPoint τ i (forget z) := by
  funext σ
  unfold forget localRep MS.restrictPoint
  erw [cocyclesMap1_apply]
  exact X.coe_torsionCoeffBaseChange (τ i) 2 _

theorem place (i : Place) {c : MS.LocalBr} {f : Lift x} (h : Absolute.Cells τ f y c) :
    MS.AtPlace X τ (forget x) (forget y) (ambient f) c i := by
  obtain ⟨p,a,b⟩ := h i
  obtain ⟨P,γ,d,k⟩ := at_point (Quarta.loc (τ i) f) p (localRep (τ i) y) a
  refine ⟨P,γ,?_,k.trans b⟩
  rw [← at_forget,← at_forget,← at_ambient]
  exact d

theorem to_rule {s t : S} {v : QZ} (e : Absolute.Evaluation τ s t v) : Rule τ s t v := by
  obtain ⟨x,y,f,c,k,j,h,t⟩ := e
  exact ⟨forget x,forget y,ambient f,⟨x,k,fun _ => rfl⟩,⟨y,j,fun _ => rfl⟩,
    zero f y,c,fun i => place τ i h,Absolute.support τ j h,t⟩

end Formula
end
end CasselsRelations.Arith
