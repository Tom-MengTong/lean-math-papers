module

public import CasselsArithmetic.FourLiftPoint
public import CasselsArithmetic.DeltaCancel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MarkedCup
open Delta
variable {K : Type} [Field K] {X Y : WeierstrassCurve K} (m : Mark X Y)
  {x y : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup K
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

def applyTwo (x : Z) : Z1 G (Y.TorsionCoeff 2) :=
  ⟨fun σ => m.two (x.val σ),mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp
    (mem_Z1_iff.mp x.property).1,by
      intro g h
      dsimp only
      rw [(mem_Z1_iff.mp x.property).2,map_add,map_smul]⟩⟩

theorem apply_class (x : Z) :
    H1pi _ _ (applyTwo m x) = explicitCoeff1 _ _ m.two continuous_of_discreteTopology
      (H1pi _ _ x) := by
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.mk'_apply,explicitCoeff1_mk]
  apply congrArg (H1pi _ _)
  apply Subtype.ext
  funext σ
  erw [cocyclesMap1_apply]
  rfl

def push (f : Lift x) : Lift (applyTwo m x) where
  a := ⟨fun σ => m.f (f.a.val σ),mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp
    (mem_Z1_iff.mp f.a.property).1,by
      intro g h
      dsimp only
      rw [(mem_Z1_iff.mp f.a.property).2,map_add,m.act]⟩⟩
  twice σ := by
    change (2:ℕ) • m.f (f.a.val σ) = up Y (m.two (x.val σ))
    rw [← map_nsmul,f.twice,m.on_two]

theorem on_target (f : Lift x) (w : f.onCurve m) :
    (push m f).onCurve (FourLift.identity _) := w

theorem push_diff (f g : Lift x) :
    diff (push m f) (push m g) = applyTwo m (diff f g) := by
  apply Subtype.ext
  funext σ
  apply inj Y
  rw [diff_eq]
  change m.f (g.a.val σ) - m.f (f.a.val σ) = up Y (m.two ((diff f g).val σ))
  rw [m.on_two,diff_eq,map_sub]

theorem term_eq [CharZero K] [X.IsElliptic] [Y.IsElliptic]
    (f g : Lift x) (y : Z) : term (applyTwo m y) (push m f) (push m g) = term y f g := by
  rw [term,term,push_diff,apply_class,apply_class,Plane.brauer _ m.injective]

end MarkedCup
end
end CasselsRelations.Arith
