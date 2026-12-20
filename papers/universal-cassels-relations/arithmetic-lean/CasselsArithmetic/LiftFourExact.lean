module

public import CasselsArithmetic.LiftFourPatch
public import CasselsArithmetic.LiftFourKernel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LiftFour
open Delta FourLift Absolute
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] {τ : Places}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "W" => Z1 G M
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "S₄" => X.selmerGroup (L := Loc) τ 4
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

open Filter
variable {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)} (f : Lift x)
  (b : ∀ v, Lift (localRep (τ v) x))
  (l : ∀ v, (b v).onCurve (FourLift.identity _))

include l in
theorem finite_errors : Restricted (errors f b) := by
  filter_upwards [cofinite_kummer X (by decide : (4:ℕ) ≠ 0) (H1pi _ _ f.a)] with p hp
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact (FourLift.ordinary _).mp
    (on_curve_sub _ _ _ (l (fp p)) (restricted _ _ _ (hp _)))

include l in
theorem errors_evaluate {s : S} (e : H1pi _ _ x = s.val) (t : S) :
    Evaluation τ s t (total (Plane.cups X τ (errors f b) t.val)) := by
  obtain ⟨y,j⟩ := QuotientAddGroup.mk'_surjective _ t.val
  change H1pi _ _ y = _ at j
  refine ⟨x,y,f,_,e,j,fun v => ⟨_,l v,?_⟩,rfl⟩
  rw [term,local_class,j]
  rfl

theorem equality (u : Complete X τ) (p : Exact X τ) :
    (pairing u).ker = (project X τ).range := by
  refine le_antisymm ?_ (inclusion u)
  intro s hs
  obtain ⟨x,e⟩ := QuotientAddGroup.mk'_surjective _ s.val
  obtain ⟨a⟩ := u s x e
  choose c h using FourLift.local_lift τ s e
  have k : Orthogonal τ (errors a c) := by
    intro t
    have i := read u (errors_evaluate a c h e t)
    change ZMod.toRatAddCircle 2 (pairing u s t) = _ at i
    rw [show pairing u s = 0 from hs,AddMonoidHom.zero_apply,map_zero] at i
    exact i.symm
  obtain ⟨g,j⟩ := resolve a c h (p _ (finite_errors a c h) k)
  exact ⟨⟨_,(criterion _).mpr j⟩,Subtype.ext ((of_lift g).trans e)⟩

end LiftFour
end
end CasselsRelations.Arith
