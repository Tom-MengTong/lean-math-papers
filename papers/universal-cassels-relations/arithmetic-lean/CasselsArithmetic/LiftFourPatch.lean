module

public import CasselsArithmetic.LiftFourLocal
public import CasselsArithmetic.LiftFourShift
public import CasselsArithmetic.PlaneValue
public import CasselsArithmetic.ErrorCharacters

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
/-- Local classes taken modulo the Kummer image. -/
def Restricted (w : Plane.Errors X) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, w (fp p) ∈ (ordMap X (Loc (fp p))).range

def Orthogonal (τ : Places) (w : Plane.Errors X) : Prop :=
  ∀ t : X.selmerGroup (L := Loc) τ 2, total (Plane.cups X τ w t.val) = 0

def Global (τ : Places) (w : Plane.Errors X) : Prop :=
  ∃ z : H1 G V, ∀ v, w v - X.torsionRes (τ v) 2 z ∈ (ordMap X (Loc v)).range

/-- Exactness at the local terms. This is formulated before taking any
quotient of the two-Selmer group by torsion or by rational points. -/
def Exact (X : WeierstrassCurve ℚ) [X.IsElliptic] (τ : Places) : Prop :=
  ∀ w : Plane.Errors X, Restricted w → Orthogonal τ w → Global τ w

variable {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)} (f : Lift x)
  (b : ∀ v, Lift (localRep (τ v) x))

def errors (v : Place) : H1 (AbsoluteGaloisGroup (Loc v)) ((X⁄(Loc v)).TorsionCoeff 2) :=
  H1pi _ _ (diff (b v) (Quarta.loc (τ v) f))

theorem resolve (l : ∀ v, (b v).onCurve (FourLift.identity _))
    (g : Global τ (errors f b)) : ∃ a : Lift x, Everywhere τ a := by
  obtain ⟨z,h⟩ := g
  obtain ⟨u,m⟩ := QuotientAddGroup.mk'_surjective _ z
  change H1pi _ _ u = z at m
  refine ⟨shift f u, fun v => adjust (l v) _ ((FourLift.ordinary _).mpr ?_)⟩
  specialize h v
  have q : diff (b v) (Quarta.loc (τ v) (shift f u)) =
      diff (b v) (Quarta.loc (τ v) f) - localRep (τ v) u := by
    apply eq_sub_iff_add_eq.mpr
    have a := telescope (b v) (Quarta.loc (τ v) (shift f u)) (Quarta.loc (τ v) f)
    rwa [loc_diff,difference] at a
  rw [q,map_sub,local_class,m]
  exact h

end LiftFour
end
end CasselsRelations.Arith
