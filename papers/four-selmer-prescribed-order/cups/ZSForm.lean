import ZSRead
import XFLift

/-! A bilinear alternating form on the exact domain used by the
statistical model. Its construction is independent of any table or
arithmetic estimate. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith
open TauCeti ContCohomology FourSelmer.Flip FourSelmer.Reduction
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Split
open FourSelmer.Pick FourSelmer.Tier

def linearise {A : Type} [AddCommGroup A] [Module F A] (b : A →+ A →+ F) :
    A →ₗ[F] Module.Dual F A :=
  AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk'
    (fun x => AddMonoidHom.toZModLinearMap 2 (b x)) (by
      intro x y
      apply LinearMap.ext
      intro z
      exact DFunLike.congr_fun (map_add b x y) z))

variable {ν : Bool} {l k : ℤ} {p d : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(Pick.model ν l k p d).IsElliptic]
local notation "W" => Pick.model ν l k p d
variable {ρ : CasselsRelations.Arith.Places}

def asForm (u : Absolute.Complete W ρ) (τ : QFinPlaces) (σ : QRealPlace) :
    forms F (Two W τ σ) :=
  let e := (into W τ σ ρ 2).toAddMonoidHom
  ⟨linearise (((Absolute.pairing u).compl₂ e).comp e),fun x =>
    Absolute.alternating u rfl rfl (e x)⟩

theorem asForm_apply (u : Absolute.Complete W ρ) (x y : Two W τ σ) :
    (asForm u τ σ).val x y = first u x y := rfl

theorem first_pair (u : Absolute.Complete W ρ) (τ : QFinPlaces) (σ : QRealPlace)
    (h : LiftFour.Exact W ρ) :
    ∃ D : FirstPair W τ (fun _ : Unit => σ), ∀ x y, D.B.val x y = first u x y := by
  let B := asForm u τ σ
  have e (x : Two W τ σ) : x ∈ LinearMap.ker B.val ↔ Liftable x := by
    rw [first_criterion ρ u h,LinearMap.mem_ker]
    exact ⟨fun i y => LinearMap.congr_fun i y,fun i => LinearMap.ext i⟩
  suffices i : (sel W τ (fun _ : Unit => σ) 2).subtype '' (LinearMap.ker B.val : Set _) =
      down W '' (sel W τ (fun _ : Unit => σ) 4 : Set _) from
    ⟨⟨B,i⟩,fun _ _ => rfl⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,a,rfl⟩
    exact (e x).mp a
  intro y a
  have g := ((Tier.lift_iff W τ (fun _ : Unit => σ) (by norm_num) (by norm_num) y).mp a).1
  exact ⟨⟨y,g⟩,(e _).mpr a,rfl⟩

#print axioms asForm_apply
#print axioms first_pair
end FourSelmer.Split
