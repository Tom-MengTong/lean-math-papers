import XFLift

/-! Read the second statistic directly from actual four-Selmer.
The only compatibility assumption concerns liftability on the
marked classes of this single curve. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
open FourSelmer.Tier
variable {ν : Bool} {l k : ℤ} {p d : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(model ν l k p d).IsElliptic]
    (s : RowSize l k p d) (C : Covered τ σ ν l k p d)

theorem RowSize.projection_order (s : RowSize l k p d) (ν : Bool)
    (τ : QFinPlaces) (σ : QRealPlace) :
    Nat.card (down (model ν l k p d) ''
      (sel (model ν l k p d) τ (fun _ : Unit => σ) 4 : Set _)) =
      4 * 2^(realRow (rational τ σ) ν l k p d).j := by
  let _ := s.nonsingular ν
  obtain ⟨r,j,_,_,hj,hg⟩ := some_type (model ν l k p d) τ (fun _ : Unit => σ)
    (by norm_num) (by norm_num) (s.image ν) (s.finite_two ν τ σ)
  rw [realRow,dite_eq_left (s.nonsingular ν)]
  have e : (sampleRow (model ν l k p d) τ (fun _ : Unit => σ)).j = j :=
    GroupType.double_index _ hg
  exact hj.trans (congrArg (fun k : ℕ => 4*2^k) e.symm)

include s C

theorem Covered.null_order (t : LiftTest τ σ ν l k p d) :
    Nat.card (fullNull τ σ ν l k p d) = 4 * 2^(realRow (rational τ σ) ν l k p d).j := by
  let W := model ν l k p d
  let S := sel W τ (fun _ : Unit => σ)
  have e : (S 2).subtype '' {x : Two W τ σ | ∀ y, fullValue ν l k p d x y = 0} =
      down W '' (S 4 : Set _) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,h,rfl⟩
      exact ((C.lift_iff s).mp t x).mpr h
    intro y h
    have hy := ((Tier.lift_iff W τ (fun _ : Unit => σ) (by norm_num) (by norm_num) y).mp h).1
    exact ⟨⟨y,hy⟩,((C.lift_iff s).mp t _).mp h,rfl⟩
  rw [←s.projection_order ν τ σ,←e,Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ (show Function.Injective (S 2).subtype from Subtype.val_injective)]
  rfl

theorem Covered.actual_index (t : LiftTest τ σ ν l k p d) :
    let x := realRow (rational τ σ) ν l k p d
    (x.r,x.j) = fullIndex τ σ ν l k p d := by
  intro x
  rw [fullIndex,dite_eq_left (s.nonsingular ν),C.null_order s t,mul_comm,
    show 4 = (2:ℕ)^2 from rfl,←pow_add,Nat.log_pow (by decide : 1 < 2),Nat.add_sub_cancel]

#print axioms RowSize.projection_order
#print axioms Covered.null_order
#print axioms Covered.actual_index
end FourSelmer.Pick
