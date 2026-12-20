module

public import CasselsArithmetic.TwistSize

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

/-- In a plane of order four, different isotropic lifts of the same
nonzero reading determine the character detecting that reading. -/
theorem crossing {M A : Type} [AddCommGroup M] [AddCommGroup A]
    (P : M →+ M →+ F) (inj : Function.Injective P)
    (f : M →+ A) (card : Nat.card M = 4) (two : ∀ x : M, x+x = 0)
    {x y : M} (ne : x ≠ y) (n : f y ≠ 0) (q : f x = f y)
    (xx : P x x = 0) (yy : P y y = 0) (sym : P x y = P y x)
    (z : M) (b : F) (e : f z = 0 ↔ b = 0) : P (x-y) z = b := by
  have ny : y ≠ 0 := fun h => n (by rw [h,map_zero])
  have nx : x ≠ 0 := fun h => n (by rw [← q,h,map_zero])
  have span := span_four card (two y) nx ny ne
  have cross : P x y = 1 := by
    apply (binary _).resolve_left
    intro h
    apply nx
    apply inj
    rw [map_zero]
    ext a
    rcases span a with rfl|rfl|rfl|rfl <;> simp [xx,h]
  have fy : f y + f y = 0 := by rw [← map_add,two,map_zero]
  apply two_ext (by rw [Nat.card_eq_fintype_card,ZMod.card])
  rw [← e,map_sub,AddMonoidHom.sub_apply]
  rcases span z with rfl|rfl|rfl|rfl <;>
    simp only [map_add,map_zero,xx,yy,← sym,cross,q,fy] <;> simp [n]

variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
variable {W : WeierstrassCurve ℚ_[p]} [W.IsElliptic]

theorem local_cross {x y : Plane.Coh W 2}
    (f : Plane.Coh W 2 →+ ScalarH R) (card : Nat.card (Plane.Coh W 2) = 4)
    (ne : x ≠ y) (n : f y ≠ 0) (q : f x = f y)
    (xx : W.torsionWeilBrauerPairing 2 (two_unit R) x x = 0)
    (yy : W.torsionWeilBrauerPairing 2 (two_unit R) y y = 0)
    (z : Plane.Coh W 2) (b : F) (e : f z = 0 ↔ b = 0) :
    invMap R (W.torsionWeilBrauerPairing 2 (two_unit R) (x-y) z) =
      ZMod.toRatAddCircle 2 b := by
  rw [← W.toRatAddCircle_localTateWeilPairing]
  apply congrArg
  apply crossing _ (W.localTateWeilPairing_bijective 2 (two_unit R)).injective f card
    coh_double ne n q _ _ _ _ _ e
  · apply ZMod.toRatAddCircle_injective 2
    rw [W.toRatAddCircle_localTateWeilPairing,xx,map_zero,map_zero]
  · apply ZMod.toRatAddCircle_injective 2
    rw [W.toRatAddCircle_localTateWeilPairing,yy,map_zero,map_zero]
  · apply ZMod.toRatAddCircle_injective 2
    rw [W.toRatAddCircle_localTateWeilPairing,W.toRatAddCircle_localTateWeilPairing,symmetric_weil]

end Twist
end
end CasselsRelations.Arith
