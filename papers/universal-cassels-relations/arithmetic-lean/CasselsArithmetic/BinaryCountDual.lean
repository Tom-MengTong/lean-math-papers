module

public import CasselsArithmetic.BalanceBasis

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BinaryCount
open QuotientAddGroup
local notation "F" => ZMod 2
set_option maxHeartbeats 650000

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

omit [AddCommGroup A] in
theorem card_of_injective [Finite B] (k : ∀ b : B, (2:ℕ) • b = 0)
    (f : A → (B →+ F)) (h : Function.Injective f) : Nat.card A ≤ Nat.card B := by
  let _ : Module F B := AddCommGroup.zmodModule k
  let d := (Module.Basis.ofVectorSpace F B).toDualEquiv
  apply Nat.card_le_card_of_injective (fun a => d.symm ((f a).toZModLinearMap 2))
  intro a b e
  have j : (f a).toZModLinearMap 2 = (f b).toZModLinearMap 2 := d.symm.injective e
  exact h (AddMonoidHom.ext fun x => LinearMap.congr_fun j x)

theorem lift_form [Finite A] (k : ∀ a : A, (2:ℕ) • a = 0)
    (b : A →+ A →+ F) (i : Function.Injective b) :
    Function.Surjective b := by
  let _ : Module F A := AddCommGroup.zmodModule k
  let d := (Module.Basis.ofVectorSpace F A).toDualEquiv
  let q : (A →+ F) → A := fun f => d.symm (f.toZModLinearMap 2)
  have iq : Function.Injective q := by
    intro f g e
    have v : f.toZModLinearMap 2 = g.toZModLinearMap 2 := d.symm.injective e
    exact AddMonoidHom.ext fun x => LinearMap.congr_fun v x
  intro z
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective (iq.comp i) (q z)
  exact ⟨x,iq hx⟩

theorem rank [Finite B] (R : B →+ (A →+ F))
    (k : ∀ b : B, (2:ℕ) • b = 0)
    (separate : ∀ a : A, (∀ x, R x a = 0) → a = 0) :
    Nat.card A ≤ Nat.card R.range := by
  let f : A → (R.range →+ F) := fun y => (AddMonoidHom.eval y).comp R.range.subtype
  have : Finite R.range := Finite.of_surjective _ R.rangeRestrict_surjective
  apply card_of_injective (B := ↥R.range) (fun x => Subtype.ext (show (2:ℕ) • x.val = 0 by
    obtain ⟨b,hb⟩ := x.property
    rw [← hb,← map_nsmul,k,map_zero])) f
  intro x y e
  apply sub_eq_zero.mp
  apply separate
  intro b
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun e (R.rangeRestrict b)

end BinaryCount
end
end CasselsRelations.Arith
