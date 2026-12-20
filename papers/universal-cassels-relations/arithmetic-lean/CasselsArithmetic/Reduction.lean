module

public import CasselsArithmetic.Descent

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section

/-! Passing a short piece A → B → C to its pure quotients.
The right hand term is an actual subgroup of C / ⟨g b⟩. -/
open QuotientAddGroup
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable (f : A →+ B) (g : B →+ C) (b : B) (hb : b+b = 0)

include hb in
theorem image_twice : g b + g b = 0 := by rw [← map_add,hb,map_zero]

def pureProjection (g : B →+ C) (b : B) (hb : b+b = 0) :
    B ⧸ pairSub b hb →+ C ⧸ pairSub (g b) (image_twice g b hb) :=
  lift _ ((mk' _).comp g) (by
    intro x h
    rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,mk'_apply,eq_zero_iff]
    change g x = 0 ∨ g x = g b
    rcases (show x = 0 ∨ x = b from h) with rfl|rfl <;> simp)

theorem projection_zero (x : B) :
    pureProjection g b hb x = 0 ↔ g x = 0 ∨ g x = g b :=
  (eq_zero_iff (N := pairSub (g b) (image_twice g b hb)) (g x))

def pureInclusion (f : A →+ B) (b : B) (hb : b+b = 0) :
    A ⧸ f.ker →+ B ⧸ pairSub b hb :=
  lift _ ((mk' _).comp f) (by
    intro x h
    rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,AddMonoidHom.mem_ker.mp h,map_zero])

theorem reduced_exact (ex : Function.Exact f g) (ne : g b ≠ 0) :
    Function.Injective (pureInclusion f b hb) ∧
    Function.Exact (pureInclusion f b hb) (pureProjection g b hb).rangeRestrict ∧
    Function.Surjective (pureProjection g b hb).rangeRestrict := by
  have test (x : A ⧸ f.ker) : pureInclusion f b hb x = 0 → x = 0 := by
    refine induction_on x fun a e => ?_
    change (↑(f a) : B ⧸ pairSub b hb) = 0 at e
    rcases (show f a = 0 ∨ f a = b from (eq_zero_iff _).mp e) with h|h
    · exact (eq_zero_iff _).mpr h
    · exact (ne (h ▸ ex.apply_apply_eq_zero a)).elim
  refine ⟨fun x y e => sub_eq_zero.mp (test _ (by rw [map_sub,e,sub_self])),?_,
    AddMonoidHom.rangeRestrict_surjective _⟩
  intro x
  refine induction_on x fun y => ?_
  rw [← Subtype.val_inj]
  change pureProjection g b hb y = 0 ↔ ∃ a, pureInclusion f b hb a = ↑y
  rw [projection_zero]
  constructor
  · rintro (h|h)
    · obtain ⟨a,ea⟩ := (ex y).mp h
      exact ⟨↑a,congrArg (mk' (pairSub b hb)) ea⟩
    · obtain ⟨a,ea⟩ := (ex (y-b)).mp (by rw [map_sub,h,sub_self])
      refine ⟨↑a,?_⟩
      change mk' (pairSub b hb) (f a) = mk' (pairSub b hb) y
      rw [ea,map_sub,show mk' (pairSub b hb) b = 0 from (eq_zero_iff _).mpr (Or.inr rfl), sub_zero]
  · rintro ⟨a,ea⟩
    rw [← projection_zero,← ea]
    refine induction_on a fun z => ?_
    exact (projection_zero g b hb (f z)).mpr (Or.inl (ex.apply_apply_eq_zero z))

end
end CasselsRelations.Arith
