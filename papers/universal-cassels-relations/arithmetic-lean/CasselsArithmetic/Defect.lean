module

public import CasselsArithmetic.Reduction
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section

open QuotientAddGroup
variable {A B C Q : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup Q]
    (j : A →+ B) (f : B →+ C) (u : Q →+ C) (v : A →+ Q)

/-- In a commutative square, the kernel of the bottom quotient map
is the top image, provided that the left edge is onto and the right
edge has kernel already covered by that image. -/
theorem square_defect (comm : ∀ x, f (j x) = u (v x)) (onto : Function.Surjective v)
    (cover : ∀ y, f y = 0 → y ∈ j.range) :
    Function.Exact j ((mk' u.range).comp f) := by
  intro y
  rw [AddMonoidHom.comp_apply,mk'_apply,eq_zero_iff]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,rfl⟩ := onto z
    obtain ⟨b,hb⟩ := cover (y-j a) (by rw [map_sub,comm,hz,sub_self])
    exact ⟨b+a,by rw [map_add,hb,sub_add_cancel]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨v a,(comm a).symm⟩

variable (a : A) (ha : a+a = 0) (ex : Function.Exact j f)

def factorDefect (j : A →+ B) (f : B →+ C) (a : A) (ha : a+a = 0) (ex : Function.Exact j f) :
    B ⧸ pairSub (j a) (image_twice j a ha) →+ C :=
  lift _ f (by
    intro x e
    rw [AddMonoidHom.mem_ker]
    rcases (show x = 0 ∨ x = j a from e) with rfl|rfl
    · exact map_zero f
    · exact ex.apply_apply_eq_zero _)

theorem factor_exact : Function.Exact (pureProjection j a ha) (factorDefect j f a ha ex) := by
  intro x
  refine induction_on x fun y => ?_
  change f y = 0 ↔ ∃ z, pureProjection j a ha z = ↑y
  rw [ex y]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨↑z,rfl⟩
  · rintro ⟨z,hz⟩
    exact (ex y).mp ((congrArg (factorDefect j f a ha ex) hz).symm.trans (by
      induction z using QuotientAddGroup.induction_on with
      | _ w => exact ex.apply_apply_eq_zero w))

theorem factor_onto (s : Function.Surjective f) : Function.Surjective (factorDefect j f a ha ex) := by
  intro c
  obtain ⟨y,rfl⟩ := s c
  exact ⟨↑y,rfl⟩

/-- Evaluation by all additive binary characters, without a choice of basis. -/
def evalDefect (f : B →+ C) : B →+ (C →+ ZMod 2) →+ ZMod 2 where
  toFun b := { toFun := fun χ => χ (f b), map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_zero' := by ext χ;change χ (f 0) = 0;rw [map_zero,map_zero]
  map_add' b c := by ext χ;change χ (f (b+c)) = χ (f b) + χ (f c);rw [map_add,map_add]

theorem binary_separate (k : ∀ x : C, (2:ℕ) • x = 0) (y : B) :
    (∀ χ, evalDefect f y χ = 0) ↔ f y = 0 := by
  let _ := AddCommGroup.zmodModule k
  constructor
  · intro h
    exact (Module.forall_dual_apply_eq_zero_iff (ZMod 2) (f y)).mp fun χ => h χ.toAddMonoidHom
  · intro h χ
    change χ (f y) = 0
    rw [h,map_zero]

end
end CasselsRelations.Arith
