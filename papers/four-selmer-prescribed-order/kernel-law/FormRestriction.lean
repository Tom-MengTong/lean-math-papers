import BlockRadical
import AltLaw

open Module LinearMap
noncomputable section
namespace FourSelmer.Reduction
variable {F X Y H : Type} [Field F]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup H] [Module F H]

def forms (F Y : Type) [Field F] [AddCommGroup Y] [Module F Y] :
    Submodule F (Y →ₗ[F] Dual F Y) where
  carrier := {V | ∀ y, V y y = 0}
  zero_mem' := by intro y; rfl
  add_mem' := by
    intro V W hv hw y
    change V y y + W y y = 0
    rw [hv y, hw y, add_zero]
  smul_mem' := by
    intro a V hv y
    change a • V y y = 0
    rw [hv y, smul_zero]

def restrictForm (Q : Y →ₗ[F] H) : forms F Y →ₗ[F] forms F (ker Q) where
  toFun V := ⟨cut Q V.val, fun y => V.property y.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_surj (Q : Y →ₗ[F] H) : Function.Surjective (restrictForm Q) := by
  obtain ⟨g, hg⟩ := (ker Q).subtype.exists_leftInverse_of_injective (ker Q).ker_subtype
  have rev (x : ker Q) : g x.val = x := DFunLike.congr_fun hg x
  intro W
  refine ⟨⟨g.dualMap.comp (W.val.comp g), fun y => W.property (g y)⟩, ?_⟩
  apply Subtype.ext
  ext x y
  change W.val (g x.val) (g y.val) = W.val x y
  rw [rev, rev]

def fibers (f : X →ₗ[F] Y) (h : Function.Surjective f) (a : X) :
    X ≃ Y × ker f where
  toFun x := (f (x + a), ⟨x + a - (h (f (x+a))).choose, by
    rw [mem_ker, map_sub, (h _).choose_spec, sub_self]⟩)
  invFun y := y.2.val + (h y.1).choose - a
  left_inv x := by simp
  right_inv := by
    rintro ⟨y,k⟩
    have hk : f k.val = 0 := k.property
    have e : f (k.val + (h y).choose - a + a) = y := by
      rw [sub_add_cancel, map_add, hk, (h y).choose_spec, zero_add]
    refine Prod.ext e (Subtype.ext ?_)
    change k.val + (h y).choose - a + a - (h (f (k.val + (h y).choose - a + a))).choose = k.val
    rw [e, sub_add_cancel, add_sub_cancel_right]

theorem uniform_linear (f : X →ₗ[F] Y) (h : Function.Surjective f) (a : X) [Finite X]
    (p : Y → Prop) :
    (Nat.card {y : Y // p y} : ℚ) / Nat.card Y =
    (Nat.card {x : X // p (f (x+a))} : ℚ) / Nat.card X :=
  Flip.uniform_product (fibers f h a) p

def lawOnFibers {A B : Type} (f : A → B) : Prop :=
  ∀ p : B → Prop, (Nat.card {y : B // p y} : ℚ) / Nat.card B =
    (Nat.card {x : A // p (f x)} : ℚ) / Nat.card A

theorem affine_uniform (f : X →ₗ[F] Y) (h : Function.Surjective f) (a : X) [Finite X] :
    lawOnFibers (fun x => f (x+a)) := uniform_linear f h a

section
variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B] [Module F A] [Module F B]

def balanced (f : A →ₗ[F] B) := ∀ [Finite A] (a : A), lawOnFibers (fun x => f (x+a))

lemma balanced_of_surj {f : A →ₗ[F] B} (h : Function.Surjective f) : balanced f := by
  intro inst a
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup F
  let _ : AddCommGroup B := Module.addCommMonoidToAddCommGroup F
  exact affine_uniform (F := F) (X := A) (Y := B) f h a

end

theorem cut_uniform (Q : Y →ₗ[F] H) : balanced (restrictForm Q) :=
  balanced_of_surj (f := restrictForm Q) (restrict_surj Q)

#print axioms cut_uniform
end FourSelmer.Reduction
