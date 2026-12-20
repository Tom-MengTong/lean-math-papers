module

public import CasselsRelations.Symbols
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section
namespace CasselsRelations.Arith.Balance
open Primes Classical
noncomputable section
open Primes
variable {A : Type} [AddCommGroup A] (b : A →+ A →+ F)

def regular : Prop := ∀ x, (∀ y, b x y = 0) → x = 0

theorem symmetry (a : ∀ x, b x x = 0) (x y : A) : b x y = b y x := by
  have e := a (x+y)
  rw [map_add b,AddMonoidHom.add_apply,map_add,map_add,a,a,zero_add,add_zero] at e
  exact ((neg_eq_of_add_eq_zero_right e).symm.trans (neg_eq_of_add_eq_zero_left (twice _))).symm

/-- The restriction to H = {x,y}ᗮ. -/
def restrict (H : AddSubgroup A) : H →+ H →+ F where
  toFun u := (b u.val).comp H.subtype
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem split_card {B : Type} [AddCommGroup B] (f : A →+ B) (p : B → A)
    (s : ∀ x, f (p x) = x) : Nat.card A = Nat.card B * Nat.card f.ker := by
  let e : A ≃ B × f.ker :=
    { toFun := fun x => (f x,⟨x - p (f x),by rw [AddMonoidHom.mem_ker,map_sub,s,sub_self]⟩)
      invFun := fun x => x.2.val + p x.1
      left_inv := fun _ => sub_add_cancel _ _
      right_inv := by
        rintro ⟨z,u⟩
        have h : f (u.val + p z) = z := by rw [map_add,s,AddMonoidHom.mem_ker.mp u.property,zero_add]
        refine Prod.ext h (Subtype.ext ?_)
        change u.val + p z - p (f (u.val+p z)) = u.val
        rw [h,add_sub_cancel_right] }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

/-- Splitting off one non-degenerate plane multiplies the order by four. -/
theorem peel (a : ∀ x, b x x = 0) (p : regular b) (x y : A) (h : b x y = 1) :
    ∃ H : AddSubgroup A, Nat.card A = 4 * Nat.card H ∧ regular (restrict b H) := by
  let f := (b x).prod (b y)
  let r : F × F → A := fun w => (if w.1 = 0 then 0 else y) + (if w.2 = 0 then 0 else x)
  have rx : f x = (0,1) := Prod.ext (a x) ((symmetry b a y x).trans h)
  have ry : f y = (1,0) := Prod.ext h (a y)
  have s : ∀ z, f (r z) = z := by
    rintro ⟨i,j⟩
    rcases binary i with rfl | rfl <;> rcases binary j with rfl | rfl <;>
      simp [r,rx,ry,Prod.ext_iff]
  refine ⟨f.ker, (split_card f r s).trans ?_,?_⟩
  · simp only [Nat.card_prod,F,Nat.card_zmod]
  intro w hw
  have wx : b w.val x = 0 := (symmetry b a _ _).trans
    (congrArg Prod.fst (AddMonoidHom.mem_ker.mp w.property))
  have wy : b w.val y = 0 := (symmetry b a _ _).trans
    (congrArg Prod.snd (AddMonoidHom.mem_ker.mp w.property))
  apply Subtype.ext
  apply p
  intro z
  have v : b w.val (z - r (f z)) = 0 :=
    hw ⟨z - r (f z),by rw [AddMonoidHom.mem_ker,map_sub,s,sub_self]⟩
  have t : b w.val (r (f z)) = 0 := by
    dsimp only [r]
    split <;> split <;> simp [wx,wy]
  rwa [map_sub,t,sub_zero] at v

end
end CasselsRelations.Arith.Balance
