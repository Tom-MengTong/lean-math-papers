module

public import CasselsArithmetic.DeltaChoice

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Primes CasselsRelations.Frame
local notation "G" => AbsoluteGaloisGroup ℚ

/-- The two signs in the algebraic closure, indexed additively. -/
def sign (a : F) : Closure := if a = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := ite_eq_left rfl
@[simp] theorem sign_one : sign 1 = -1 := ite_eq_right one_ne_zero

theorem sign_add (a b : F) : sign (a+b) = sign a * sign b := by
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    simp [show (1:F)+1 = 0 by decide]

theorem sign_inj : Function.Injective sign := by
  intro a b e
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    norm_num at *

theorem sign_ne (a : F) : sign a ≠ 0 := by
  rcases binary a with rfl|rfl <;> simp

/-- A reading is only intended to be used on nonzero squareclasses. -/
def Reads (σ : G) (x : Closure) (a : F) : Prop :=
  ∃ z : Closure, z^2 = x ∧ σ z = sign a * z

variable {σ : G} {x y : Closure} {a b : F}

theorem Reads.root (h : Reads σ x a) {z : Closure} (e : z^2 = x) :
    σ z = sign a * z := by
  obtain ⟨u,t,w⟩ := h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans t.symm) with rfl|rfl
  · exact w
  rw [map_neg,w,mul_neg]

theorem Reads.unique (h : Reads σ x a) (k : Reads σ x b) (e : x ≠ 0) : a = b := by
  obtain ⟨u,t,w⟩ := h
  have n : u ≠ 0 := fun z => e (by rw [← t,z];simp)
  exact sign_inj (mul_right_cancel₀ n (w.symm.trans (k.root t)))

theorem Reads.mul (h : Reads σ x a) (k : Reads σ y b) : Reads σ (x*y) (a+b) := by
  obtain ⟨u,t,w⟩ := h
  obtain ⟨v,s,r⟩ := k
  exact ⟨u*v,by rw [mul_pow,t,s],by rw [map_mul,w,r,sign_add]; ring⟩

theorem Reads.prod {I : Type} {S : Finset I} {f : I → Closure} {c : I → F}
    (p : ∀ i ∈ S, Reads σ (f i) (c i)) :
    Reads σ (∏ i ∈ S, f i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i S h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h]
    exact (p i (by simp)).mul (ih fun j e => p _ (Finset.mem_insert_of_mem e))

theorem Reads.square (h : σ x = x) : Reads σ (x^2) 0 := ⟨x,rfl, by simp [h]⟩

theorem Reads.unwrap (h : Reads σ (x*y^2) a) (f : σ y = y) (n : y ≠ 0) : Reads σ x a := by
  obtain ⟨z,t,u⟩ := h
  exact ⟨z/y,by rw [div_pow,t,mul_div_cancel_right₀ _ (pow_ne_zero 2 n)],
    by rw [map_div₀,u,f,mul_div_assoc]⟩

theorem Reads.div (h : Reads σ x a) (k : Reads σ y b) : Reads σ (x/y) (a+b) := by
  obtain ⟨u,t,w⟩ := h
  obtain ⟨v,s,r⟩ := k
  refine ⟨u/v,by rw [div_pow,t,s],?_⟩
  rw [map_div₀,w,r,sign_add]
  rcases binary b with rfl|rfl <;> simp [mul_div_assoc, div_neg_eq_neg_div]

theorem Reads.exists_bit (e : σ x = x) : ∃ a, Reads σ x a := by
  obtain ⟨u,t⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have r : (σ u)^2 = u^2 := by rw [← map_pow,t,e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp r with h|h
  · exact ⟨0,u,t,by simp [h]⟩
  exact ⟨1,u,t,by simp [h]⟩

end Mixed
end
end CasselsRelations.Arith
