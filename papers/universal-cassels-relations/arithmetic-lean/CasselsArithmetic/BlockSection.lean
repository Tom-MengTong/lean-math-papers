module

public import CasselsArithmetic.FrameTest
public import CasselsArithmetic.ScalarInject

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] {n r : ℕ}

/-- Make arbitrary basis lifts additive without choosing a module
structure on the ordinary Selmer group. -/
theorem lift_add (two : ∀ x : V, x+x = 0) (p : V →+ W)
    (f : Vec r →+ W) (sur : ∀ x, ∃ y, p y = f x) :
    ∃ l : Vec r →+ V, ∀ x, p (l x) = f x := by
  choose g hg using sur
  let l (x : Vec r) := ∑ i, if x i = 0 then 0 else g (unitVec i)
  have add (x y : Vec r) : l (x+y) = l x + l y := by
    unfold l
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases binary (x i) with h|h <;> rcases binary (y i) with k|k <;>
      simp [h,k,show (1:F)+1=0 by decide,two]
  refine ⟨AddMonoidHom.mk' l add,fun x => ?_⟩
  have eq : (∑ i, if x i = 0 then (0:Vec r) else unitVec i) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · rcases binary (x j) with h|h <;> simp [h,unitVec]
    · intro i _ h
      split <;> simp [unitVec,h.symm]
    · simp
  change p (l x) = f x
  unfold l
  rw [map_sum,← congrArg f eq,map_sum]
  simp only [apply_ite (⇑p),apply_ite (⇑f),map_zero,hg]

variable {I : Type} [Fintype I] {L : Tail n I} {q : Site n I → ℕ}

theorem section_on (two : ∀ x : V, x+x = 0) (p : V →+ ScalarH ℚ)
    (a : Vec r →ₗ[F] Vec n)
    (sur : ∀ x, ∃ y, ∃ u : ℚˣ, (u:ℚ) = targetRep q L (a x) ∧ p y = value u) :
    ∃ l : Vec r →+ V, ∀ x, ∃ u : ℚˣ, (u:ℚ) = targetRep q L (a x) ∧ p (l x) = value u := by
  choose y u hu hp using sur
  have add (x z : Vec r) : value (u (x+z)) = value (u x) + value (u z) := by
    rw [show value (u x) + value (u z) = value (u x * u z) by simp [value],
      value_eq_square,Units.val_mul,hu,hu,hu]
    have e : embed L (a (x+z),0) = embed L (a x,0) + embed L (a z,0) := by
      rw [← map_add,map_add]; simp
    unfold targetRep
    rw [e]
    exact_mod_cast scalar_add q 0 0 (embed L (a x,0)) (embed L (a z,0))
  obtain ⟨l,t⟩ := lift_add two p (AddMonoidHom.mk' (fun x => value (u x)) add)
    (fun x => ⟨y x,hp x⟩)
  exact ⟨l,fun x => ⟨u x,hu x,t x⟩⟩

end Blocks42
end
end CasselsRelations.Arith
