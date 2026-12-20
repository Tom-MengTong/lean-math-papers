module

public import CasselsArithmetic.BlockSection
public import CasselsArithmetic.DefectSize

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] {n r : ℕ}

theorem basis (i : Vec n →+ V) (j : Vec r →+ V) (p : V →+ W)
    (inj : Function.Injective i) (ex : Function.Exact i p)
    (detect : ∀ x, p (j x) = 0 → x = 0)
    (size : Nat.card V = 2^n * 2^r) :
    Function.Bijective (i.coprod j) := by
  have hf : Finite V := Nat.finite_of_card_ne_zero (by rw [size]; positivity)
  apply Function.Injective.bijective_of_nat_card_le
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x,y⟩ e
    change i x + j y = 0 at e
    have z := congrArg p e
    rw [map_add,ex.apply_apply_eq_zero x,zero_add,map_zero] at z
    have hz := detect y z
    rw [hz,map_zero,add_zero] at e
    exact Prod.ext (inj (e.trans (map_zero i).symm)) hz
  · rw [Nat.card_prod,card_vec,card_vec,size]

theorem ker_count {G : Alt n} (a : Vec r →ₗ[F] Vec n)
    (inj : Function.Injective a) (rad : LinearMap.ker G.val = LinearMap.range a) :
    Nat.card (LinearMap.ker G.val).toAddSubgroup = 2^r := by
  rw [rad]
  exact (Nat.card_congr (LinearEquiv.ofInjective a inj).toEquiv).symm.trans (card_vec r)

end Blocks42
end
end CasselsRelations.Arith
