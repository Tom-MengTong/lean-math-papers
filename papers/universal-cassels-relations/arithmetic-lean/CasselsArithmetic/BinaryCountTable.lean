module

public import CasselsArithmetic.BinaryCountDual

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BinaryCount
open CasselsRelations.Frame
variable {P : Type} [Fintype P] {M : P → Type} [∀ p, AddCommGroup (M p)]
    {A : Type} [AddCommGroup A] (l : ∀ i, M i →+ (A →+ F))

def combine : (∀ i, M i) →+ (A →+ F) :=
  AddMonoidHom.mk' (fun w => ∑ i, l i (w i)) (by
    intro w u
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])

theorem combine_one (y : A) (k : ∀ w, combine l w y = 0) (j : P) (x : M j) :
    l j x y = 0 := by
  specialize k (Pi.single j x)
  change (∑ i, l i ((Pi.single j x : ∀ i, M i) i)) y = 0 at k
  rw [Finset.sum_eq_single j] at k
  · rwa [Pi.single_eq_same] at k
  · intro i _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  · simp

theorem combine_apply (w : ∀ i, M i) (y : A) :
    combine l w y = ∑ i, l i (w i) y := by
  change (∑ i, l i (w i)) y = _
  exact map_sum (AddMonoidHom.eval y) (fun i => l i (w i)) Finset.univ

end BinaryCount
end
end CasselsRelations.Arith
