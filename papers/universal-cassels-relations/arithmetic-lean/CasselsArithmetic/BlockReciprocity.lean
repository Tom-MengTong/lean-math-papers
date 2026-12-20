module

public import CasselsRelations.Restrictions

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open Finset
variable {I : Type} [Fintype I] {o : Old I} {n D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ}

theorem bit_sq (x : F) : x*x = x := by revert x; decide

/-- Reciprocity for any aligned tuple, even if the sign column is
not supplied by the original seed. -/
theorem symmetrize (a : Aligned o L q D) (x y : Column n I) :
    matrixForm L x y + matrixForm L y x = term (eps ∘ q) (eps ∘ q) x y := by
  choose g hg using a.roots
  rw [← a.matrix g hg,Matrix.toBilin'_apply,Matrix.toBilin'_apply,
    sum_comm (f := fun i j => y i * readMatrix q g D i j * x j)]
  have diag' : dot (eps ∘ q) (x*y) =
      ∑ i, ∑ j, if i = j then eps (q i) * (x i * y i) else 0 := by simp [dot]
  rw [term,diag',dot,dot,sum_mul]
  simp only [Function.comp_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,show y i * readMatrix q g D i i * x i =
        x i * readMatrix q g D i i * y i by ring,twice,
      show eps (q i) * x i * (eps (q i) * y i) = eps (q i) * (x i*y i) by
        rw [mul_mul_mul_comm,bit_sq],twice]
  have ne : q i ≠ q j := fun h => e (a.system.inj (mem_univ _) (mem_univ _) h)
  simp only [readMatrix,Matrix.of_apply,ite_eq_right e,ite_eq_right (Ne.symm e),zero_add]
  rw [Primes.reciprocity (a.system.prime i (mem_univ _)) (a.system.prime j (mem_univ _))
    (a.system.odd i (mem_univ _)) (a.system.odd j (mem_univ _)) ne]
  calc
    _ = eps (q i) * x i * (eps (q j) * y j) +
        (x i * nb (q i) (q j) * y j + x i * nb (q i) (q j) * y j) := by ring
    _ = _ := by rw [twice,add_zero]

theorem sign_K (a : Aligned o L q D) (x y : Vec n) :
    term (eps ∘ q) (eps ∘ q) (embed L (0,x)) (embed L (0,y)) = 0 := by
  rw [← symmetrize a,(matrix_left _).mpr ⟨x,rfl⟩,(matrix_left _).mpr ⟨y,rfl⟩,add_zero]

theorem sign_H (a : Aligned o L q D) (x y : Vec n) :
    term (eps ∘ q) (eps ∘ q) (embed L (x,0)) (embed L (y,0)) = 0 := by
  rw [← symmetrize a,(matrix_right _).mpr ⟨y,rfl⟩,(matrix_right _).mpr ⟨x,rfl⟩,add_zero]

end Blocks42
end
end CasselsRelations.Arith
