module

public import CasselsArithmetic.RankResultKernel

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace RankResult
open Module LinearMap Classical
variable {K H V : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup V]
    [Module F K] [Module F H] [Module F V]
    (f : (K × H) ≃ₗ[F] V) (S : V →ₗ[F] Dual F V)
    (P : K →ₗ[F] Dual F H)

variable [FiniteDimensional F K] [FiniteDimensional F H]

theorem actual_rank (sym : ∀ x y, S x y = S y x)
    (mix : ∀ k a h, S (f (k,0)) (f (a,h)) = P k h) :
    finrank F (range S) = finrank F (range (block P (bottom f S))) := by
  have a := (S.comp f.toLinearMap).finrank_range_add_finrank_ker
  rw [range_comp_of_range_eq_top _ f.range,kernels f S P sym mix] at a
  have b := (block P (bottom f S)).finrank_range_add_finrank_ker
  omega

/-- The rank formula for a pairing in arbitrary split coordinates. -/
theorem formula (sym : ∀ x y, S x y = S y x)
    (mix : ∀ k a h, S (f (k,0)) (f (a,h)) = P k h) :
    finrank F (range S) = 2 * finrank F (range P) +
      finrank F (range (restricted P (bottom f S))) := by
  rw [actual_rank f S P sym mix,block_rank]

theorem limits (sym : ∀ x y, S x y = S y x)
    (mix : ∀ k a h, S (f (k,0)) (f (a,h)) = P k h) :
    2 * finrank F (range P) ≤ finrank F (range S) ∧
      finrank F (range S) ≤ finrank F (range P) + finrank F H := by
  have h := (restricted P (bottom f S)).finrank_range_add_finrank_ker
  have v := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker P.flip)
  rw [dualAnnihilator_ker_eq_range_flip,LinearMap.flip_flip] at v
  rw [formula f S P sym mix]
  omega

end RankResult
end
end CasselsRelations.Arith
