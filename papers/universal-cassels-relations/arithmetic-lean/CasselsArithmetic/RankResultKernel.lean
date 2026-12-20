module

public import CasselsRelations.Rank

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace RankResult
open Module LinearMap Classical
variable {K H V : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup V]
    [Module F K] [Module F H] [Module F V]
    (f : (K × H) ≃ₗ[F] V) (S : V →ₗ[F] Dual F V)
    (P : K →ₗ[F] Dual F H)

/-- The lower-right block in the chosen coordinates. -/
def bottom : H →ₗ[F] Dual F H :=
  (f.toLinearMap.comp (inr F K H)).dualMap.comp
    (S.comp (f.toLinearMap.comp (inr F K H)))

theorem bottom_apply (x y : H) : bottom f S x y = S (f (0,x)) (f (0,y)) := rfl

/-- Compare radicals before taking their dimensions. -/
theorem kernels (sym : ∀ x y, S x y = S y x)
    (mix : ∀ k a h, S (f (k,0)) (f (a,h)) = P k h) :
    ker (S.comp f.toLinearMap) = ker (block P (bottom f S)) := by
  ext ⟨k,h⟩
  rw [block_ker,mem_ker]
  change S (f (k,h)) = 0 ↔ _ ∧ _
  constructor
  · intro e
    constructor
    · apply LinearMap.ext
      intro a
      change P a h = 0
      rw [← mix a k h,sym,e]
      rfl
    apply LinearMap.ext
    intro b
    change P k b + bottom f S h b = 0
    rw [bottom_apply,← mix k 0 b,← LinearMap.add_apply,← map_add,← map_add]
    simpa using DFunLike.congr_fun e (f (0,b))
  rintro ⟨i,j⟩
  apply LinearMap.ext
  intro v
  obtain ⟨⟨a,b⟩,rfl⟩ := f.surjective v
  have u : S (f (k,h)) (f (a,0)) = 0 := by
    rw [sym,mix]
    exact DFunLike.congr_fun i a
  have w : P k b + bottom f S h b = 0 := DFunLike.congr_fun j b
  rw [bottom_apply,← mix k 0 b,← LinearMap.add_apply,← map_add,← map_add,
    show ((k,(0:H))+(0,h)) = (k,h) by simp] at w
  rw [show (a,b) = (a,(0:H))+(0,b) by simp,map_add,map_add,u,w,add_zero]
  rfl

end RankResult
end
end CasselsRelations.Arith
