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

/-- A form inflated from the quotient retains its rank. -/
theorem quotient (C : H →ₗ[F] Dual F H)
    (van : ∀ k a h w, S (f (k,h)) (f (a,w)) = C h w) :
    finrank F (range S) = finrank F (range C) := by
  have e : ker (S.comp f.toLinearMap) = ker (C.comp (snd F K H)) := by
    ext ⟨k,h⟩
    rw [mem_ker,mem_ker]
    change S (f (k,h)) = 0 ↔ C h = 0
    constructor
    · intro z
      apply LinearMap.ext
      intro w
      rw [← van k 0 h w,z]
      rfl
    intro z
    apply LinearMap.ext
    intro v
    obtain ⟨⟨a,w⟩,rfl⟩ := f.surjective v
    rw [van,z]
    rfl
  have m := (S.comp f.toLinearMap).finrank_range_add_finrank_ker
  have n := (C.comp (snd F K H)).finrank_range_add_finrank_ker
  rw [range_comp_of_range_eq_top _ f.range,e] at m
  rw [range_comp_of_range_eq_top _ (range_eq_top.mpr
    (show Function.Surjective (snd F K H) from fun h => ⟨(0,h),rfl⟩))] at n
  omega

omit [FiniteDimensional F K] [FiniteDimensional F H] in
/-- On the right kernel, changing either lift gives no correction. -/
theorem lifts (sym : ∀ x y, S x y = S y x)
    (mix : ∀ k a h, S (f (k,0)) (f (a,h)) = P k h)
    (x y : ker P.flip) (a b : K) :
    S (f (a,x.val)) (f (b,y.val)) = restricted P (bottom f S) x y := by
  have h : P a y.val = 0 := DFunLike.congr_fun (mem_ker.mp y.property) a
  have e : P b x.val = 0 := DFunLike.congr_fun (mem_ker.mp x.property) b
  rw [show (a,x.val) = (a,(0:H))+(0,x.val) by simp,map_add,map_add,
    LinearMap.add_apply,mix,h,zero_add,sym,show (b,y.val) = (b,(0:H))+(0,y.val) by simp,
    map_add,map_add,LinearMap.add_apply,mix,e,zero_add,sym]
  rfl

end RankResult
end
end CasselsRelations.Arith
