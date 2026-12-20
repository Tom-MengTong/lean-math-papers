module

public import CasselsArithmetic.LocalPoint

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
theorem nonsq_ne {x : k} (h : ¬IsSquare x) : x ≠ 0 :=
  fun e => h (e.symm ▸ (show IsSquare (0:k) from ⟨0,by simp⟩))

theorem nonsq_pair {x y : k} (a : ¬IsSquare x) (b : ¬IsSquare y) : IsSquare (x*y) := by
  apply (quadraticChar_one_iff_isSquare (mul_ne_zero (nonsq_ne a) (nonsq_ne b))).mp
  rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr a,
    quadraticChar_neg_one_iff_not_isSquare.mpr b]
  norm_num

/-- The fractional linear map z(x-u)/(x-v) misses z. It cannot inject
the nonsquares into themselves. This gives a point away from the roots. -/
theorem cubic_witness {u v z : k} (d : u ≠ v) (a : IsSquare u) (b : IsSquare v)
    (n : ¬IsSquare z) : ∃ x : k, ¬IsSquare x ∧
    x*(x-u)*(x-v) ≠ 0 ∧ IsSquare (x*(x-u)*(x-v)) := by
  let S := {x : k // ¬IsSquare x}
  have du (x : S) : x.val-u ≠ 0 := sub_ne_zero.mpr (fun e => x.property (e.symm ▸ a))
  have dv (x : S) : x.val-v ≠ 0 := sub_ne_zero.mpr (fun e => x.property (e.symm ▸ b))
  let f (x : S) := z * ((x.val-u)/(x.val-v))
  have h : ∃ x : S, IsSquare (f x) := by
    by_contra! no
    let g (x : S) : S := ⟨f x,no x⟩
    have inj : Function.Injective g := by
      intro x y e
      have eq : f x = f y := congrArg Subtype.val e
      have r := (div_eq_div_iff (dv x) (dv y)).mp (mul_left_cancel₀ (nonsq_ne n) eq)
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (x.val-y.val)*(u-v) = 0 by linear_combination r)).resolve_right
      exact sub_ne_zero.mpr d
    obtain ⟨x,ex⟩ := Finite.surjective_of_injective inj ⟨z,n⟩
    have e : f x = z := congrArg Subtype.val ex
    have r := (div_eq_iff (dv x)).mp (mul_left_cancel₀ (nonsq_ne n) (e.trans (mul_one z).symm))
    exact d (by linear_combination -r)
  obtain ⟨x,hx⟩ := h
  have t : ¬IsSquare ((x.val-u)/(x.val-v)) := by
    intro t
    apply n
    have w := hx.div t
    rwa [show f x / ((x.val-u)/(x.val-v)) = z from
      mul_div_cancel_right₀ z (div_ne_zero (du x) (dv x))] at w
  refine ⟨x.val,x.property,mul_ne_zero (mul_ne_zero (nonsq_ne x.property) (du x)) (dv x),?_⟩
  have r := (nonsq_pair x.property t).mul (show IsSquare ((x.val-v)*(x.val-v)) from ⟨_,rfl⟩)
  rw [show x.val*((x.val-u)/(x.val-v))*((x.val-v)*(x.val-v)) =
      x.val*(x.val-u)*(x.val-v) by have := dv x;field_simp] at r
  exact r

end
end CasselsRelations.Arith
