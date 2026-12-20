module

public import CasselsArithmetic.RankResultFormula

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace RankResult
open Module LinearMap Classical
variable {K H V : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup V]
    [Module F K] [Module F H] [Module F V]
    (f : (K × H) ≃ₗ[F] V) (S : V →ₗ[F] Dual F V)
    (P : K →ₗ[F] Dual F H)

/-- Given a splitting with totally isotropic first factor,
the restrictions across the two factors determine the leading term
in the rank, independently of the lifts. -/
def mixed : K →ₗ[F] Dual F H :=
  (f.toLinearMap.comp (inr F K H)).dualMap.comp
    (S.comp (f.toLinearMap.comp (inl F K H)))

theorem mixed_apply (k : K) (h : H) : mixed f S k h = S (f (k,0)) (f (0,h)) := rfl

theorem split (zero : ∀ k a, S (f (k,0)) (f (a,0)) = 0) (k a : K) (h : H) :
    S (f (k,0)) (f (a,h)) = mixed f S k h := by
  rw [mixed_apply,show (a,h) = (a,(0:H)) + (0,h) by simp,map_add,map_add,zero,zero_add]

/-- An intrinsic bound in terms of the codimension. -/
theorem bound [FiniteDimensional F V] (A : Submodule F V)
    (sym : ∀ x y, S x y = S y x)
    (zero : ∀ x ∈ A, ∀ y ∈ A, S x y = 0) :
    finrank F (range S) ≤ 2 * finrank F (V ⧸ A) := by
  obtain ⟨B,e⟩ := A.exists_isCompl
  let g := Submodule.prodEquivOfIsCompl A B e
  have mem (k : A) : g (k,0) ∈ A := by
    change k.val + (0 : B).val ∈ A
    simp
  have q := limits g S (mixed g S) sym (split g S
    (fun k a => zero _ (mem k) _ (mem a)))
  have b := A.finrank_quotient_add_finrank
  have d := Submodule.finrank_add_eq_of_isCompl e
  omega

end RankResult
end
end CasselsRelations.Arith
