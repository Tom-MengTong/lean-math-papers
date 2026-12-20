module

public import CasselsArithmetic.RankResultMatrices
public import CasselsArithmetic.MainResultChoices

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace RankResult
open Module LinearMap Classical
open MainResult
variable {U B : Type} [AddCommGroup U] [Module F U] [AddCommMonoid B] [Module F B]

theorem insert (L : Submodule F U) {z : U} (e : z ∉ L) (c : B) :
    ∃ u : (U ⧸ L) →ₗ[F] B, via L u z = c := by
  have h : L.mkQ z ≠ 0 := mt (Submodule.Quotient.mk_eq_zero _).mp e
  obtain ⟨v,p⟩ := Projective.exists_dual_eq_one F h
  refine ⟨v.smulRight c,?_⟩
  rw [via_apply,smulRight_apply,p,one_smul]

variable (A : Flag U) {n r t : ℕ}

theorem cross_choice {z : A.J} (e : z.val ∉ A.J₀) (le : r ≤ n) :
    ∃ p : Choices A n r, finrank F (range (p.cross z)) = r := by
  obtain ⟨P,k⟩ := full le
  obtain ⟨v,x⟩ := insert (A.J₀.comap A.J.subtype) (z := z) e P
  exact ⟨⟨0,v,0⟩,by change finrank F (range (via _ v z)) = r;rw [x,k]⟩

theorem right_choice {z : A.J₀} (e : z.val ∉ A.J₁) (le : t ≤ r) (ev : Even t) :
    ∃ p : Choices A n r, finrank F (range (p.right z).val) = t := by
  obtain ⟨P,k⟩ := prescribed le ev
  obtain ⟨v,x⟩ := insert (A.J₁.comap A.J₀.subtype) (z := z) e P
  exact ⟨⟨0,0,v⟩,by change finrank F (range (via _ v z).val) = t;rw [x,k]⟩

end RankResult
end
end CasselsRelations.Arith
