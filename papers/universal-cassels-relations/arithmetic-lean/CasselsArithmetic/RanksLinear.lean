module

public import CasselsArithmetic.StatementDegree

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace Ranks
open Module LinearMap Classical Primes CasselsRelations.Frame
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {W Z : Type} [AddCommGroup W] [Module F W] [Finite W]
    [AddCommGroup Z] [Module F Z]

/-- Restrict an alternating binary form to a complement of its radical.
This gives an intrinsic parity test even for a singular form. -/
theorem even_rank (S : W →ₗ[F] Dual F W) (alt : IsAlt S)
    (sym : ∀ x y, S x y = S y x) : Even (finrank F (range S)) := by
  obtain ⟨B,h⟩ := (ker S).exists_isCompl
  let b : B →+ B →+ F :=
    AddMonoidHom.mk' (fun x : B => (S x.val).toAddMonoidHom.comp B.subtype.toAddMonoidHom)
      (by intro x y; ext z; simp)
  have p : Balance.regular b := by
    intro x hx
    have m : x.val ∈ ker S := by
      rw [mem_ker]
      apply LinearMap.ext
      intro y
      have yu : y ∈ ker S ⊔ B := by rw [h.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp yu
      change S x.val (u + v) = 0
      rw [map_add,sym x.val u,mem_ker.mp hu,LinearMap.zero_apply,zero_add]
      exact hx ⟨v,hv⟩
    exact Subtype.ext (Submodule.disjoint_def.mp h.disjoint x.val m x.property)
  obtain ⟨k,hk⟩ := Balance.alternating_card b (fun x => alt x.val) p
  let f := LinearEquiv.ofFinrankEq (R := F) (Vec (finrank F B)) B (by simp [Vec])
  have a := (Nat.card_congr f.toEquiv).trans hk
  rw [card_vec] at a
  have sz := Nat.pow_right_injective (by decide : 1 < (2:ℕ)) a
  have sum := Submodule.finrank_add_eq_of_isCompl h
  have r := S.finrank_range_add_finrank_ker
  exact ⟨k,by omega⟩

theorem transport (f : W ≃ₗ[F] Z) (S : Z →ₗ[F] Dual F Z) (C : W →ₗ[F] Dual F W)
    (e : ∀ x y, S (f x) (f y) = C x y) : finrank F (range S) = finrank F (range C) := by
  have k : ker (S.comp f.toLinearMap) = ker C := by
    ext x
    simp only [mem_ker,comp_apply,LinearEquiv.coe_coe]
    constructor
    · intro z
      exact LinearMap.ext fun y => by rw [← e,z];rfl
    intro z
    apply LinearMap.ext
    intro v
    obtain ⟨y,rfl⟩ := f.surjective v
    rw [e,z]
    rfl
  have h := (S.comp f.toLinearMap).finrank_range_add_finrank_ker
  rw [range_comp_of_range_eq_top _ f.range,k] at h
  exact Nat.add_right_cancel (h.trans C.finrank_range_add_finrank_ker.symm)

end Ranks
end
end CasselsRelations.Arith
