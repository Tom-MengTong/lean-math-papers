module

public import CasselsRelations.Radicals
public import CasselsRelations.Simultaneous

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace RankResult
open Module LinearMap Classical
variable {n r t : ℕ}

theorem full (le : r ≤ n) : ∃ P : Mix n r, finrank F (range P) = r := by
  obtain ⟨m,i⟩ := embed_of_dim (U := Dual F (Vec r)) (V := Vec n) (by
    rw [Subspace.dual_finrank_eq]
    simpa [Vec] using le)
  obtain ⟨P,e⟩ := m.exists_leftInverse_of_injective (ker_eq_bot.mpr i)
  have sur : Function.Surjective P := fun z => ⟨m z, DFunLike.congr_fun e z⟩
  refine ⟨P,?_⟩
  rw [range_eq_top.mpr sur,finrank_top,Subspace.dual_finrank_eq]
  simp [Vec]

theorem prescribed (le : t ≤ r) (ev : Even t) :
    ∃ C : Alt r, finrank F (range C.val) = t := by
  obtain ⟨m,i⟩ := embed_of_dim (U := Vec (r-t)) (V := Vec r) (by
    simp only [Vec,finrank_pi,Fintype.card_fin]
    omega)
  obtain ⟨C,c⟩ := Frame.prescribed_radical m i (by rwa [Nat.sub_sub_self le])
  have u := C.val.finrank_range_add_finrank_ker
  rw [c,finrank_range_of_inj i] at u
  simp only [Vec,finrank_pi,Fintype.card_fin] at u
  exact ⟨C,Nat.add_right_cancel (u.trans (Nat.add_sub_of_le le).symm)⟩

end RankResult
end
end CasselsRelations.Arith
