import Flip
import RankCount

open Matrix Module
noncomputable section
namespace FourSelmer.Flip

lemma parity (r : ℕ) (A : Mat (Fin r)) (h : Alt A) : Even A.rank := by
  induction r with
  | zero =>
    have hr := A.rank_le_card_width
    simp only [Fintype.card_fin] at hr
    rw [Nat.eq_zero_of_le_zero hr]; exact ⟨0,rfl⟩
  | succ r ih =>
    let e : Fin (r+1) ≃ (Fin r ⊕ Unit) :=
      finSumFinEquiv.symm.trans (.sumCongr (.refl _) finOneEquiv)
    let B := A.reindex e e
    have hs : B.IsSymm := (isSymm_reindex_iff e).2 h.1
    have hd : ∀ i, B i i = 0 := fun i => h.2 (e.symm i)
    let S := B.toBlocks₁₁
    have halt : Alt S :=
      ⟨(isSymm_fromBlocks_iff.mp (B.fromBlocks_toBlocks ▸ hs)).1,fun i => hd (.inl i)⟩
    let v := fun i => B (.inl i) (.inr ())
    have hb : B = fromBlocks S (replicateCol Unit v) (replicateRow Unit v)
        (of fun _ _ => (0 : F)) := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · exact hs.apply _ _
      · exact hd _
    rw [← rank_reindex e e A]
    change Even B.rank
    rw [hb]
    by_cases hv : v ∈ LinearMap.range S.mulVecLin
    · obtain ⟨x,hx⟩ := hv
      rw [← hx, mulVecLin_apply, halt.1.rank_fromBlocks_mulVec, quad halt, ite_eq_left rfl, add_zero]
      exact ih S halt
    · rw [halt.1.rank_fromBlocks_of_notMem_range hv]
      exact (ih S halt).add even_two

lemma parity_nul {r : ℕ} {A : Mat (Fin r)} (ha : Alt A) : nul A % 2 = r % 2 := by
  obtain ⟨k,hk⟩ := parity r A ha
  have hl := A.rank_le_card_width
  unfold nul
  rw [finrank_ker_mulVecLin, Fintype.card_fin]
  rw [Fintype.card_fin] at hl
  omega

#print axioms parity_nul
end FourSelmer.Flip
