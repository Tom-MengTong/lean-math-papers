import RankZero
namespace FourSelmer.GroupType.Rows
variable {R A G H : Type} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H] (D : Rows R A G H)

theorem zero_projection [AddGroup.FG R] [Finite A]
    (ht : Nat.card {x : R | (2:ℕ) • x = 0} = 4)
    (hi : Nat.card (D.k '' {x : R | (2:ℕ) • x = 0}) = 4) :
    Nat.card D.p.range = 4 ↔ Finite R ∧ ∀ x, (2:ℕ) • D.b x = 0 := by
  have hk := kummer_min D.k D.ker2 ht hi
  have hl : 4 ≤ Nat.card D.k.range := by
    rw [←hi,Nat.card_coe_set_eq]
    change _ ≤ Nat.card (D.k.range : Set A)
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (fun _ ⟨x,_,hx⟩ => ⟨x,hx⟩)
  rw [D.pi_count,←hk]
  let u := fun x : G => (2:ℕ) • D.b x
  constructor
  · intro h
    have hp : 0 < Nat.card (Set.range u) := by
      by_contra! hn
      change Nat.card D.k.range * Nat.card (Set.range u) = 4 at h
      rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h
      contradiction
    have he : Nat.card D.k.range = 4 :=
      le_antisymm ((Nat.le_mul_of_pos_right _ hp).trans h.le) hl
    rw [he] at h
    have hu : Nat.card (Set.range u) = 1 := by unfold u; omega
    have : Subsingleton (Set.range u) := (Nat.card_eq_one_iff_unique.mp hu).1
    refine ⟨he,fun x => ?_⟩
    exact (congrArg Subtype.val (Subsingleton.elim (⟨u x,x,rfl⟩ : Set.range u)
      ⟨u 0,0,rfl⟩)).trans (by simp [u])
  · rintro ⟨he,h⟩
    rw [he]; simp [h,Set.range_const]

#print axioms zero_projection
end FourSelmer.GroupType.Rows
