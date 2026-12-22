import FourType

noncomputable section
namespace FourSelmer.GroupType
variable {G : Type*} [AddCommGroup G]

def evenDigit (x : ZMod 2) : ZMod 4 := 2 * x.val

lemma twice_count {u v : ℕ} (e : G ≃+ shape u v) :
    Nat.card (Set.range (fun g : G => (2:ℕ) • g)) = 2^v := by
  let m (z : Fin v → ZMod 2) := e.symm (0, fun i => evenDigit (z i))
  have hi : Function.Injective m := by
    intro z w he
    have h := congrArg Prod.snd (e.symm.injective he)
    funext i
    exact (show ∀ a b, evenDigit a = evenDigit b → a = b by decide) _ _ (congrFun h i)
  have hs : Set.range (fun g : G => (2:ℕ) • g) = Set.range m := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      have h (i : Fin v) : ∃ z, evenDigit z = 2 • (e g).2 i :=
        (show ∀ a : ZMod 4, ∃ z, evenDigit z = 2 • a by decide) _
      choose z hz using h
      refine ⟨z, e.injective ?_⟩
      unfold m
      rw [AddEquiv.apply_symm_apply, map_nsmul]
      apply Prod.ext
      · funext i
        exact (show ∀ a : ZMod 2, 0 = 2 • a by decide) ((e g).1 i)
      · exact funext hz
    · rintro ⟨z,rfl⟩
      refine ⟨e.symm (0, fun i => ((z i).val : ZMod 4)), e.injective ?_⟩
      unfold m
      rw [map_nsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      apply Prod.ext
      · change (2:ℕ) • (0 : Fin u → ZMod 2) = 0
        simp
      · funext i
        exact (show ∀ a : ZMod 2, 2 • (a.val : ZMod 4) = evenDigit a by decide) (z i)
  rw [hs, Nat.card_range_of_injective hi, Nat.card_fun, Nat.card_fin, Nat.card_zmod]

theorem identify [Finite G] {r j : ℕ} (h : ∀ g : G, 4 • g = 0)
    (hc : Nat.card G = 2^(r+2+j))
    (hd : Nat.card (Set.range (fun g : G => (2:ℕ) • g)) = 2^j) :
    Nonempty (G ≃+ shape (r+2-j) j) := by
  obtain ⟨u,v,⟨e⟩⟩ := decompose G h
  rw [twice_count e, pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)] at hd
  subst v
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_zmod, Nat.card_zmod, Nat.card_fin, Nat.card_fin, show 4 = (2:ℕ)^2 by decide,
    ← pow_mul, ← pow_add, pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)] at hc
  rw [show r+2-j = u by omega]
  exact ⟨e⟩

#print axioms identify
end FourSelmer.GroupType
