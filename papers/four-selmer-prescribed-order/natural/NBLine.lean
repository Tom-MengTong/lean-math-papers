import NBFixed

/-! A proper, nonzero cofavored subgroup would yield a stable
cyclic subgroup of order four. -/
noncomputable section
namespace FourSelmer.Favored
variable {G M : Type} [AddCommGroup M]
variable {A : G → M →+ M} {T : AddSubgroup M}

lemma small (p : Nat.card (two M) = 4) (i : T ≤ two M) (a : T ≠ ⊥) (b : T ≠ two M) :
    ∃ y : M, y ∈ T ∧ y ≠ 0 ∧ ∀ z ∈ T, z = 0 ∨ z = y := by
  have : Finite (two M) := (Nat.card_pos_iff.mp (p.symm ▸ (by decide : 0<4))).2
  have l := AddSubgroup.card_dvd_of_le i
  rw [p] at l
  have card : Nat.card T = 2 := by
    obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m:=2)).mp l
    interval_cases k
    · have s := (Nat.card_eq_one_iff_unique.mp (by exact e : Nat.card T = 1)).1
      exact absurd (T.nontrivial_iff_ne_bot.mpr a) (not_nontrivial_iff_subsingleton.mpr s)
    · exact e
    exact (b (AddSubgroup.eq_of_le_of_card_ge i (by rw [p,e];decide))).elim
  obtain ⟨y,n,u⟩ := (Nat.card_eq_two_iff' (0 : T)).mp card
  refine ⟨y,y.property,fun t => n (Subtype.ext t),fun z hz => ?_⟩
  by_cases g : z=0
  · exact Or.inl g
  exact Or.inr (congrArg Subtype.val (u ⟨z,hz⟩ (fun t => g (congrArg Subtype.val t))))

def NoFour (A : G → M →+ M) : Prop :=
  ∀ x : M, (4:ℕ) • x = 0 → (∀ σ, A σ x = x ∨ A σ x = -x) → (2:ℕ) • x = 0

lemma sign_of_mem {x y : M} (d : (2:ℕ) • x = y) (e : (2:ℕ) • y = 0)
    {z : M} (c : z - x = 0 ∨ z - x = y) : z = x ∨ z = -x := by
  rcases c with c|c
  · exact Or.inl (sub_eq_zero.mp c)
  right
  apply sub_left_injective (b:=x)
  change z-x = -x-x
  rw [c,sub_eq_add_neg,←neg_add,←two_nsmul,d]
  rw [two_nsmul] at e
  exact (neg_eq_of_add_eq_zero_left e).symm

theorem uncofavored (h : Action A) (g : NoFour A) (i : T ≤ two M)
    (J : G → Set G) (j : ∀ σ, σ ∈ J σ)
    (e : ∀ σ, Nat.card (Hzero (onQuotient h i) (J σ)) = Nat.card (Hzero A (J σ))) :
    T = ⊥ ∨ T = two M := by
  by_contra! n
  obtain ⟨y,t,p,u⟩ := small h.size i n.1 n.2
  obtain ⟨x,d⟩ := h.half y
  have k := two_iff.mp (i t)
  have f : (4:ℕ) • x = 0 := by
    rw [show (4:ℕ)=2*2 by rfl,mul_smul,d,k]
  apply p
  exact d.symm.trans (g x f fun σ => sign_of_mem d k
    (u _ (cofixed h i (j σ) (e σ) x (by rw [d];exact t))))

#print axioms uncofavored
end FourSelmer.Favored
