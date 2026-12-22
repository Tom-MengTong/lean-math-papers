import NBHalf

/-! Smith II, Definitions 2.4 and 2.7. We work with the images of
the decomposition groups as sets of operators. -/
noncomputable section
namespace FourSelmer.Favored
variable {G M : Type} [AddCommGroup M]

structure Action (A : G → M →+ M) : Prop where
  half : ∀ x : M, ∃ y, (2:ℕ) • y = x
  size : Nat.card (two M) = 4
  split : ∀ σ, ∀ x ∈ two M, A σ x = x

def Hzero (A : G → M →+ M) (J : Set G) :=
  {x : two M // ∀ σ ∈ J, A σ x.val = x.val}

variable {A : G → M →+ M}

lemma all_fixed (h : Action A) (J : Set G) : Nat.card (Hzero A J) = 4 :=
  (Nat.card_congr (show Hzero A J ≃ two M from
    ⟨fun x => x.val,fun x => ⟨x,fun σ _ => h.split σ _ x.property⟩,
      fun _ => rfl,fun _ => rfl⟩)).trans h.size

variable {T : AddSubgroup M}

def onQuotient (h : Action A) (i : T ≤ two M) (σ : G) : M ⧸ T →+ M ⧸ T :=
  QuotientAddGroup.map T T (A σ) (by
    intro x hx
    change A σ x ∈ T
    rw [h.split _ _ (i hx)]
    exact hx)

lemma quotient_four (h : Action A) (i : T ≤ two M) :
    Nat.card (two (M ⧸ T)) = 4 := by
  have : Finite (two M) := (Nat.card_pos_iff.mp (h.size.symm ▸ (by decide : 0<4))).2
  have : Finite T := Finite.of_injective _ (AddSubgroup.inclusion_injective i)
  exact (quotient_size T Nat.card_pos h.half).trans h.size

lemma quotient_bound (h : Action A) (i : T ≤ two M) (J : Set G) :
    Nat.card (Hzero (onQuotient h i) J) ≤ 4 := by
  have e := quotient_four h i
  have : Finite (two (M ⧸ T)) := (Nat.card_pos_iff.mp (e.symm ▸ (by decide : 0<4))).2
  rw [←e]
  exact Nat.card_le_card_of_injective (fun x => x.val) Subtype.val_injective

def ratio (h : Action A) (i : T ≤ two M) {I : Type} (S : Finset I) (J : I → Set G) : ℝ :=
  ∏ p ∈ S, (Nat.card (Hzero (onQuotient h i) (J p)) : ℝ) / Nat.card (Hzero A (J p))

theorem favored (h : Action A) (i : T ≤ two M) {I : Type} (S : Finset I) (J : I → Set G) :
    ratio h i S J ≤ 1 := by
  unfold ratio
  apply Finset.prod_le_one₀
  · intro p _
    positivity
  intro p _
  rw [all_fixed h, div_le_one (by norm_num : (0:ℝ) < (4:ℕ))]
  exact_mod_cast quotient_bound h i (J p)

lemma cofixed (h : Action A) (i : T ≤ two M) {J : Set G} {σ : G} (j : σ ∈ J)
    (e : Nat.card (Hzero (onQuotient h i) J) = Nat.card (Hzero A J))
    (x : M) (hx : (2:ℕ) • x ∈ T) : A σ x - x ∈ T := by
  rw [all_fixed h,←quotient_four h i] at e
  have : Finite (two (M ⧸ T)) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (two (M ⧸ T)) by rw [quotient_four h i];decide)).2
  have surj := ((Nat.bijective_iff_injective_and_card
    (fun y : Hzero (onQuotient h i) J => y.val)).mpr ⟨Subtype.val_injective,e⟩).2
  let q := QuotientAddGroup.mk' T
  have hx' : q x ∈ two (M ⧸ T) := by
    rw [two_iff,←map_nsmul]
    exact (qzero T _).mpr hx
  obtain ⟨y,r⟩ := surj ⟨_,hx'⟩
  have t := y.property σ j
  change y.val = _ at r
  rw [r] at t
  exact QuotientAddGroup.eq_iff_sub_mem.mp t

#print axioms favored
#print axioms cofixed
end FourSelmer.Favored
