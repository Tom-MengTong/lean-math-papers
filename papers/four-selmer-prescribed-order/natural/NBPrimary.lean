import NBLine

/-! Passage to the two-primary group inside the geometric points.
All halves of a two-primary point are still two-primary. -/
noncomputable section
namespace FourSelmer.Favored
variable {M G : Type} [AddCommGroup M]

abbrev primary (M : Type) [AddCommGroup M] := AddCommGroup.primaryComponent M 2

def restrict (A : G → M →+ M) (σ : G) : primary M →+ primary M :=
  ((A σ).comp (primary M).subtype).codRestrict _ (by
    intro x
    obtain ⟨n,t⟩ := x.property
    exact ⟨n,(map_nsmul (A σ) (2^n) x.val).symm.trans ((congrArg (A σ) t).trans (map_zero _))⟩)

lemma lift_two (x : primary M) : x ∈ two (primary M) ↔ x.val ∈ two M := by
  rw [two_iff,two_iff,Subtype.ext_iff,AddSubgroup.coe_nsmul,AddSubgroup.coe_zero]

def compareTwo (M : Type) [AddCommGroup M] : two (primary M) ≃+ two M where
  toFun x := ⟨x.1.1,(lift_two _).mp x.2⟩
  invFun x :=
    let y : primary M := ⟨x.1,⟨1,by rw [pow_one]; exact two_iff.mp x.property⟩⟩
    ⟨y,(lift_two _).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {A : G → M →+ M}

theorem two_primary (h : Action A) : Action (restrict A) where
  half x := by
    obtain ⟨n,t⟩ := x.property
    obtain ⟨y,s⟩ := h.half x.val
    refine ⟨⟨y,n+1,?_⟩,Subtype.ext ?_⟩
    · rw [pow_succ,mul_smul,s]
      exact t
    exact s
  size := (Nat.card_congr (compareTwo M).toEquiv).trans h.size
  split σ x t := Subtype.ext (h.split σ _ ((lift_two x).mp t))

theorem line_primary (h : NoFour A) : NoFour (restrict A) := by
  intro x f e
  apply Subtype.ext
  refine h x.val (congrArg Subtype.val f) (fun σ => ?_)
  exact (e σ).imp (congrArg Subtype.val) (congrArg Subtype.val)

#print axioms two_primary
#print axioms line_primary
end FourSelmer.Favored
