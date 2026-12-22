import NWLine

/-! Counting the geometric two-torsion of a quotient. We count the
inverse image of T under doubling in two ways. This works even if the
ambient divisible group is infinite. -/
noncomputable section
namespace FourSelmer.Favored
variable {M : Type} [AddCommGroup M]

abbrev two (A : Type) [AddCommGroup A] := AddSubgroup.torsionBy A (↑(2:ℕ) : ℤ)
lemma two_iff {x : M} : x ∈ two M ↔ (2:ℕ) • x = 0 :=
  AddSubgroup.torsionBy.nsmul_iff

abbrev pre (T : AddSubgroup M) := {x : M // (2:ℕ) • x ∈ T}

variable (T : AddSubgroup M)

/-- The choice of halves is not required to be additive. -/
def through_double (h : ∀ x : M, ∃ y, (2:ℕ) • y = x) : pre T ≃ T × two M := by
  choose f hf using h
  refine ⟨fun x => (⟨_,x.property⟩,⟨x.1 - f ((2:ℕ) • x.1),two_iff.mpr ?_⟩),
    fun y => ⟨y.2.1 + f y.1.1,?_⟩,?_,?_⟩
  · rw [smul_sub,hf,sub_self]
  · rw [smul_add,hf,two_iff.mp y.2.property,zero_add]
    exact y.1.property
  · intro x
    apply Subtype.ext
    exact sub_add_cancel _ _
  intro y
  apply Prod.ext <;> apply Subtype.ext
  · exact (smul_add (2:ℕ) y.2.1 (f y.1.1)).trans
      (by rw [two_iff.mp y.2.property,hf,zero_add])
  change y.2.1 + f y.1.1 - f ((2:ℕ) • (y.2.1 + f y.1.1)) = y.2.1
  rw [smul_add,two_iff.mp y.2.property,hf,zero_add,add_sub_cancel_right]

lemma qzero (x : M) : QuotientAddGroup.mk' T x = 0 ↔ x ∈ T :=
  QuotientAddGroup.eq_zero_iff x

def through_quotient : pre T ≃ T × two (M ⧸ T) := by
  let q := QuotientAddGroup.mk' T
  have s : Function.Surjective q := QuotientAddGroup.mk_surjective
  choose f hf using s
  have a (x : M) : x - f (q x) ∈ T :=
    (qzero T _).mp (show q (x - f (q x)) = 0 by rw [map_sub,hf,sub_self])
  have b (x : pre T) : q x.1 ∈ two (M ⧸ T) := by
    apply two_iff.mpr
    rw [←map_nsmul]
    exact (qzero _ _).mpr x.property
  have c (y : T × two (M ⧸ T)) : q (y.1.1 + f y.2.1) = y.2.1 := by
    rw [map_add,hf,show q y.1.1 = 0 from (qzero T _).mpr y.1.property,zero_add]
  refine ⟨fun x => (⟨_,a x.1⟩,⟨_,b x⟩),fun y => ⟨y.1.1 + f y.2.1,?_⟩,?_,?_⟩
  · apply (qzero T _).mp
    change q _ = 0
    rw [map_nsmul,c]
    exact two_iff.mp y.2.property
  · intro x
    apply Subtype.ext
    exact sub_add_cancel _ _
  intro y
  apply Prod.ext
  · apply Subtype.ext
    change y.1.1 + f y.2.1 - f (q (y.1.1 + f y.2.1)) = y.1.1
    rw [c,add_sub_cancel_right]
  exact Subtype.ext (c y)

theorem quotient_size (p : 0 < Nat.card T) (h : ∀ x : M, ∃ y, (2:ℕ) • y = x) :
    Nat.card (two (M ⧸ T)) = Nat.card (two M) := by
  have e := Nat.card_congr ((through_quotient T).symm.trans (through_double T h))
  rw [Nat.card_prod,Nat.card_prod] at e
  exact Nat.eq_of_mul_eq_mul_left p e

#print axioms quotient_size
end FourSelmer.Favored
