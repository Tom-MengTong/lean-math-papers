import CasselsArithmetic.Image
import TauCeti.NumberTheory.LocalField.Cohomology

/-! Local squareclass counts, including the extra dyadic bit and the
real sign. -/
noncomputable section
open TauCeti ContCohomology CasselsRelations.Arith
namespace FourSelmer.Patch
variable {K : Type} [Field K] [CharZero K]

theorem value_onto (c : ScalarH K) : ∃ u : Kˣ, value u = c := by
  obtain ⟨u,h⟩ := kummerMap_surjective (two_unit K) (Multiplicative.ofAdd c)
  exact ⟨u,congrArg Multiplicative.toAdd h⟩

theorem scalar_zero (z : Kˣ) : value z = 0 ↔ IsSquare (z:K) := by
  simpa [show value (1:Kˣ) = 0 by simp [value]] using value_eq_square z 1

theorem signed_value (u : ℝˣ) : value u = 0 ∨ value u = value (-1:ℝˣ) := by
  rcases le_total 0 (u:ℝ) with e|e
  · exact .inl ((scalar_zero _).mpr ⟨Real.sqrt u,(Real.mul_self_sqrt e).symm⟩)
  right
  rw [value_eq_square,Units.val_neg,Units.val_one,mul_neg_one]
  exact ⟨Real.sqrt (-(u:ℝ)),(Real.mul_self_sqrt (neg_nonneg.mpr e)).symm⟩

theorem root_primitive (K : Type) [Field K] [CharZero K] :
    IsPrimitiveRoot (-1:K) 2 := .neg_one 0 (by decide)

theorem real_count : Nat.card (ScalarH ℝ) = 2 := by
  let f : Bool → ScalarH ℝ := fun b => if b then value (-1:ℝˣ) else 0
  have n : value (-1:ℝˣ) ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := (scalar_zero _).mp e
    simp at hx
    nlinarith [sq_nonneg x]
  have i : Function.Injective f := by
    intro x y
    cases x <;> cases y <;> simp [f,n,Ne.symm n]
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨u,rfl⟩ := value_onto z
    rcases signed_value u with e|e
    · exact ⟨false,e.symm⟩
    exact ⟨true,e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨i,onto⟩),Nat.card_eq_fintype_card]
  rfl

theorem unit_count (p : ℕ) [Fact p.Prime] :
    Nat.card (ScalarH ℚ_[p]) = if p = 2 then 8 else 4 := by
  have a := Nat.card_congr (kummerIso ℚ_[p] 2 (two_unit _)).toEquiv
  have b := root_primitive ℚ_[p]
  rw [powerClassQuotient,powerSubgroup_eq_range_powMonoidHom,card_powerClasses
    (Nat.cast_ne_zero.mpr (show (2:ℕ) ≠ 0 by decide)),b.card_rootsOfUnity,
    Padic.natCard_residueField, Nat.card_congr Multiplicative.toAdd] at a
  rw [← a]
  split
  · subst p
    rw [Padic.natCastValuation_self]
    norm_num
  · rename_i ne
    rw [Padic.natCastValuation_two p ne,pow_zero,mul_one]

#print axioms real_count
#print axioms unit_count
end FourSelmer.Patch
