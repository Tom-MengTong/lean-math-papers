import CutRows
namespace FourSelmer.GroupType.Rows
variable {R A G H : Type*} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
  [AddCommGroup H] (D : Rows R A G H)

include D in
theorem finite_four [Finite A] : Finite G := by
  have h : Nat.card D.p.ker * Nat.card D.p.range = Nat.card G :=
    AddSubgroup.card_ker_mul_card_range D.p
  have h1 : Finite D.i.range := Set.finite_range D.i
  have h2 : Finite D.p.range := inferInstance
  rw [← D.middle] at h
  exact Nat.finite_of_card_ne_zero (by rw [← h]; exact Nat.ne_of_gt (Nat.mul_pos Nat.card_pos Nat.card_pos))

theorem shape_from_counts {r j : ℕ}
    (ha : ∀ a : A, 2 • a = 0)
    (hk : Nat.card (D.k '' {t : R | 2 • t = 0}) = 4)
    (hr : Nat.card A = 2^(r+2)) (hj : Nat.card D.p.range = 4 * 2^j) :
    Nonempty (G ≃+ shape (r+2-j) j) := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hr]; positivity)
  have : Finite G := D.finite_four
  exact D.structure_from_rows ha hk hr hj
#print axioms shape_from_counts
end FourSelmer.GroupType.Rows
