import Mathlib.GroupTheory.PGroup
import RowFinite
namespace FourSelmer.GroupType.Rows
variable {R A G H : Type*} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H] (D : Rows R A G H)

theorem lift_size {r : ℕ}
    (hk : Nat.card (D.k '' {t : R | 2 • t = 0}) = 4)
    (hr : Nat.card A = 2^(r+2)) :
    ∃ j ≤ r, Nat.card D.p.range = 4 * 2^j := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hr]; positivity)
  have h : Nat.card D.p.range ∣ 2^(r+2) := by
    rw [← hr]
    exact ⟨_,(AddSubgroup.card_mul_index D.p.range).symm⟩
  obtain ⟨e,he,he'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have hh : (D.i.ker : Set A) = D.k '' {t : R | 2 • t = 0} := by
    ext x
    exact D.torsion x
  rw [← hh] at hk
  have hle : Nat.card D.i.ker ≤ Nat.card D.p.range :=
    Nat.card_le_card_of_injective (Set.inclusion D.lifts) (Set.inclusion_injective D.lifts)
  change Nat.card D.i.ker = 4 at hk
  rw [hk,he'] at hle
  have hlo : 2 ≤ e := by
    by_contra! hl
    interval_cases e <;> norm_num at hle
  refine ⟨e - 2,by omega,?_⟩
  rw [he', show 4 = (2:ℕ)^2 by decide,← pow_add, Nat.add_sub_of_le hlo]
#print axioms lift_size

theorem indices [Finite A] (ha : ∀ a : A, 2 • a = 0)
    (hk : Nat.card (D.k '' {t : R | 2 • t = 0}) = 4) :
    ∃ r j : ℕ, j ≤ r ∧ Nat.card A = 2^(r+2) ∧ Nat.card D.p.range = 4 * 2^j ∧
      Nonempty (G ≃+ shape (r+2-j) j) := by
  have hp : IsAddPGroup 2 A := fun a => ⟨1, by simpa using ha a⟩
  obtain ⟨m,hm⟩ := hp.exists_card_eq
  have hle := Nat.card_le_card_of_injective _ (Subtype.val_injective
    (p := fun x => x ∈ D.k '' {t : R | 2 • t = 0}))
  change Nat.card (D.k '' {t : R | 2 • t = 0}) ≤ Nat.card A at hle
  rw [hk,hm] at hle
  have hlo : 2 ≤ m := by
    by_contra! hl
    interval_cases m <;> norm_num at hle
  have hr : Nat.card A = 2^(m-2+2) := by rw [Nat.sub_add_cancel hlo,hm]
  obtain ⟨j,hj,he⟩ := D.lift_size hk hr
  exact ⟨m-2,j,hj,hr,he,D.shape_from_counts ha hk hr he⟩
#print axioms indices
end FourSelmer.GroupType.Rows
