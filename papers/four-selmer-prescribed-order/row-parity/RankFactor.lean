import ZeroProjection
import TauCeti.GroupTheory.Index.NSmul
open Module
namespace FourSelmer.GroupType
variable {R A G H : Type} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G] [AddCommGroup H]

theorem image_rank [AddGroup.FG R] (k : R →+ A)
    (hk : ∀ x, k x = 0 ↔ ∃ y, (2:ℕ) • y = x)
    (ht : Nat.card {x : R | (2:ℕ) • x = 0} = 4) :
    Nat.card k.range = 4 * 2^finrank ℤ R := by
  have he : k.ker = (nsmulAddMonoidHom (α:=R) 2).range := by ext x; exact hk x
  rw [← AddSubgroup.index_ker k,he, AddSubgroup.index_range_nsmul_of_fg _ _,
    show Nat.card (nsmulAddMonoidHom (α:=R) 2).ker = 4 from ht,mul_comm]

theorem finite_iff_rank_zero [AddGroup.FG R] [Finite A] (k : R →+ A)
    (hk : ∀ x, k x = 0 ↔ ∃ y, (2:ℕ) • y = x)
    (ht : Nat.card {x : R | (2:ℕ) • x = 0} = 4)
    (hi : Nat.card (k '' {x : R | (2:ℕ) • x = 0}) = 4) :
    Finite R ↔ finrank ℤ R = 0 := by
  rw [← kummer_min k hk ht hi, image_rank k hk ht]
  constructor
  · intro he
    exact (pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)).mp
      (show (2:ℕ)^finrank ℤ R = 2^0 by omega)
  · intro he
    simp [he]
#print axioms image_rank
#print axioms finite_iff_rank_zero
end FourSelmer.GroupType
