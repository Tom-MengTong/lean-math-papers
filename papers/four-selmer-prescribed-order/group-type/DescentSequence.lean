import CountType
import Mathlib.GroupTheory.Index

namespace FourSelmer.GroupType
variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]
  (i : A →+ G) (π : G →+ A)

lemma twice_image (hh : ∀ g, i (π g) = 2 • g) (ht : i.ker ≤ π.range)
    (hk : Nat.card i.ker = 4) {j : ℕ} (hj : Nat.card π.range = 4 * 2^j) :
    Nat.card (Set.range (fun g : G => (2:ℕ) • g)) = 2^j := by
  let f := i.comp π.range.subtype
  let e : f.ker ≃ i.ker :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,ht x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : (f.range : Set G) = Set.range (fun g : G => (2:ℕ) • g) := by
    ext x
    constructor
    · rintro ⟨⟨a,g,rfl⟩,rfl⟩
      exact ⟨g,(hh g).symm⟩
    · rintro ⟨g,rfl⟩
      exact ⟨⟨π g,g,rfl⟩,hh g⟩
  rw [← he]
  have h := AddSubgroup.card_ker_mul_card_range f
  rw [Nat.card_congr e,hk,hj] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h

theorem exact_shape [Finite G] (hi : i.range = π.ker) (hh : ∀ g, i (π g) = 2 • g)
    (ht : i.ker ≤ π.range) (ha : ∀ a : A, 2 • a = 0) (hk : Nat.card i.ker = 4)
    {r j : ℕ} (hr : Nat.card A = 2^(r+2)) (hj : Nat.card π.range = 4 * 2^j) :
    Nonempty (G ≃+ shape (r+2-j) j) := by
  apply identify _ _ (twice_image i π hh ht hk hj)
  · intro g
    rw [show (4:ℕ) = 2*2 by decide,mul_smul,← hh g,← map_nsmul,ha,map_zero]
  · rw [← AddSubgroup.card_ker_mul_card_range π,← hi,hj,pow_add,← hr,
      ← AddSubgroup.card_ker_mul_card_range i,hk]
    ring
#print axioms exact_shape
end FourSelmer.GroupType
