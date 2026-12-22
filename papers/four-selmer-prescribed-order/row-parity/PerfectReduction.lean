import CharacterHalf

noncomputable section
namespace FourSelmer.Character
variable {H Q : Type} [AddCommGroup H] [AddCommGroup Q]

/-- Arithmetic input: a perfect alternating pairing on a quotient, with
2-divisible projection kernel. The target is the rational circle. -/
structure PerfectQuotient (H Q : Type) [AddCommGroup H] [AddCommGroup Q] where
  q : H →+ Q
  onto : Function.Surjective q
  div : ∀ x, q x = 0 → ∃ y, q y = 0 ∧ (2:ℕ) • y = x
  B : Q ≃+ (Q →+ T)
  alt : ∀ a, B a a = 0

namespace PerfectQuotient
variable (D : PerfectQuotient H Q)

theorem lift_two (a : Q) (ha : (2:ℕ) • a = 0) :
    ∃ x : H, (2:ℕ) • x = 0 ∧ D.q x = a := by
  obtain ⟨z,rfl⟩ := D.onto a
  obtain ⟨y,hy,he⟩ := D.div (2 • z) (by rw [map_nsmul,ha])
  exact ⟨z-y,by rw [nsmul_sub,he,sub_self],by rw [map_sub,hy,sub_zero]⟩

theorem radical (x : H) :
    (∀ y : H, (2:ℕ) • y = 0 → D.B (D.q x) (D.q y) = 0) ↔
    ∃ z : H, (2:ℕ) • z = x := by
  constructor
  · intro h
    have hh : ∀ a : Q, (2:ℕ) • a = 0 → D.B (D.q x) a = 0 := by
      intro a ha
      obtain ⟨y,hy,rfl⟩ := D.lift_two a ha
      exact h y hy
    obtain ⟨g,hg⟩ := half _ hh
    obtain ⟨z,hz⟩ := D.onto (D.B.symm g)
    have he : D.q ((2:ℕ) • z) = D.q x := D.B.injective (by
      rw [map_nsmul,hz,map_nsmul,AddEquiv.apply_symm_apply,hg])
    obtain ⟨u,_,hu⟩ := D.div (x - 2 • z) (by rw [map_sub,he,sub_self])
    exact ⟨u+z,by rw [smul_add,hu,sub_add_cancel]⟩
  · rintro ⟨z,rfl⟩ y hy
    rw [map_nsmul,map_nsmul]
    change (2:ℕ) • (D.B (D.q z) (D.q y)) = 0
    rw [← map_nsmul,← map_nsmul,hy,map_zero,map_zero]

end PerfectQuotient
#print axioms PerfectQuotient.radical
end FourSelmer.Character
