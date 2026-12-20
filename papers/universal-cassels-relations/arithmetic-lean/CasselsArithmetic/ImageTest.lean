module

public import CasselsArithmetic.RestrictedSum

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {A S Q B : Type} [AddCommGroup A] [AddCommGroup S]
    [AddCommGroup Q] [AddCommGroup B]

/-- The observed functionals are a quotient of the obstruction classes
represented on the left domain, with the indicated evaluation on lifts. -/
theorem factor_tests (u : A →+ Q) (t : A →+ B) (z : ∀ x, u x = 0 → t x = 0) :
    ∃ g : u.range →+ t.range, Function.Surjective g ∧
      ∀ x, g (u.rangeRestrict x) = t.rangeRestrict x := by
  have l : u.rangeRestrict.ker ≤ t.rangeRestrict.ker := by
    intro x hx
    exact AddMonoidHom.mem_ker.mpr (Subtype.ext (z x
      (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx))))
  let g := u.rangeRestrict.liftOfSurjective u.rangeRestrict_surjective ⟨t.rangeRestrict,l⟩
  have e : ∀ x, g (u.rangeRestrict x) = t.rangeRestrict x := by
    intro x
    exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨t.rangeRestrict,l⟩ x
  refine ⟨g,?_,e⟩
  intro b
  obtain ⟨x,rfl⟩ := t.rangeRestrict_surjective b
  exact ⟨_,e x⟩

/-- Equality in the image bound simultaneously tests exhaustiveness of
the left domain and separation on it. No finiteness of S or B is used. -/
theorem image_test [Finite Q] (e : A →+ S) (o : S →+ Q) (t : A →+ B)
    (s : Function.Surjective o) (k : ∀ y, o y = 0 → ∃ x, e x = y)
    (z : ∀ x, o (e x) = 0 → t x = 0) :
    Finite t.range ∧ Nat.card t.range ≤ Nat.card Q ∧
      (Nat.card t.range = Nat.card Q ↔
        Function.Surjective e ∧ ∀ x, t x = 0 ↔ o (e x) = 0) := by
  let u := o.comp e
  obtain ⟨g,hg,f⟩ := factor_tests u t z
  let i : u.range → Q := Subtype.val
  have hi : Function.Injective i := Subtype.val_injective
  have a := Nat.card_le_card_of_surjective g hg
  have b := Nat.card_le_card_of_injective i hi
  refine ⟨Finite.of_surjective g hg,a.trans b,?_⟩
  constructor
  · intro eq
    have gi := ((Nat.bijective_iff_surjective_and_card g).mpr ⟨hg,by omega⟩).1
    have is := ((Nat.bijective_iff_injective_and_card i).mpr ⟨hi,by omega⟩).2
    constructor
    · intro y
      obtain ⟨⟨_,x,hx⟩,he⟩ := is (o y)
      have r : o (e x) = o y := hx.trans he
      obtain ⟨w,hw⟩ := k (y - e x) (by rw [map_sub,r,sub_self])
      exact ⟨w+x,by rw [map_add,hw,sub_add_cancel]⟩
    · intro x
      refine ⟨fun h => ?_,z x⟩
      have eq' : g (u.rangeRestrict x) = g 0 := by
        rw [f,map_zero]
        exact Subtype.ext h
      exact congrArg Subtype.val (gi eq')
  · rintro ⟨se,ker⟩
    have si : Function.Surjective i := by
      intro q
      obtain ⟨y,rfl⟩ := s q
      obtain ⟨x,rfl⟩ := se y
      exact ⟨u.rangeRestrict x,rfl⟩
    have ig : Function.Injective g := by
      intro v w h
      obtain ⟨x,rfl⟩ := u.rangeRestrict_surjective v
      obtain ⟨y,rfl⟩ := u.rangeRestrict_surjective w
      rw [f,f] at h
      apply Subtype.ext
      change u x = u y
      rw [← sub_eq_zero,← map_sub]
      exact (ker _).mp ((map_sub _ x y).trans (sub_eq_zero.mpr (congrArg Subtype.val h)))
    exact ((Nat.bijective_iff_surjective_and_card g).mp ⟨ig,hg⟩).2.symm.trans
      ((Nat.bijective_iff_injective_and_card i).mp ⟨hi,si⟩).2

end
end CasselsRelations.Arith
