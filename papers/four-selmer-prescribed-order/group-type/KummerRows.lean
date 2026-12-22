import DescentSequence

/-! Chase the two Kummer rows in the same ambient H¹(E). Only the
two-level row needs surjectivity onto the two-torsion in Sha. -/
namespace FourSelmer.GroupType

structure Rows (R A G H : Type*) [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H] where
  k : R →+ A
  l : R →+ G
  a : A →+ H
  b : G →+ H
  i : A →+ G
  p : G →+ A
  ker2 : ∀ x, k x = 0 ↔ ∃ y, 2 • y = x
  ker4 : ∀ x, l x = 0 ↔ ∃ y, 4 • y = x
  ex2 : ∀ x, a x = 0 ↔ ∃ y, k y = x
  ex4 : ∀ x, b x = 0 ↔ ∃ y, l y = x
  lift : ∀ x, 2 • b x = 0 → ∃ y, a y = b x
  inc : ∀ x, b (i x) = a x
  comp : ∀ x, i (p x) = 2 • x
  zero : ∀ x, p (i x) = 0
  proj : ∀ x, p (l x) = k x

namespace Rows
variable {R A G H : Type*} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H] (D : Rows R A G H)

lemma compatibility (x : R) : D.i (D.k x) = D.l (2 • x) := by
  rw [← D.proj, D.comp, map_nsmul]

theorem torsion (x : A) : x ∈ D.i.ker ↔ ∃ t : R, 2 • t = 0 ∧ D.k t = x := by
  change D.i x = 0 ↔ _
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := (D.ex2 x).mp (by rw [← D.inc,hx,map_zero])
    obtain ⟨w,hw⟩ := (D.ker4 _).mp ((D.compatibility z).symm.trans hx)
    refine ⟨z - 2 • w, ?_, ?_⟩
    · rw [smul_sub,← mul_smul,show (2:ℕ)*2 = 4 by decide,hw,sub_self]
    · rw [map_sub,(D.ker2 _).mpr ⟨w,rfl⟩,sub_zero]
  · rintro ⟨t,ht,rfl⟩
    rw [D.compatibility,ht,map_zero]

theorem lifts : D.i.ker ≤ D.p.range := by
  intro x hx
  obtain ⟨t,_,rfl⟩ := (D.torsion x).mp hx
  exact ⟨D.l t,D.proj t⟩

theorem middle : D.i.range = D.p.ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact D.zero y
  · intro hx
    change D.p x = 0 at hx
    obtain ⟨y,hy⟩ := D.lift x (by rw [← map_nsmul,← D.comp,hx,map_zero,map_zero])
    obtain ⟨z,hz⟩ := (D.ex4 (x - D.i y)).mp (by rw [map_sub,D.inc,hy,sub_self])
    obtain ⟨w,rfl⟩ := (D.ker2 z).mp (by rw [← D.proj,hz,map_sub,hx,D.zero,sub_self])
    exact ⟨D.k w + y,by rw [map_add,D.compatibility,hz,sub_add_cancel]⟩

end Rows
end FourSelmer.GroupType
