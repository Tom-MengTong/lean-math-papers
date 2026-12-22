import ShaImage

/-! Restrict the two global descent rows to one subgroup L of H¹(E).
Taking L to be Sha imposes the Selmer conditions, including intersections. -/
noncomputable section
namespace FourSelmer.GroupType
variable {R A G H : Type*} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H]

private lemma inner (L : AddSubgroup H) {Y : Type*} [AddCommGroup Y] (u : R →+ Y) (v : Y →+ H)
      (e : u.range = v.ker) (x : R) : u x ∈ L.comap v := by
    have h : u x ∈ u.range := ⟨x,rfl⟩
    rw [e,AddMonoidHom.mem_ker] at h
    exact (show v (u x) ∈ L by rw [h]; exact L.zero_mem)

def rowsOver (L : AddSubgroup H)
    (k : R →+ A) (l : R →+ G) (a : A →+ H) (b : G →+ H)
    (i : A →+ G) (p : G →+ A)
    (ker2 : ∀ x, k x = 0 ↔ ∃ y, 2 • y = x)
    (ker4 : ∀ x, l x = 0 ↔ ∃ y, 4 • y = x)
    (ex2 : k.range = a.ker) (ex4 : l.range = b.ker)
    (surj : a.range = AddSubgroup.torsionBy H (↑(2:ℕ)))
    (inc : ∀ x, b (i x) = a x)
    (comp : ∀ x, i (p x) = 2 • x)
    (zero : ∀ x, p (i x) = 0)
    (proj : ∀ x, p (l x) = k x) :
    Rows R (L.comap a) (L.comap b) H := by
  have hi (x : L.comap a) : i x ∈ L.comap b := by
    change b (i _) ∈ L
    rw [inc]
    exact x.property
  have hp (x : L.comap b) : p x ∈ L.comap a := by
    change a (p _) ∈ L
    rw [← inc,comp,map_nsmul]
    exact L.nsmul_mem x.property 2
  refine {
    k := k.codRestrict _ (inner L k a ex2)
    l := l.codRestrict _ (inner L l b ex4)
    a := a.comp (L.comap a).subtype
    b := b.comp (L.comap b).subtype
    i := (i.comp (L.comap a).subtype).codRestrict _ hi
    p := (p.comp (L.comap b).subtype).codRestrict _ hp
    ker2 := fun x => Subtype.ext_iff.trans (ker2 x)
    ker4 := fun x => Subtype.ext_iff.trans (ker4 x)
    ex2 := ?_
    ex4 := ?_
    lift := ?_
    inc := fun x => inc x
    comp := fun x => Subtype.ext (comp x)
    zero := fun x => Subtype.ext (zero x)
    proj := fun x => Subtype.ext (proj x) }
  · intro x
    change x.val ∈ a.ker ↔ _
    rw [← ex2,AddMonoidHom.mem_range]
    exact exists_congr fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · intro x
    change x.val ∈ b.ker ↔ _
    rw [← ex4,AddMonoidHom.mem_range]
    exact exists_congr fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · intro x hx
    have h : b x ∈ a.range := by rw [surj,AddSubgroup.torsionBy.nsmul_iff]; exact hx
    obtain ⟨y,hy⟩ := h
    exact ⟨⟨y,show a y ∈ L by rw [hy]; exact x.property⟩,hy⟩
end FourSelmer.GroupType
