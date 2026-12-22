import NTTorsion
open FourSelmer.GroupType
noncomputable section
namespace FourSelmer.Pure

variable {R A G H : Type} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H] (D : Rows R A G H)


lemma proj_mem {x : G} (u : x ∈ image D.l) : D.p x ∈ image D.k := by
  obtain ⟨t,ht,rfl⟩ := AddSubgroup.mem_map.mp u
  exact AddSubgroup.mem_map.mpr ⟨t,ht,(D.proj t).symm⟩

lemma proj_faithful (h : elementary R) (a : ∀ x : A, (2:ℕ) • x = 0)
    {z : G} (v : z ∈ image D.l) (w : D.p z=0) : z=0 := by
  obtain ⟨t,q,rfl⟩ := (image_two h D.l (kill_four D a) z).mp v
  rw [D.proj] at w
  obtain ⟨x,rfl⟩ := (D.ker2 t).mp w
  have y := (elementary_iff.mp h x) (by
    rw [show (4:ℕ) = 2*2 by decide,mul_smul];exact q)
  rw [y,map_zero]

/-- The map down one level takes the entire torsion image
isomorphically to the image at level two. -/
def onTorsion (h : elementary R) (a : ∀ x : A, (2:ℕ) • x = 0) :
    image D.l ≃+ image D.k := by
  let t := (D.p.comp (image D.l).subtype).codRestrict (image D.k)
    (fun x => proj_mem D x.property)
  apply AddEquiv.ofBijective t
  constructor
  · intro x y e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply proj_faithful D h a ((image D.l).sub_mem x.property y.property)
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val e
  rintro ⟨x,u⟩
  obtain ⟨r,v,rfl⟩ := AddSubgroup.mem_map.mp u
  exact ⟨⟨D.l r,AddSubgroup.mem_map.mpr ⟨r,v,rfl⟩⟩,Subtype.ext (D.proj r)⟩

theorem transverse (h : elementary R) (a : ∀ x : A, (2:ℕ) • x = 0) :
    Disjoint (image D.l) (doubles G) := by
  apply AddSubgroup.disjoint_def.mpr
  rintro x e ⟨z,rfl⟩
  apply proj_faithful D h a e
  change D.p ((2:ℕ) • z)=0
  rw [map_nsmul,a]

variable {T : AddSubgroup G}

/-- Quotienting by the rational torsion image leaves the group
of doubles unchanged. -/
def doubleEquiv (e : Disjoint T (doubles G)) :
    doubles G ≃+ doubles (G ⧸ T) := by
  let p := QuotientAddGroup.mk' T
  let t := (p.comp (doubles G).subtype).codRestrict (doubles (G ⧸ T)) (by
    rintro ⟨_,x,rfl⟩
    exact ⟨p x,(map_nsmul p 2 x).symm⟩)
  apply AddEquiv.ofBijective t
  constructor
  · intro x y h
    have v : p x.val = p y.val := congrArg Subtype.val h
    have w : x.val - y.val ∈ T := QuotientAddGroup.eq_iff_sub_mem.mp v
    exact Subtype.ext (sub_eq_zero.mp (AddSubgroup.disjoint_def.mp e w
      ((doubles G).sub_mem x.property y.property)))
  rintro ⟨_,z,rfl⟩
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective T z
  exact ⟨⟨(2:ℕ) • y,y,rfl⟩,Subtype.ext (map_nsmul p 2 y)⟩

#print axioms onTorsion
#print axioms transverse
#print axioms doubleEquiv
end FourSelmer.Pure
