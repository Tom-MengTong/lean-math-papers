import NTMax

/-! Mod out the images of *all* rational torsion points. No
classification of rational torsion groups is needed. -/
open FourSelmer.GroupType
noncomputable section
namespace FourSelmer.Pure

abbrev image {R G : Type} [AddCommGroup R] [AddCommGroup G] (f : R →+ G) :=
  (AddCommGroup.torsion R).map f

variable {R A G H : Type} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H]

theorem image_two (h : elementary R) (f : R →+ G)
    (e : ∀ x : G, (4:ℕ) • x = 0) (z : G) :
    z ∈ image f ↔ ∃ t, (2:ℕ) • t = 0 ∧ f t = z := by
  rw [image,AddSubgroup.mem_map]
  constructor
  · rintro ⟨x,u,rfl⟩
    obtain ⟨n,p,a⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion x).mp u)
    obtain ⟨k,v,⟨l,rfl⟩,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
    rw [mul_smul] at a
    have t := h k _ a
    refine ⟨_,t,?_⟩
    have s : (2:ℕ) • ((2*l+1) • f x) = 0 := by rw [←map_nsmul,←map_nsmul,t,map_zero]
    have w : (2:ℕ) • f x = 0 := by
      rw [add_smul,smul_add,one_smul,←mul_smul,show 2*(2*l) = l*4 by ring,
        mul_smul,e,smul_zero,zero_add] at s
      exact s
    rw [map_nsmul,add_smul,one_smul,mul_comm (2:ℕ),mul_smul,w,smul_zero,zero_add]
  rintro ⟨t,a,rfl⟩
  exact ⟨t,(AddCommGroup.mem_torsion t).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,a⟩),rfl⟩

variable (D : Rows R A G H)

include D in
lemma kill_four (a : ∀ x : A, (2:ℕ) • x = 0) (x : G) : (4:ℕ) • x = 0 := by
  rw [show (4:ℕ) = 2*2 by decide,mul_smul,←D.comp x,←map_nsmul,a,map_zero]

theorem torsion_ker (h : elementary R) (a : ∀ x : A, (2:ℕ) • x = 0) :
    image D.k = D.i.ker := by
  ext y
  rw [D.torsion]
  exact image_two h D.k (fun x => by
    rw [show (4:ℕ)=2*2 by decide,mul_smul,a]) y

theorem torsion_card (h : elementary R)
    (p : Nat.card {t : R | (2:ℕ) • t = 0} = 4) :
    Nat.card D.i.ker = 4 := by
  let f : {t : R | (2:ℕ) • t = 0} → A := fun t => D.k t
  have v : Function.Injective f := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ s
    have z : D.k (x-y)=0 := by rw [map_sub,sub_eq_zero];exact s
    obtain ⟨w,t⟩ := (D.ker2 _).mp z
    have b : (4:ℕ) • w = 0 := by
      rw [show (4:ℕ)=2*2 by decide,mul_smul,t,smul_sub,hx,hy,sub_zero]
    exact Subtype.ext (sub_eq_zero.mp (t.symm.trans (elementary_iff.mp h _ b)))
  have u : (D.i.ker : Set A) = Set.range f := by
    ext x
    rw [SetLike.mem_coe,D.torsion]
    exact ⟨fun ⟨t,b,e⟩ => ⟨⟨t,b⟩,e⟩,fun ⟨t,e⟩ => ⟨_,t.property,e⟩⟩
  change Nat.card (D.i.ker : Set A) = _
  rw [u,Nat.card_range_of_injective v,p]

#print axioms image_two
#print axioms torsion_ker
#print axioms torsion_card
end FourSelmer.Pure
