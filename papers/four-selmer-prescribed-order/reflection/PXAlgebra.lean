import RadicalDegree
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-! Parity of an intersection with the product of a self-dual space.
We only require a quadratic identity on the second Lagrangian. -/
open Module LinearMap FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.Signed

variable {U V : Type} [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]

lemma dim_on [FiniteDimensional F U] (T : Submodule F U) (f : U →ₗ[F] V) :
    finrank F (T.map f) + finrank F (T ⊓ ker f : Submodule F U) = finrank F T := by
  have h : (ker (f.comp T.subtype)).map T.subtype = T ⊓ ker f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,hy,rfl⟩
  rw [← h,Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict]
  exact finrank_range_add_finrank_ker _

abbrev image (L : Submodule F (U × U)) := L.map (fst F U U)
abbrev vert (L : Submodule F (U × U)) := L ⊓ ker (fst F U U)
abbrev proj (L : Submodule F (U × U)) := L.map (snd F U U)
abbrev part (A : Submodule F U) (L : Submodule F (U × U)) :=
  L ⊓ A.prod ⊤
abbrev meet (A : Submodule F U) (L : Submodule F (U × U)) :=
  L ⊓ A.prod A

theorem project [FiniteDimensional F U] {T : Submodule F (U × U)}
    (h : T ≤ ker (fst F U U)) : finrank F (proj T) = finrank F T := by
  have e : T ⊓ ker (snd F U U) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,hx'⟩
    change x = 0
    exact Prod.ext (h hx) hx'
  have t := dim_on T (snd F U U)
  rw [e,finrank_bot,add_zero] at t
  exact t

variable {L : Submodule F (U × U)} {A : Submodule F U}
    {B : LinearMap.BilinForm F U}

/-- Lagrangian dimension and the local quadratic identity determine the
entire vertical fibre over zero. -/
lemma vertical [FiniteDimensional F U] (hn : B.Nondegenerate)
    (hl : finrank F U ≤ finrank F L)
    {c : U} (q : ∀ z ∈ L, B z.1 z.2 = B z.1 c) :
    proj (vert L) = B.orthogonal (image L) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨y,⟨hy,ey⟩,rfl⟩
    have e : y.1 = 0 := ey
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    have a := q (x+y) (L.add_mem hx hy)
    simp only [Prod.fst_add,e,add_zero,Prod.snd_add,map_add,q x hx] at a
    exact add_left_cancel (a.trans (add_zero _).symm)
  · rw [LinearMap.BilinForm.finrank_orthogonal hn,project inf_le_right]
    exact Nat.sub_le_iff_le_add'.mpr (by rw [dim_on]; exact hl)

lemma part_image (A : Submodule F U) (L : Submodule F (U × U)) :
    image (part A L) = A ⊓ image L := by
  ext x
  constructor
  · rintro ⟨y,⟨h,hy,_⟩,rfl⟩
    exact ⟨hy,y,h,rfl⟩
  · rintro ⟨hx,y,h,rfl⟩
    exact ⟨y,⟨h,hx,Submodule.mem_top⟩,rfl⟩

lemma part_vert (A : Submodule F U) (L : Submodule F (U × U)) :
    vert (part A L) = vert L := by
  ext x
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hl,e⟩
    have h : x.1 = 0 := e
    exact ⟨⟨hl,h.symm ▸ A.zero_mem,Submodule.mem_top⟩,e⟩

lemma proj_meet (A : Submodule F U) (L : Submodule F (U × U)) :
    proj (meet A L ⊓ vert L) = A ⊓ proj (vert L) := by
  ext x
  constructor
  · rintro ⟨y,⟨⟨_,_,hy⟩,ht⟩,rfl⟩
    exact ⟨hy,y,ht,rfl⟩
  · rintro ⟨hx,y,⟨h,e⟩,rfl⟩
    have t : y.1 = 0 := e
    exact ⟨y,⟨⟨h,t.symm ▸ A.zero_mem,hx⟩,h,e⟩,rfl⟩

lemma perp_join [FiniteDimensional F U] (hs : B.IsSymm) (hn : B.Nondegenerate)
    (A D : Submodule F U) : B.orthogonal (A ⊔ D) = B.orthogonal A ⊓ B.orthogonal D := by
  have h := B.orthogonal_inf hn (B.orthogonal A) (B.orthogonal D)
  rw [LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl,
    LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl] at h
  rw [← h,LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl]

#print axioms vertical
end FourSelmer.Signed
