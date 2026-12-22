import PXAlgebra

open Module LinearMap FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.Signed

variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  {L : Submodule F (U × U)} {A : Submodule F U}
  {B : LinearMap.BilinForm F U}

abbrev traceForm (B : LinearMap.BilinForm F U) (A : Submodule F U)
    (L : Submodule F (U × U)) :=
  B.comp ((snd F U U).comp (part A L).subtype)
    ((fst F U U).comp (part A L).subtype)

omit [FiniteDimensional F U] in
lemma mem_trace {z : part A L} (hs : B.IsSymm) :
    z ∈ ker (traceForm B A L) ↔ z.val.2 ∈ B.orthogonal (A ⊓ image L) := by
  rw [← part_image, LinearMap.BilinForm.mem_orthogonal_iff, mem_ker]
  constructor
  · rintro h _ ⟨u,hu,rfl⟩
    rw [hs.eq]
    exact LinearMap.congr_fun h ⟨u,hu⟩
  · intro h
    ext w
    change B z.val.2 w.val.1 = 0
    rw [hs.eq]
    exact h _ ⟨w.val,w.property,rfl⟩

lemma radical (hs : B.IsSymm) (hn : B.Nondegenerate) (ha : B.orthogonal A = A)
    (hk : proj (vert L) = B.orthogonal (image L)) :
    (ker (traceForm B A L)).map (part A L).subtype = meet A L ⊔ vert L := by
  have aux : ∀ z : part A L, z ∈ ker (traceForm B A L) ↔
      z.val.2 ∈ A ⊔ proj (vert L) := by
    intro z
    rw [mem_trace hs,B.orthogonal_inf hn,ha,hk]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha',_,⟨w,hw,rfl⟩,e⟩ := Submodule.mem_sup.mp ((aux x).mp hx)
    have e₁ : w.1 = 0 := hw.2
    have e₂ : x.val.2 - w.2 = a := sub_eq_of_eq_add e.symm
    refine Submodule.mem_sup.mpr ⟨x.val - w,⟨L.sub_mem x.property.1 hw.1,?_,?_⟩,w,hw,
      sub_add_cancel _ _⟩
    · rw [Prod.fst_sub,e₁,sub_zero]
      exact x.property.2.1
    · rw [Prod.snd_sub,e₂]
      exact ha'
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    have e₁ : y.1 = 0 := hy.2
    have hm : x + y ∈ part A L := by
      refine ⟨L.add_mem hx.1 hy.1,?_,Submodule.mem_top⟩
      rw [Prod.fst_add,e₁,add_zero]
      exact hx.2.1
    exact ⟨⟨_,hm⟩,(aux _).mpr (Submodule.mem_sup.mpr ⟨x.2,hx.2.2,
      y.2,⟨y,hy,rfl⟩,rfl⟩),rfl⟩

lemma right_size (hs : B.IsSymm) (hn : B.Nondegenerate) (ha : B.orthogonal A = A)
    (hk : proj (vert L) = B.orthogonal (image L)) :
    finrank F (meet A L ⊓ vert L : Submodule F (U × U)) +
      finrank F (A ⊔ image L : Submodule F U) = finrank F U := by
  rw [← project (T:=meet A L ⊓ vert L) (inf_le_right.trans inf_le_right),
    proj_meet,hk]
  have e := perp_join hs hn A (image L)
  rw [ha] at e
  rw [← e,LinearMap.BilinForm.finrank_orthogonal hn]
  exact Nat.sub_add_cancel (Submodule.finrank_le _)

/-- Selmer parity from the first-coordinate local images. This holds
for arbitrary finite-dimensional binary spaces. -/
theorem parity (hs : B.IsSymm) (hn : B.Nondegenerate) (ha : B.orthogonal A = A)
    (hl : finrank F L = finrank F U) {c : U} (hc : c ∈ A)
    (q : ∀ z ∈ L, B z.1 z.2 = B z.1 c) :
    (finrank F (meet A L) + finrank F (image L)) % 2 = finrank F A % 2 := by
  have hk := vertical hn hl.ge q
  have th : traceForm B A L ∈ forms F (part A L) := by
    intro z
    change B z.val.2 z.val.1 = 0
    rw [hs.eq,q _ z.property.1]
    have he : c ∈ B.orthogonal A := ha.symm ▸ hc
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp he _ z.property.2.1
  let b := Module.finBasis F (part A L)
  have hh := parity_nul (matrices b ⟨_,th⟩).property
  rw [← kernel_dim b ⟨_,th⟩] at hh
  change finrank F (ker (traceForm B A L)) % 2 = finrank F (part A L) % 2 at hh
  rw [← Submodule.finrank_map_subtype_eq,radical hs hn ha hk] at hh
  have p : finrank F (image (part A L)) + finrank F (vert (part A L)) =
      finrank F (part A L) := dim_on _ _
  rw [part_image,part_vert] at p
  have r := right_size hs hn ha hk
  have d := Submodule.finrank_sup_add_finrank_inf_eq A (image L)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (meet A L) (vert L)
  have da := LinearMap.BilinForm.finrank_orthogonal hn A
  rw [ha] at da
  have du := Submodule.finrank_le A
  omega

#print axioms parity
end FourSelmer.Signed
