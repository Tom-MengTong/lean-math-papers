module

public import CasselsRelations.Forms

@[expose] public section

/-! Section 4.1. We represent the dual of a product by the product of its
duals. The zero top-left block is essential, but C need not be alternating. -/
namespace CasselsRelations
noncomputable section
open Module LinearMap
variable {K H : Type*} [AddCommGroup K] [Module F K] [AddCommGroup H] [Module F H]

def block (P : K →ₗ[F] Dual F H) (C : H →ₗ[F] Dual F H) :
    K × H →ₗ[F] Dual F K × Dual F H :=
  (P.flip.comp (snd F K H)).prod (P.coprod C)

def restricted (P : K →ₗ[F] Dual F H) (C : H →ₗ[F] Dual F H) :
    ker P.flip →ₗ[F] Dual F (ker P.flip) :=
  (ker P.flip).subtype.dualMap.comp (C.domRestrict (ker P.flip))

theorem block_ker (P : K →ₗ[F] Dual F H) (C : H →ₗ[F] Dual F H) (x : K × H) :
    x ∈ ker (block P C) ↔ P.flip x.2 = 0 ∧ P x.1 + C x.2 = 0 := by
  rw [mem_ker, Prod.ext_iff]
  rfl

theorem block_fibres (P : K →ₗ[F] Dual F H) (C : H →ₗ[F] Dual F H) :
    (ker ((snd F K H).domRestrict (ker (block P C)))).map (ker (block P C)).subtype =
      (ker P).map (inl F K H) := by
  ext ⟨k,h⟩
  constructor
  · rintro ⟨⟨⟨x,y⟩,hx⟩,hy,eq⟩
    change (x,y) = (k,h) at eq
    rw [← eq]
    change y = 0 at hy
    subst y
    refine ⟨x,?_,rfl⟩
    simpa [mem_ker] using ((block_ker P C _).mp hx).2
  · rintro ⟨x,hx,eq⟩
    change (x,0) = (k,h) at eq
    rw [← eq]
    refine ⟨⟨(x,0),?_⟩,rfl,rfl⟩
    rw [block_ker]
    simp [mem_ker.mp hx]

variable [FiniteDimensional F K] [FiniteDimensional F H]

omit [FiniteDimensional F H] in
theorem block_image (P : K →ₗ[F] Dual F H) (C : H →ₗ[F] Dual F H) :
    range ((snd F K H).domRestrict (ker (block P C))) =
      (ker (restricted P C)).map (ker P.flip).subtype := by
  have rann : (ker P.flip).dualAnnihilator = range P := by
    rw [dualAnnihilator_ker_eq_range_flip, LinearMap.flip_flip]
  ext h
  constructor
  · rintro ⟨⟨⟨k,y⟩,hy⟩,rfl⟩
    obtain ⟨h0,h1⟩ := (block_ker P C _).mp hy
    refine ⟨⟨y,mem_ker.mpr h0⟩, ?_,rfl⟩
    apply mem_ker.mpr
    ext z
    change C y z.val = 0
    have hann : C y ∈ (ker P.flip).dualAnnihilator := by
      rw [rann]
      exact ⟨-k, by rw [map_neg, eq_neg_of_add_eq_zero_left h1, neg_neg]⟩
    exact (Submodule.mem_dualAnnihilator _).mp hann _ z.property
  · rintro ⟨⟨y,hy⟩,hm,rfl⟩
    have hann : C y ∈ (ker P.flip).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro z hz
      exact DFunLike.congr_fun (mem_ker.mp hm) ⟨z,hz⟩
    rw [rann] at hann
    obtain ⟨k,hk⟩ := hann
    refine ⟨⟨(-k,y),?_⟩,rfl⟩
    rw [block_ker]
    exact ⟨hy,by simp [hk]⟩

theorem block_rank (P : K →ₗ[F] Dual F H) (C : H →ₗ[F] Dual F H) :
    finrank F (range (block P C)) =
    2 * finrank F (range P) + finrank F (range (restricted P C)) := by
  have h := ((snd F K H).domRestrict (ker (block P C))).finrank_range_add_finrank_ker
  rw [block_image, Submodule.finrank_map_subtype_eq, ← Submodule.finrank_map_subtype_eq
    (ker (block P C)) (ker _), block_fibres,
    ← range_domRestrict, finrank_range_of_inj (f := (inl F K H).domRestrict (ker P)) (inl_injective.comp (ker P).subtype_injective)] at h
  have hb := (block P C).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hb
  have h₀ := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker P.flip)
  rw [dualAnnihilator_ker_eq_range_flip, LinearMap.flip_flip] at h₀
  have h₁ := P.finrank_range_add_finrank_ker
  have h₂ := (restricted P C).finrank_range_add_finrank_ker
  omega

end
end CasselsRelations
