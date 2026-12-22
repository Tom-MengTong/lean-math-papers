import PXAlgebra

/-! Linear algebra of the projected local images. A plane isotropic
at both coordinates has one-dimensional projection. In the ramified
case the other bit is read by a single Hilbert symbol. -/
noncomputable section
open Module LinearMap FourSelmer.Flip
namespace FourSelmer.Signed

variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  {L : Submodule F (U × U)} {B : LinearMap.BilinForm F U}

lemma dimension (hn : B.Nondegenerate)
    (hl : finrank F U ≤ finrank F L)
    {c : U} (q : ∀ z ∈ L, B z.1 z.2 = B z.1 c) :
    finrank F L = finrank F U := by
  have h := LinearMap.BilinForm.finrank_orthogonal hn (image L)
  rw [← vertical hn hl q,project inf_le_right] at h
  change finrank F (vert L) = finrank F U - finrank F (image L) at h
  have t := Submodule.finrank_le (image L)
  have e : finrank F (image L) + finrank F (vert L) = finrank F L := dim_on _ _
  omega

lemma bound_half (hn : B.Nondegenerate) {N : Submodule F U}
    (h : ∀ u ∈ N, ∀ v ∈ N, B u v = 0) : 2 * finrank F N ≤ finrank F U := by
  have g : N ≤ B.orthogonal N := by
    intro v hv
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun u hu => h u hu v hv)
  have m := Submodule.finrank_mono g
  rw [LinearMap.BilinForm.finrank_orthogonal hn] at m
  have t := Submodule.finrank_le N
  omega

theorem good_projection (hn : B.Nondegenerate) (d : finrank F U = 2)
    (hl : finrank F U ≤ finrank F L)
    (h : ∀ u ∈ image L, ∀ v ∈ image L, B u v = 0)
    (k : ∀ u ∈ proj L, ∀ v ∈ proj L, B u v = 0) :
    finrank F (image L) = 1 := by
  have i := bound_half hn h
  have j := bound_half hn k
  have l := Submodule.finrank_mono
    (Submodule.map_mono (f:=snd F U U) (show vert L ≤ L from inf_le_left))
  rw [project inf_le_right] at l
  change finrank F (vert L) ≤ finrank F (proj L) at l
  have e : finrank F (image L) + finrank F (vert L) = finrank F L := dim_on _ _
  omega

lemma pos_rank {A : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    {N : Submodule F A} {x : A} (h : x ∈ N) (e : x ≠ 0) : 0 < finrank F N := by
  by_contra! z
  rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero z)] at h
  exact e h

lemma two_distinct {N : Submodule F U} {x y : U} (h : x ∈ N) (k : y ∈ N)
    (a : x ≠ 0) (b : y ≠ 0) (e : x ≠ y) :
    2 ≤ finrank F N := by
  have ht : 3 ≤ Nat.card N := by
    let f : Fin 3 → N := ![0,⟨x,h⟩,⟨y,k⟩]
    have i : Function.Injective f := by
      intro j l u
      have m := congrArg Subtype.val u
      fin_cases j <;> fin_cases l <;> first | rfl | (simp [f] at m; grind)
    let _ : Finite N := Module.finite_of_finite F
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f i
  rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod] at ht
  by_contra! i
  interval_cases finrank F N <;> norm_num at ht

theorem ram_projection (hn : B.Nondegenerate) (d : finrank F U = 2)
    (hl : finrank F L = 2)
    {x y z : U} (h : (x,z) ∈ L) (k : y ∈ image L)
    (i : x ≠ y) (j : y ≠ 0) (u : z ≠ 0) (m : B x x = 0) :
    finrank F (image L) = if B x y = 0 then 1 else 2 := by
  have t : x ∈ image L := ⟨_,h,rfl⟩
  have a := pos_rank k j
  have b := Submodule.finrank_le (image L)
  split
  · rename_i p
    have ex : x = 0 := by
      by_contra q
      have f := LinearMap.BilinForm.finrank_orthogonal hn (Submodule.span F {x})
      have r : x ∈ B.orthogonal (Submodule.span F {x}) := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro w hw
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [map_smul,LinearMap.smul_apply,m,smul_zero]
      have s : y ∈ B.orthogonal (Submodule.span F {x}) := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro w hw
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [map_smul,LinearMap.smul_apply,p,smul_zero]
      have t₁ := two_distinct r s q j i
      have t₂ := pos_rank (N:=Submodule.span F {x}) (Submodule.subset_span rfl) q
      omega
    have hx : (x,z) ∈ vert L := ⟨h,ex⟩
    have hy := pos_rank hx (fun g => u (congrArg Prod.snd g))
    have e : finrank F (image L) + finrank F (vert L) = finrank F L := dim_on _ _
    omega
  · rename_i p
    have := two_distinct t k (by intro g; rw [g,map_zero] at p; exact p rfl) j i
    omega

#print axioms dimension
#print axioms ram_projection
end FourSelmer.Signed
