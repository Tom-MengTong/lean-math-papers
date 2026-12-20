module

public import CasselsArithmetic.RealizeReads

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} [Fintype J] {f : J → ℕ}
  [(model (coeffA r D) (coeffB r D)).IsElliptic] [(Xcurve r D).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (τ : Places) (d : ψ.degree = 2)
  (h : Good r D) (c : Certified r o.d) (s : ReadCover o D f) (v : covered o r)


theorem ThinSlot.same {M : Type} [AddCommGroup M] (m : ThinSlot M)
    {l l' : M →+ F} (e : l = 0 ↔ l' = 0) : l = l' := by
  apply m.ext
  simp only [active,e]

include h c s v in
set_option maxHeartbeats 1400000 in
theorem reads_onto (test : ∀ w, passes D f w 0 0 →
    everywhere (-2*coeffA r D) (coeffT r D) (scalar f 0 0 w)) : Function.Surjective (selmerReads ψ τ d (real_full h ψ d)) := by
  intro a
  obtain ⟨g,t⟩ := s.roots
  obtain ⟨y,hy,sy⟩ := realize_split ψ τ d h s v t _ (test _ (bits_space ψ τ d h c s v t a))
  have equal (i : J) : readAt ψ τ d y (sitePrime t i) = a.val (sitePrime t i) := by
    apply (retained_thin ψ τ d h s v (sitePrime t i) (.inr ⟨i,rfl⟩)).same
    rw [sy i]
    exact active_zero (M := LocalError ψ (fp (sitePrime t i))) (a.val (sitePrime t i))
  suffices ∃ w : ψ.dual.selmerGroup (L := Loc) τ,
      readAt ψ τ d w fiveSlot = a.val fiveSlot ∧
      ∀ i, readAt ψ τ d w (sitePrime t i) = a.val (sitePrime t i) by
    obtain ⟨w,u,b⟩ := this
    refine ⟨w,outer_ext ψ τ d h c s v _ _ ?_⟩
    intro p hp
    rcases hp with hp|⟨i,hp⟩
    · rw [show p = fiveSlot from Subtype.ext hp]
      exact u
    · rw [show p = sitePrime t i from Subtype.ext hp]
      exact b i
  by_cases ha : a.val fiveSlot = 0
  · exact ⟨y,hy.trans ha.symm,equal⟩
  obtain ⟨z,hz,sz⟩ := realize_five ψ τ d h t
  refine ⟨y+z,?_,?_⟩
  · rw [read_add,hy,zero_add]
    exact (retained_thin ψ τ d h s v fiveSlot (.inl rfl)).same (iff_of_false hz ha)
  · intro i
    rw [read_add,sz i,add_zero,equal i]

variable {n : ℕ} {L : Tail n I} {q : Site n I → ℕ}

include h c in
theorem aligned_exact (z : Aligned o L q D) (v : covered o r) : LeftExact ψ τ d := by
  obtain ⟨g,t⟩ := from_aligned z
  have y : ReadCover o D q := ⟨z.admissible,z.split,⟨g,t⟩,fun m => m.away z⟩
  apply exact_of_reads ψ τ d (real_full h ψ d)
  apply reads_onto ψ τ d h c y v
  intro w k
  refine (everywhere_coordinates h c z v w 0).1.mpr ⟨rfl,?_⟩
  have e := (t.target_passes _).mp k
  rw [z.matrix g t.root] at e
  obtain ⟨x,hx⟩ := (matrix_right (L := L) w).mp e
  exact ⟨x,hx,fun y hy => congrArg Prod.fst (embed_inj L (hy.symm.trans hx))⟩

end
end CasselsRelations.Arith
