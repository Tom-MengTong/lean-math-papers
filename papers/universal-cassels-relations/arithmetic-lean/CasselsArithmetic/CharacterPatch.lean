module

public import CasselsArithmetic.ErrorCharacters
public import CasselsArithmetic.FullTate

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open QuotientAddGroup Filter
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

abbrev LocalReads (ψ : Isogeny W.toAffine V.toAffine) :=
  ∀ p : Nat.Primes, LocalError ψ (fp p) →+ ZMod 2

def CompatibleReads (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) :=
  { f : LocalReads ψ // ∀ a : rawKernel ψ, (∑ᶠ p, f p (diagonal ψ τ a (fp p))) = 0 }

variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

def readAt (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) (y : ψ.dual.selmerGroup (L := Loc) τ) : LocalReads ψ :=
  fun p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    (AddMonoidHom.eval y).comp (testAt ψ τ d p.val)

def selmerReads (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
    (y : ψ.dual.selmerGroup (L := Loc) τ) : CompatibleReads ψ τ :=
  ⟨readAt ψ τ d y,fun a => diagonal_sum ψ τ d a y s⟩

include d in
theorem error_two (v : Place) (x : LocalError ψ v) : (2:ℕ) • x = 0 := by
  obtain ⟨a,rfl⟩ := mk'_surjective (ψ.baseChange (Loc v)).kummerMap.range x
  rw [← map_nsmul,h1_killed _ ((local_degree ψ _).trans d),map_zero]

include s in
theorem real_slot (b : ∀ v, LocalError ψ v) : b .real = 0 := by
  obtain ⟨a,e⟩ := mk'_surjective (ψ.baseChange ℝ).kummerMap.range (b .real)
  exact e.symm.trans ((eq_zero_iff _).mpr (s a))

include d s in
set_option maxHeartbeats 1000000 in
/-- Separation needs no assumption of local or global duality. -/
theorem patch_by_chars (b : ∀ v, LocalError ψ v) (k : AwayZero ψ b) :
    b ∈ (diagonal ψ τ).range ↔
      ∀ f : CompatibleReads ψ τ, (∑ᶠ p, f.val p (b (fp p))) = 0 := by
  constructor
  · rintro ⟨a,rfl⟩ f
    exact f.property a
  intro h
  by_contra e
  obtain ⟨χ,diag,bad⟩ := outside_diagonal (diagonal ψ τ) (error_two ψ d) b e
  let f : CompatibleReads ψ τ :=
    ⟨fun p => χ.comp (injectSlot (LocalError ψ) p),fun a =>
      (character_slots χ _ (real_slot ψ s _) (diagonal_cofinite ψ τ a)).symm.trans (diag a)⟩
  exact bad ((character_slots χ b (real_slot ψ s b) k).trans (h f))

set_option maxHeartbeats 850000 in
theorem exact_of_reads (onto : Function.Surjective (selmerReads ψ τ d s)) :
    LeftExact ψ τ d := by
  let h := right_of_real ψ τ d s
  rw [leftExact_iff_kernel ψ τ d h]
  apply SetLike.ext
  intro x
  rw [AddMonoidHom.mem_ker]
  refine ⟨fun e => ?_,fullTate_projected ψ τ d h x⟩
  obtain ⟨z,ez⟩ := global_lift ψ τ d x
  obtain ⟨a,r⟩ := local_tuple ψ τ x z ez
  apply (obstruction_exact ψ τ d x).mp
  rw [patch_iff ψ τ d x ez r,
    patch_by_chars ψ τ d s _ (tuple_cofinite ψ τ r)]
  intro f
  obtain ⟨y,rfl⟩ := onto f
  exact (fullTate_lift ψ τ d h x y ez r).symm.trans (DFunLike.congr_fun e y)

end
end CasselsRelations.Arith
