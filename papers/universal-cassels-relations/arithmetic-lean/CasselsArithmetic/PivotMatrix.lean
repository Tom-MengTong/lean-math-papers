module

public import CasselsArithmetic.PrimeElimination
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

theorem interpolate {I A : Type} [Fintype I] [DecidableEq I] [AddCommGroup A]
    (l : I → A →+ ZMod 2) (y : I → A)
    (e : ∀ i j, l i (y j) = if i = j then 1 else 0) (b : I → ZMod 2) :
    ∃ x, ∀ i, l i x = b i := by
  refine ⟨∑ j, if b j = 1 then y j else 0, fun i => ?_⟩
  rw [map_sum,Finset.sum_eq_single i]
  · rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (b i) with h|h <;> simp [h,e]
  · intro j _ h
    split <;> simp [e,Ne.symm h]
  · simp

variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
  (U : ∀ p, AddSubgroup (LocalError ψ (fp p)))

include s in
set_option maxHeartbeats 600000 in
/-- A finite identity minor suffices once the principal elimination
and the generation of the retained slots have been certified.
The prime labels need not be distinct. -/
theorem exact_of_minor {I : Type} [Fintype I] [DecidableEq I]
    (cover : PivotCover ψ τ U)
    (p : I → Nat.Primes) (b : ∀ i, LocalError ψ (fp (p i)))
    (gen : ∀ H : ∀ q, AddSubgroup (LocalError ψ (fp q)),
      (∀ i, b i ∈ H (p i)) → ∀ q, U q ≤ H q)
    (y : I → ψ.dual.selmerGroup (L := Loc) τ)
    (minor : ∀ i j, readAt ψ τ d (y j) (p i) (b i) = if i = j then 1 else 0) :
    LeftExact ψ τ d := by
  apply exact_of_reads ψ τ d s
  intro f
  let l : I → (ψ.dual.selmerGroup (L := Loc) τ →+ ZMod 2) := fun i =>
    let _ : Fact (p i).val.Prime := ⟨(p i).property⟩
    testAt ψ τ d (p i).val (b i)
  obtain ⟨x,h⟩ := interpolate l y minor (fun i => f.val (p i) (b i))
  refine ⟨x,pivot_ext ψ τ _ _ U cover ?_⟩
  let H := fun q => (readAt ψ τ d x q - f.val q).ker
  have m := gen H (fun i => AddMonoidHom.mem_ker.mpr (sub_eq_zero.mpr (h i)))
  intro q c k
  exact sub_eq_zero.mp (AddMonoidHom.mem_ker.mp (m q k))

end
end CasselsRelations.Arith
