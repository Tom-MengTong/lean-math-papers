module

public import CasselsArithmetic.CharacterPatch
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

variable (f g : CompatibleReads ψ τ)

theorem read_finite (a : rawKernel ψ) :
    Function.HasFiniteSupport (fun p => f.val p (diagonal ψ τ a (fp p))) := by
  refine (eventually_cofinite.mp (diagonal_cofinite ψ τ a)).subset ?_
  intro p hp e
  exact hp ((congrArg (f.val p) e).trans (map_zero _))

/-- Isolate one slot using a principal row. The other slots need only agree
on this row, not on their entire local error spaces. -/
theorem recover_slot (a : rawKernel ψ) (p : Nat.Primes)
    (h : ∀ q, q ≠ p → f.val q (diagonal ψ τ a (fp q)) = g.val q (diagonal ψ τ a (fp q))) :
    f.val p (diagonal ψ τ a (fp p)) = g.val p (diagonal ψ τ a (fp p)) := by
  let R := fun q => f.val q (diagonal ψ τ a (fp q)) - g.val q (diagonal ψ τ a (fp q))
  apply sub_eq_zero.mp
  exact (finsum_eq_single R p (fun q hq => sub_eq_zero.mpr (h q hq))).symm.trans
    ((finsum_sub_distrib (read_finite ψ τ f a) (read_finite ψ τ g a)).trans
      (by rw [f.property,g.property,sub_self]))

/-- A subgroup of errors retained at each finite prime. All remaining
coordinates can be eliminated using principal classes, one slot at a time. -/
def PivotCover (ψ : Isogeny W.toAffine V.toAffine) (τ : Places)
    (U : ∀ p, AddSubgroup (LocalError ψ (fp p))) : Prop :=
  ∀ p (b : LocalError ψ (fp p)), ∃ a : rawKernel ψ,
    b - diagonal ψ τ a (fp p) ∈ U p ∧ ∀ q, q ≠ p → diagonal ψ τ a (fp q) ∈ U q

variable (U : ∀ p, AddSubgroup (LocalError ψ (fp p)))

theorem pivot_ext (cover : PivotCover ψ τ U)
    (e : ∀ p, ∀ b ∈ U p, f.val p b = g.val p b) : f = g := by
  apply Subtype.ext
  funext p
  apply AddMonoidHom.ext
  intro b
  obtain ⟨a,h,k⟩ := cover p b
  have known := e p _ h
  rw [map_sub,map_sub,recover_slot ψ τ f g a p (fun q hq => e q _ (k q hq))] at known
  exact sub_left_injective known

variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

include s in
/-- The free slots may be supported at finitely many primes. Surjectivity
only needs to be checked on these slots, without any reciprocity conditions
on the prescribed characters. -/
theorem exact_of_pivots (cover : PivotCover ψ τ U)
    (tests : ∀ l : ∀ p, U p →+ ZMod 2, ∃ y : ψ.dual.selmerGroup (L := Loc) τ,
      ∀ p, ∀ b : U p, readAt ψ τ d y p b.val = l p b) :
    LeftExact ψ τ d := by
  apply exact_of_reads ψ τ d s
  intro f
  obtain ⟨y,h⟩ := tests (fun p => (f.val p).comp (U p).subtype)
  exact ⟨y,pivot_ext ψ τ _ _ U cover (fun p b hb => h p ⟨b,hb⟩)⟩

end
end CasselsRelations.Arith
