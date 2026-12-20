module

public import CasselsArithmetic.RepresentativeSupport

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

variable {n : ℕ} (l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ)
  (t : ψ.dual.selmerGroup (L := Loc) τ)

/-- An arbitrary representative of the local error for each basis input. -/
def TestRows (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {n : ℕ} (l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ)
    (a : Fin n → ∀ v, LocalError ψ v) : Prop :=
  ∀ i, reduceErrors (diagonal ψ τ) (a i) = selmerTuple ψ τ d (l (unitVec i))

/-- There are n(n+1) entries. Each entry is itself a family over all primes. -/
def FiniteGrid (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {n : ℕ} (l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ)
    (t : ψ.dual.selmerGroup (L := Loc) τ) (a : Fin n → ∀ v, LocalError ψ v) : Prop :=
  ∀ i j, Function.HasFiniteSupport (fun p => tateTerms ψ τ d (a i) p (probes l t j))

/-- One additive section supplies a choice of representatives simultaneously.
The conclusion keeps the actual local kernel classes witnessing the rows. -/
theorem rows_exist :
    ∃ s : ψ.dual.selmerGroup (L := Loc) τ →+ rawMiddle ψ, (∀ x, rawOut ψ (s x) = x.val) ∧
      ∃ a : Fin n → ∀ v, rawKernel (ψ.baseChange (Loc v)),
        (∀ i, Represents ψ τ (s (l (unitVec i))) (a i)) ∧
          TestRows ψ τ d l (fun i => tupleClass ψ (a i)) := by
  obtain ⟨s,e⟩ := global_section ψ τ d
  choose a h using fun i => local_tuple ψ τ (l (unitVec i)) _ (e _)
  exact ⟨s,e,a,h,fun i => (selmerTuple_eq ψ τ d _ (e _) (h i)).symm⟩

set_option maxHeartbeats 650000 in
/-- It suffices to check one grid. Necessity holds for every grid,
including one formed from unrelated choices of lifts in the different rows. -/
theorem grid_iff (g : Generates l t)
    (k : t ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range)
    (a : Fin n → ∀ v, LocalError ψ v) (e : TestRows ψ τ d l a) :
    Function.Surjective (forgetLeft ψ τ d) ↔ FiniteGrid ψ τ d l t a := by
  have test : ∀ i, l (unitVec i) ∈ (forgetLeft ψ τ d).range ↔
      Function.HasFiniteSupport (tateTerms ψ τ d (a i)) :=
    fun i => left_mem_support ψ τ d g _ _ (e i)
  constructor
  · intro s i
    exact (support_probes g (tateTerms ψ τ d (a i))).mp ((test i).mp (s (l (unitVec i))))
  · intro f
    have mt : t ∈ (forgetLeft ψ τ d).range :=
      (lifted_zero ψ τ d t k).imp fun _ h => h.1
    have u := g (forgetLeft ψ τ d).range mt
      (fun i => (test i).mpr ((support_probes g (tateTerms ψ τ d (a i))).mpr (f i)))
    intro x
    exact show x ∈ (forgetLeft ψ τ d).range by rw [u]; trivial

end
end CasselsRelations.Arith
