module

public import CasselsArithmetic.FrobeniusBound

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology ValuativeRel
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

abbrev inert (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Subgroup (AbsoluteGaloisGroup K) :=
  (inertiaSubgroup K).map (absoluteGaloisGroupRestrictEquiv K).toMonoidHom

/-- Transport the topological generators from the algebraic closure to
the separable closure used by the cohomology library. -/
theorem inert_generates : ∃ s : AbsoluteGaloisGroup K,
    (Subgroup.closure (insert s (inert K : Set (AbsoluteGaloisGroup K)))).topologicalClosure = ⊤ := by
  obtain ⟨σ,hσ⟩ := exists_isArithFrobeniusLift K
  let e := absoluteGaloisGroupRestrictEquiv K
  refine ⟨e σ, ?_⟩
  let U := Subgroup.closure (insert (e σ) (inert K : Set (AbsoluteGaloisGroup K)))
  have k : Subgroup.zpowers σ ⊔ inertiaSubgroup K ≤ U.comap e.toMonoidHom := by
    apply sup_le
    · rw [Subgroup.zpowers_eq_closure, Subgroup.closure_le]
      exact Set.singleton_subset_iff.mpr (Subgroup.subset_closure (Set.mem_insert _ _))
    · intro g hg
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (show e g ∈ inert K from ⟨g,hg,rfl⟩))
  have t : (⊤ : Subgroup (Field.absoluteGaloisGroup K)) ≤
      U.topologicalClosure.comap e.toMonoidHom := by
    rw [← hσ.topologicalClosure_zpowers_sup_inertiaSubgroup]
    exact Subgroup.topologicalClosure_minimal _ (k.trans (Subgroup.comap_mono U.le_topologicalClosure))
      (U.isClosed_topologicalClosure.preimage e.continuous)
  apply top_unique
  intro g _
  obtain ⟨y,rfl⟩ := e.surjective g
  exact t (Subgroup.mem_top y)

end
end CasselsRelations.Arith
