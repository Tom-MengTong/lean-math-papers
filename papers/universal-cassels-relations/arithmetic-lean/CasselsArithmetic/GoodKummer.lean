module

public import CasselsArithmetic.InertGenerators

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology ValuativeRel
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
  [WeierstrassCurve.IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
  {m : ℕ} (r : (m : 𝓀[K]) ≠ 0)

omit [W.IsElliptic] in
include r in
theorem inert_trivial : ∀ g ∈ inert K, ∀ x : W.TorsionCoeff m, g • x = x := by
  rintro g ⟨σ,hσ,rfl⟩ x
  apply Subtype.ext
  rw [W.coe_smul_torsionCoeff]
  have k : m • x.val = W.basePointCoeff 0 :=
    (AddSubgroup.torsionBy.nsmul_iff.mp x.property).trans (map_zero _).symm
  exact smul_pointCoeff_eq_self_of_mem_inertiaSubgroup r k hσ

include r in
theorem kummer_vanishes (u : IsUnit (m : K)) :
    (W.kummerMap m u).range ≤ (silentMap (W.TorsionCoeff m) (inert K)).range := by
  rintro _ ⟨P,rfl⟩
  obtain ⟨Q,hQ⟩ := (W.kummerShortExact m u).proj_surjective (W.basePointCoeff P)
  rw [WeierstrassCurve.kummerShortExact_proj, nsmulAddMonoidHom_apply] at hQ
  rw [WeierstrassCurve.kummerMap_eq_H1pi u hQ]
  refine ⟨⟨⟨kummerCocycle hQ, kummerCocycle_mem_Z1 hQ⟩,?_⟩,rfl⟩
  rintro _ ⟨σ,hσ,rfl⟩
  exact kummerCocycle_eq_zero_of_mem_inertiaSubgroup r hQ hσ

omit [W.IsElliptic] in
set_option synthInstance.maxHeartbeats 90000 in
theorem rational_fixed :
    Nat.card (silentDelta (inert K) (inert_trivial W r)).ker =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point m) := by
  let A := silentDelta (inert K) (inert_trivial W r)
  let f : AddSubgroup.torsionBy W.toAffine.Point m → A.ker :=
    fun x => ⟨W.baseTorsionCoeff m x,(mem_silentDelta_ker _ _ _).mpr
      (fun g => W.smul_baseTorsionCoeff g x)⟩
  have b : Function.Bijective f := by
    constructor
    · exact fun _ _ e => W.baseTorsionCoeff_injective m (congrArg Subtype.val e)
    · intro x
      obtain ⟨P,hP⟩ := W.exists_baseTorsionCoeff_eq_of_forall_smul_eq
        ((mem_silentDelta_ker (inert K) (inert_trivial W r) x.val).mp x.property)
      exact ⟨P,Subtype.ext hP⟩
  exact (Nat.card_congr (Equiv.ofBijective f b)).symm

include r in
/-- Local Kummer criterion at good reduction, given the multiplication index.
A cocycle that vanishes on inertia is represented by a local point. -/
theorem inert_kummer (u : IsUnit (m : K))
    (k : (nsmulAddMonoidHom (α := W.toAffine.Point) m).range.index =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point m)) :
    (W.kummerMap m u).range = (silentMap (W.TorsionCoeff m) (inert K)).range := by
  have mn : m ≠ 0 := by intro e; exact r (by rw [e,Nat.cast_zero])
  let _ : Finite (W.TorsionCoeff m) :=
    Nat.finite_of_card_ne_zero (by rw [W.natCard_torsionCoeff u]; exact pow_ne_zero _ mn)
  obtain ⟨σ,g⟩ := inert_generates K
  apply frobenius_bound (inert K) σ g (inert_trivial W r) _ (kummer_vanishes W r u)
  rw [rational_fixed W r, ← k, ← W.ker_kummerMap m u]
  exact le_of_eq (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (W.kummerMap m u)).toEquiv)

end
end CasselsRelations.Arith
