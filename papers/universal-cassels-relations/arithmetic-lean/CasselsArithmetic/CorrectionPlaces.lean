module

public import CasselsArithmetic.ExactSumLaw
public import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Correction
open Delta _root_.NumberField IsDedekindDomain ExactSum
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 85000

/-- Invariance of the local invariant under a continuous change of
the model of the completion. No restriction on the order of the class. -/
theorem transport {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    [TopologicalSpace K] [TopologicalSpace L] [ValuativeRel K] [ValuativeRel L]
    [IsNonarchimedeanLocalField K] [IsNonarchimedeanLocalField L]
    (e : K ≃A[ℚ] L) (x : Br ℚ) :
    invMap K (brBaseChange ℚ K x) = invMap L (brBaseChange ℚ L x) := by
  let _ : Algebra K L := e.toAlgEquiv.toAlgHom.toRingHom.toAlgebra
  have t : IsScalarTower ℚ K L := IsScalarTower.of_algHom e.toAlgEquiv.toAlgHom
  have v : ValuativeExtension K L :=
    ValuativeExtension.of_continuous_algebraMap e.continuous
  let f : K ≃ₐ[K] L := AlgEquiv.ofBijective (Algebra.ofId K L) e.bijective
  let σ : L →ₐ[K] SeparableClosure K :=
    (Algebra.ofId K (SeparableClosure K)).comp f.symm.toAlgHom
  have d : Module.finrank K L = 1 := f.symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)
  rw [← brBaseChange_brBaseChange ℚ K L x,brBaseChange_eq_brRes K L σ,
    invMap_brRes,d,one_smul]

theorem finite (x : Br ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    finiteInvAt ℚ v x = MS.finiteInv (base x) (primeIndex v) := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ : Algebra ℚ (v.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  rw [finiteInvAt_apply]
  exact transport (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v) x

theorem real (x : Br ℚ) (v : InfinitePlace ℚ) :
    infiniteInvAt ℚ v x = infinity (base x .real) := by
  have two (a : AddCircle (1:ℚ)) (h : a ∈ AddSubgroup.torsionBy (AddCircle (1:ℚ)) (2:ℤ)) :
      (2:ℕ) • a = 0 := by
    change (2:ℤ) • a = 0 at h
    rw [← natCast_zsmul a (2:ℕ)]
    exact h
  apply binary (two _ (infiniteInvAt_mem_torsionBy_two ℚ v x)) (two _ _) ((real_zero x v).trans (map_eq_zero_iff _ realInv_injective).symm)
  · have h : infinity (base x .real) ∈ Set.range realInv := ⟨_,rfl⟩
    rw [range_realInv] at h
    exact h

/-- Reciprocity for every global class in the indexing of the Selmer
formula, including corrections of order greater than two. -/
theorem reciprocity (x : Br ℚ) : total (base x) = 0 := by
  have s := sumLocalInv_brLocalization_eq_zero ℚ x
  rw [sumLocalInv_brLocalization ℚ x (S := brauerSupport ℚ x) (fun _ hv => hv)] at s
  have r : ∑ᶠ v, finiteInvAt ℚ v x = ∑ᶠ p, MS.finiteInv (base x) p :=
    finsum_eq_of_bijective primeIndex primeIndex.bijective (finite x)
  rw [total,add_comm,← r,finsum_eq_sum_of_support_subset _ (s := brauerSupport ℚ x)
    (fun v hv => (mem_brauerSupport ℚ).2 hv)]
  simpa only [Fintype.sum_unique,real x] using s

end Correction
end
end CasselsRelations.Arith
