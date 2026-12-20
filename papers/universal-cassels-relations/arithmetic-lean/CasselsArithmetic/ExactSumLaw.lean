module

public import CasselsArithmetic.ExactSumPlaces

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ExactSum
open Delta _root_.NumberField IsDedekindDomain
set_option maxHeartbeats 1200000

theorem finite (x : Br ℚ) : Function.HasFiniteSupport (MS.finiteInv (base x)) := by
  refine ((brauerSupport ℚ x).finite_toSet.image primeIndex).subset ?_
  intro p hp
  let v := primeIndex.symm p
  refine ⟨v,?_,primeIndex.apply_symm_apply p⟩
  apply (mem_brauerSupport ℚ).mpr
  intro h
  apply hp
  apply (finite_zero _ _).mpr
  have t : base x (.finite (primeIndex v).val (primeIndex v).property) = 0 :=
    (finite_inv_split x v).mp h
  exact Eq.mp (congrArg (fun u : Nat.Primes => base x (.finite u.val u.property) = 0)
    (primeIndex.apply_symm_apply p)) t

/-- Includes the unique real place; the summands need not split there. -/
theorem all (x : Br ℚ) (m : (2:ℕ) • x=0) : total (base x) = 0 := by
  have s := sumLocalInv_brLocalization_eq_zero ℚ x
  rw [sumLocalInv_brLocalization ℚ x (S := brauerSupport ℚ x) (fun _ hv => hv)] at s
  have r : ∑ᶠ v, finiteInvAt ℚ v x = ∑ᶠ p, MS.finiteInv (base x) p := by
    apply finsum_eq_of_bijective primeIndex primeIndex.bijective
    exact finite_eq x m
  rw [total,add_comm,← r,finsum_eq_sum_of_support_subset _ (s := brauerSupport ℚ x)
    (fun v hv => (mem_brauerSupport ℚ).2 hv)]
  simpa only [Fintype.sum_unique,real_eq x m] using s

end ExactSum
end
end CasselsRelations.Arith
