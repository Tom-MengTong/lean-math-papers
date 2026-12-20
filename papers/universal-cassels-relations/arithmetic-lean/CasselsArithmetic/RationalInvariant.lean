module

public import CasselsArithmetic.RationalPlaces
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open NumberField IsDedekindDomain TauCeti.ClassFieldTheory

/-- In the two-torsion of ℚ/ℤ, the zero test determines the value. -/
theorem read_binary (x : AddCircle (1:ℚ)) (z : ZMod 2) (m : (2:ℕ) • x = 0)
    (e : x = 0 ↔ z = 0) : x = ZMod.toRatAddCircle 2 z := by
  have u : x ∈ (ZMod.toRatAddCircle 2).range := by
    rw [ZMod.toRatAddCircle_range, AddSubgroup.torsionBy.nsmul_iff]
    exact m
  obtain ⟨a,rfl⟩ := u
  rw [map_eq_zero_iff _ (ZMod.toRatAddCircle_injective 2)] at e
  exact congrArg _ (two_ext (by rw [Nat.card_eq_fintype_card,ZMod.card]) e)

def primeIndex : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes :=
  Rat.HeightOneSpectrum.primesEquiv

theorem finite_inv_split (x : Br ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    finiteInvAt ℚ v x = 0 ↔
      brBaseChange ℚ (Loc (.finite (primeIndex v).val (primeIndex v).property)) x = 0 := by
  rw [finiteInvAt_eq_zero_iff]
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
  constructor
  · intro h
    exact brBaseChange_eq_zero_of_algHom e.toRingHom.toRatAlgHom h
  · intro h
    have u : brBaseChange ℚ ℚ_[p.val] x = 0 := h
    exact brBaseChange_eq_zero_of_algHom e.symm.toRingHom.toRatAlgHom u

theorem infinite_inv_zero (x : Br ℚ) (r : brBaseChange ℚ ℝ x = 0) (w : InfinitePlace ℚ) :
    infiniteInvAt ℚ w x = 0 := by
  let e := (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)).symm
  exact (infiniteInvAt_eq_zero_iff ℚ w x).mpr (brBaseChange_eq_zero_of_algHom e.toRingHom.toRatAlgHom r)

theorem sum_finite_inv (x : Br ℚ) (r : brBaseChange ℚ ℝ x = 0) :
    ∑ᶠ v, finiteInvAt ℚ v x = 0 := by
  have s := sumLocalInv_brLocalization_eq_zero ℚ x
  rw [sumLocalInv_brLocalization ℚ x (S := brauerSupport ℚ x) (fun _ hv => hv)] at s
  simp only [infinite_inv_zero x r, Finset.sum_const_zero, add_zero] at s
  rw [finsum_eq_sum_of_support_subset _ (s := brauerSupport ℚ x)
    (fun v hv => (mem_brauerSupport ℚ).2 hv)]
  exact s

/-- The sum formula in the indexing of the paper. Only the equivalence
of the local zero tests is needed, since the global class is killed by two. -/
theorem binary_reciprocity (x : Br ℚ) (m : (2:ℕ) • x = 0) (r : brBaseChange ℚ ℝ x = 0)
    (f : Nat.Primes → ZMod 2) (s : Function.HasFiniteSupport f)
    (e : ∀ p : Nat.Primes, brBaseChange ℚ (Loc (.finite p.val p.property)) x = 0 ↔ f p = 0) :
    ∑ᶠ p, f p = 0 := by
  apply ZMod.toRatAddCircle_injective 2
  rw [map_finsum _ s, map_zero, ← sum_finite_inv x r]
  symm
  apply finsum_eq_of_bijective primeIndex primeIndex.bijective
  intro v
  exact read_binary _ _ ((map_nsmul (finiteInvAt ℚ v) 2 x).symm.trans (by rw [m,map_zero]))
    ((finite_inv_split x v).trans (e _))

end
end CasselsRelations.Arith
