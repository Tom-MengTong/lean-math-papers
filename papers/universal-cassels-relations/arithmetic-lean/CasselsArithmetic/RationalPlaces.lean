module

public import CasselsArithmetic.SelmerPlaces
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Global.InvariantSum
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open IsDedekindDomain NumberField TauCeti.ClassFieldTheory

variable (x : Br ℚ) (h : ∀ v : Place, brBaseChange ℚ (Loc v) x = 0)
include h

/-- Split over the rational p-adics implies split over the adic completions
used by the number-field invariant map. -/
theorem finite_split (v : HeightOneSpectrum (𝓞 ℚ)) :
    let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
    brBaseChange ℚ (v.adicCompletion ℚ) x = 0 := by
  let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have u : brBaseChange ℚ ℚ_[p.val] x = 0 := h (.finite p.val p.property)
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toAlgEquiv.toRingEquiv
  exact brBaseChange_eq_zero_of_algHom e.toRingHom.toRatAlgHom u

theorem infinite_split (w : InfinitePlace ℚ) :
    brBaseChange ℚ w.Completion x = 0 := by
  let e := (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)).symm
  have u : brBaseChange ℚ ℝ x = 0 := h .real
  exact brBaseChange_eq_zero_of_algHom e.toRingHom.toRatAlgHom u

theorem localization_zero : brLocalization ℚ x = 0 := by
  refine Prod.ext (DFinsupp.ext fun v => ?_) (funext fun w => ?_)
  · rw [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply]
    exact finite_split x h v
  · rw [brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply]
    exact infinite_split x h w

end
end CasselsRelations.Arith
