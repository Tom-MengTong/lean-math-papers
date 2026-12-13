import PrimeGaps07998.Reduction
import PrimeGaps07998.CrossProof
import PrimeGaps07998.SampleEstimate
import PrimeGaps07998.AnalyticInputs
import PrimeGaps07998.ResidualProof
import PrimeGaps07998.RightWeil
import PrimeGaps07998.ShortPrimes
import PrimeGaps07998.OuterReduction
import PrimeGaps07998.OuterProved
import PrimeGaps07998.WingProof
import PrimeGaps07998.InsertionProof
import PrimeGaps07998.UnitReduction
import PrimeGaps07998.UnitProved
import Integration.Digamma
import Integration.Gamma
import Integration.WeilUnderRH
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

/-! Compose the local proof with the two pinned upstream developments.
The four final declarations below have no mathematical hypotheses. -/
namespace PrimeGaps

theorem ordinaryRH : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem realWeil : RealWeil := realWeil_of_RH ordinaryRH

/-- RH and the explicit formula are already supplied. The remaining
analytic estimates and the Fourier witness are explicit arguments. -/
theorem reductionWithPublicInputs (hc : CrossInput) {F : TestData}
    (hF : Approximation F) (hb : WitnessBounds F) : GapTheorem :=
  reduction realWeil hc hF hb

/-- Specialization to the explicit polygon. Its area, both wings and
denominator have already been checked on the original integer nodes. -/
theorem reductionWithPolygon (hc : CrossInput)
    (hF : Approximation (data Fourier.witness))
    (hn : (data Fourier.witness).norm ≤
      (74959688984412402208 + 21753036725997) / 10^20) : GapTheorem :=
  reductionWithPublicInputs hc hF (Fourier.witness_bounds hn)

/-- Same polygon, now with all three static entries discharged. -/
theorem reductionWithMoving (hm : MovingInput)
    (hF : Approximation (data Fourier.witness))
    (hn : (data Fourier.witness).norm ≤
      (74959688984412402208 + 21753036725997) / 10^20) : GapTheorem :=
  reductionWithPolygon hm.toCross hF hn

/-- All fifteen arithmetic entries are proved in CrossProof. -/
theorem reductionAfterCross (hF : Approximation (data Fourier.witness))
    (hn : (data Fourier.witness).norm ≤
      (74959688984412402208 + 21753036725997) / 10^20) : GapTheorem :=
  reductionWithPolygon cross hF hn

/-- Exact sample argument. The interpolation and all periodization
errors have been removed from the hypotheses. -/
theorem reductionWithSamples (hF : Approximation (data Fourier.witness))
    (hs : Fourier.SampleBound) : GapTheorem :=
  reductionAfterCross hF hs.norm

/-- The polygon and all arithmetic entries are discharged without an FFT input. -/
theorem reductionAfterWitness (hF : Approximation (data Fourier.witness)) : GapTheorem :=
  reductionWithPublicInputs cross hF Fourier.certified_witness

/-- Smooth approximation and majorization have been proved. -/
theorem reductionAfterSmoothing (hi : Insertion) (hc : Residual) (ho : OuterBound) :
    GapTheorem := smooth_reduction realWeil hi hc ho

theorem residualProved : Residual := residual_of_gamma gammaControl

/-- Only insertion into the physical sum and the outer prime bound remain. -/
theorem reductionAfterResidual (hi : Insertion) (ho : OuterBound) : GapTheorem :=
  reductionAfterSmoothing hi residualProved ho

theorem positiveFormula {k : ℝ → ℂ} {y : ℝ} (hk : Test k) (hy : 1 ≤ y)
    (hr : PositiveSide.Away k y) :
    weilRHS k = PositiveSide.mainTerm k - PositiveSide.primeSum k - PositiveSide.tail k :=
  PositiveSide.formula hk hy hr gammaControl PositiveSide.gammaSeries

theorem outerBoundOfShort (hB : Wings.ShortPrimes) : OuterBound :=
  outer_of_boxes gammaControl PositiveSide.gammaSeries (Wings.short_iff.mp hB)

theorem reductionAfterWings (hi : PhysicalInsertion) (hB : Wings.ShortPrimes) : GapTheorem :=
  physical_reduction realWeil gammaControl PositiveSide.gammaSeries hi (Wings.short_iff.mp hB)

/-- No Fourier test or spectral expression occurs in either premise. -/
theorem reductionToShortIntervals (hp : Sharp.ShortPairs) (hB : Wings.ShortPrimes) : GapTheorem :=
  reductionAfterWings (Sharp.physical_of_short hp) hB

theorem reductionToSignedFloors (hf : Sharp.SignedFloors) (hB : Wings.ShortPrimes) : GapTheorem :=
  reductionToShortIntervals (Sharp.short_of_floors hf) hB

/-- Alternate outer route. All coprime two-factor discrepancies on the
real interval have been estimated in the local core. The combinatorial
linear sieve remains an explicit input. -/
theorem reductionWithLinearSieve (hf : Sharp.SignedFloors) (hs : Upper.LinearSieve) : GapTheorem :=
  reductionToSignedFloors hf (Upper.short hs)

theorem reductionToTail (ht : Sharp.TailFloors) (hB : Wings.ShortPrimes) : GapTheorem :=
  reductionToShortIntervals (Sharp.tail_iff_short.mp ht) hB

theorem reductionToTailAndSieve (ht : Sharp.TailFloors) (hs : Upper.LinearSieve) : GapTheorem :=
  reductionToTail ht (Upper.short hs)

/-- All genuine second prefixes are discharged. The sole remaining first
premise retains von Mangoldt on the longer unit-column quotient range. -/
theorem reductionToUnit (hu : Sharp.UnitFloors) (hB : Wings.ShortPrimes) : GapTheorem :=
  reductionToShortIntervals (Sharp.unit_iff_short.mp hu) hB

theorem reductionToUnitAndSieve (hu : Sharp.UnitFloors) (hs : Upper.LinearSieve) :
    GapTheorem := reductionToUnit hu (Upper.short hs)

/-- On the actual intervals the outer estimate is a theorem. Only the
signed tail for the unit second column is required here. -/
theorem reductionToUnitOnly (hu : Sharp.UnitFloors) : GapTheorem :=
  reductionToUnit hu Rosser.short

theorem outerProved : OuterBound := outerBoundOfShort Rosser.short

open Filter

/-- The prime gap theorem. Every premise of the intermediate reductions is discharged. -/
theorem gapProved : GapTheorem :=
  reductionToUnitOnly HB.unitFloors

/-- An explicit statement on the ordinary, zero-indexed sequence of primes.
Boundedness is included so that the real-valued limsup is nonvacuous. -/
theorem consecutivePrimeGaps :
    let p : ℕ → ℝ := fun n => (Nat.nth Nat.Prime n : ℝ)
    let g := fun n => (p (n+1) - p n) / (Real.sqrt (p n) * Real.log (p n))
    IsBoundedUnder (· ≤ ·) atTop g ∧
      limsup g atTop ≤ 7997711387038939 / 10000000000000000 ∧
      limsup g atTop < 7998 / 10000 :=
  ⟨gapProved.1, gapProved.2.1, lt_of_le_of_lt gapProved.2.1 gapProved.2.2.1⟩

/-- The interval is open at the real left endpoint and closed at the right. -/
theorem primeInShortInterval :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧
      (p : ℝ) ≤ x + (7998 / 10000) * Real.sqrt x * Real.log x := by
  simpa only [hit, headline, gapScale, mul_assoc] using gapProved.2.2.2

/-- The same bound directly on the differences of successive primes. -/
theorem eventuallyConsecutive :
    ∀ᶠ n : ℕ in atTop,
      let p : ℝ := Nat.nth Nat.Prime n
      (Nat.nth Nat.Prime (n+1) : ℝ) - p ≤ (7998 / 10000) * Real.sqrt p * Real.log p := by
  filter_upwards [primeAt_tendsto.eventually gapProved.2.2.2] with n hn
  have he := (div_le_iff₀ (scale_prime_pos n)).mp (gap_le_of_hit hn)
  simpa only [primeAt, headline, gapScale, mul_assoc] using he

#check gapProved
#print axioms gapProved
#check consecutivePrimeGaps
#print axioms consecutivePrimeGaps
#check primeInShortInterval
#print axioms primeInShortInterval
#check eventuallyConsecutive
#print axioms eventuallyConsecutive
#check reductionToUnitOnly
#print axioms reductionToUnitOnly
#print axioms outerProved
#check reductionToUnit
#print axioms reductionToUnit
#check reductionToUnitAndSieve
#print axioms reductionToUnitAndSieve
#check reductionToTail
#print axioms reductionToTail
#check reductionToTailAndSieve
#print axioms reductionToTailAndSieve
#check reductionWithLinearSieve
#print axioms reductionWithLinearSieve
#check reductionToSignedFloors
#print axioms reductionToSignedFloors
#check reductionToShortIntervals
#print axioms reductionToShortIntervals
#check reductionAfterWings
#print axioms reductionAfterWings
#print axioms outerBoundOfShort
#print axioms positiveFormula
#check reductionAfterResidual
#print axioms reductionAfterResidual
#print axioms residualProved
#check reductionAfterSmoothing
#print axioms reductionAfterSmoothing
#check reductionAfterWitness
#print axioms reductionAfterWitness
#check reductionWithSamples
#print axioms reductionWithSamples
#check reductionAfterCross
#print axioms reductionAfterCross
#check reductionWithMoving
#print axioms reductionWithMoving
#check reductionWithPolygon
#print axioms reductionWithPolygon
#check reductionWithPublicInputs
#print axioms reductionWithPublicInputs
#print axioms ordinaryRH
#print axioms realWeil
end PrimeGaps
