import LocalSigns.WhiteNoise
import LocalSigns.AnalyticVersion
import LocalSigns.CharSumCLT
import LocalSigns.NoiseCov

/-!
# Round 3a of stage 3, assembled

All nine targets of `Interfaces3.lean`, without hypotheses. `analyticVersion` of
`AnalyticVersion.lean` assumed `WhiteNoiseGaussianProcess`; the same file also proves
`analyticVersion_of_isWhiteNoise` without it, and the two agree with `whiteNoiseGaussianProcess`
plugged in.
-/

namespace LocalSigns

/-- `AnalyticVersion` with the hypothesis of `analyticVersion` discharged by `WhiteNoise.lean`. -/
theorem analyticVersion_holds : AnalyticVersion :=
  analyticVersion whiteNoiseGaussianProcess

/-- All nine round-3a interfaces hold. -/
theorem round3a :
    WhiteNoiseExists ∧ WhiteNoiseGaussianProcess ∧ WhiteNoiseIndep ∧ AnalyticVersion ∧
    CharSumCLT ∧ NoiseCovFormula ∧ NoiseKernelBound ∧ ArithCovariance ∧ DerivSecondMoment :=
  ⟨whiteNoiseExists, whiteNoiseGaussianProcess, whiteNoiseIndep, analyticVersion_holds,
    charSumCLT, noiseCovFormula, noiseKernelBound, arithCovariance, derivSecondMoment⟩

end LocalSigns
