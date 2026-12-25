import LocalSigns.Lemma52
import LocalSigns.LogRatio
import LocalSigns.DistTools
import LocalSigns.Transform

/-!
# Round 3b of stage 3, assembled

All eighteen targets of `Interfaces3b.lean`, without hypotheses. `logRatio` of `LogRatio.lean`
assumed `PrimePowerTerms`, which `Transform.lean` proves.
-/

namespace LocalSigns

/-- `LogRatio` with the hypothesis of `logRatio` discharged by `Transform.lean`. -/
theorem logRatio_holds : LogRatio :=
  logRatio primePowerTerms

/-- All eighteen round-3b interfaces hold. -/
theorem round3b :
    (NoiseGLaw ∧ NoiseKernelDominated ∧ NoiseGVersion ∧ MomentToAdmissible ∧ Lemma52Core ∧
      Lemma52) ∧
    LogRatio ∧
    (SlutskyVarying ∧ ApproxDist ∧ CramerWoldVarying ∧ TendstoInDistLawCongr ∧ AuxProbBridge ∧
      RiemannSumConv ∧ LapPairFunctionC) ∧
    (MellinContEq ∧ BilateralTransform ∧ TruncationError ∧ PrimePowerTerms) :=
  ⟨⟨noiseGLaw, noiseKernelDominated, noiseGVersion, momentToAdmissible, lemma52Core, lemma52⟩,
    logRatio_holds,
    ⟨slutskyVarying, approxDist, cramerWoldVarying, tendstoInDistLawCongr, auxProbBridge,
      riemannSumConv, lapPairFunctionC⟩,
    ⟨mellinContEq, bilateralTransform, truncationError, primePowerTerms⟩⟩

end LocalSigns
