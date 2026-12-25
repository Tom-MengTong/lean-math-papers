import LocalSigns.NoiseRestrict
import LocalSigns.StochFubini
import LocalSigns.PairingTools
import LocalSigns.Split

/-!
# Round 4a of stage 4, assembled

All twenty targets of `Interfaces4a.lean`, without hypotheses. `splitPairing` of `Split.lean`
assumed `VersionAdditive`, proved in `NoiseRestrict.lean`; `TruncationNoContribution` is proved
without hypotheses (`Split.truncationNoContribution'`).
-/

namespace LocalSigns

/-- (6.1) in pairing form, without hypotheses. -/
theorem splitPairing_holds : SplitPairing := splitPairing versionAdditive

/-- `TruncationNoContribution`, without hypotheses. -/
theorem truncationNoContribution_holds : TruncationNoContribution :=
  Split.truncationNoContribution'

/-- All twenty round-4a interfaces hold. -/
theorem round4a :
    (NoiseSigmaIndep ∧ NoiseGVersionOn ∧ VersionUnique ∧ VersionAdditive ∧ RealIndexConj ∧
      TailZeroOne) ∧
    (StochFubiniDet ∧ Freezing ∧ GaussSmallBall) ∧
    (PrimitiveRep ∧ ValueFromL2Rep ∧ L2RepPoly ∧ MollifierPairing ∧ PairingIntegralSwap ∧
      PositiveBounded) ∧
    (QKernelDominated ∧ SplitPairing ∧ TruncationNoContribution ∧ TruncatedAdmissible ∧ QDecay) :=
  ⟨⟨noiseSigmaIndep, noiseGVersionOn, versionUnique, versionAdditive, realIndexConj, tailZeroOne⟩,
    ⟨stochFubiniDet, freezing, gaussSmallBall⟩,
    ⟨primitiveRep, valueFromL2Rep, l2RepPoly, mollifierPairing, pairingIntegralSwap,
      positiveBounded⟩,
    ⟨qKernelDominated, splitPairing_holds, truncationNoContribution_holds, truncatedAdmissible,
      qDecay⟩⟩

end LocalSigns
