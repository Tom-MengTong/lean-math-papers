import LocalSigns.LaplacePair
import LocalSigns.LaplaceSupport
import LocalSigns.LaplaceFunction
import LocalSigns.MellinFactor

/-!
# Stage 2, assembled

The stage-2 results of `Interfaces2.lean` without hypotheses: the theorems of
`LaplaceSupport.lean` and `LaplaceFunction.lean` that assumed `TestLaplaceDecay`,
`LapPairContourIndep` or `LapPairIntegrable` are applied to their proofs in `LaplacePair.lean`.
-/

namespace LocalSigns

/-- `LapPairSupport`, unconditionally. -/
theorem lapPairSupport_holds : LapPairSupport :=
  lapPairSupport testLaplaceDecay lapPairContourIndep

/-- `LapPairCausal`, unconditionally. -/
theorem lapPairCausal_holds : LapPairCausal :=
  lapPairCausal testLaplaceDecay lapPairContourIndep

/-- `LapPairFunction`, unconditionally. -/
theorem lapPairFunction_holds : LapPairFunction :=
  lapPairFunction testLaplaceDecay

/-- `LapPairLinear`, unconditionally. -/
theorem lapPairLinear_holds : LapPairLinear :=
  lapPairLinear lapPairIntegrable

/-- All fourteen stage-2 interfaces hold. -/
theorem stage2 :
    TestLaplaceDecay ∧ TestLaplaceEntire ∧ LapPairIntegrable ∧ LapPairContourIndep ∧
    LapPairSupport ∧ LapPairCausal ∧ PolyGrowthOfL2 ∧ LapPairFunction ∧ TestClosure ∧
    LapPairAlgebra ∧ LapPairReal ∧ LapPairLinear ∧ MellinFactor ∧ TailBound :=
  ⟨testLaplaceDecay, testLaplaceEntire, lapPairIntegrable, lapPairContourIndep,
    lapPairSupport_holds, lapPairCausal_holds, polyGrowthOfL2, lapPairFunction_holds,
    testClosure, lapPairAlgebra, lapPairReal, lapPairLinear_holds, mellinFactor, tailBound⟩

end LocalSigns
