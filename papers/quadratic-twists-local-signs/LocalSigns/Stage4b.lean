import LocalSigns.Lemma62
import LocalSigns.Lemma63
import LocalSigns.NewCoordOsc
import LocalSigns.Prop61

/-!
# Round 4b of stage 4, assembled

The five targets of `Interfaces4b.lean`, without hypotheses: Lemma 6.2 and `MollifiedL2Rep`
(`Lemma62.lean`), Lemma 6.3 (`Lemma63.lean`, assuming them), the elimination in the coordinates
of (6.1) (`NewCoordOsc.lean`, assuming Lemma 6.3) and Proposition 6.1 (`Prop61.lean`, assuming
the elimination).
-/

namespace LocalSigns

/-- **Lemma 6.3**, without hypotheses. -/
theorem lemma_6_3_holds : Lemma_6_3 := lemma_6_3 lemma_6_2 mollifiedL2Rep

/-- The elimination of Proposition 6.1, without hypotheses. -/
theorem newCoordOsc_holds : NewCoordOsc := newCoordOsc lemma_6_3_holds

/-- **Proposition 6.1**, without hypotheses. -/
theorem proposition_6_1_holds : Proposition_6_1 := proposition_6_1 newCoordOsc_holds

/-- All five round-4b interfaces hold. -/
theorem round4b :
    Lemma_6_2 ∧ MollifiedL2Rep ∧ Lemma_6_3 ∧ NewCoordOsc ∧ Proposition_6_1 :=
  ⟨lemma_6_2, mollifiedL2Rep, lemma_6_3_holds, newCoordOsc_holds, proposition_6_1_holds⟩

end LocalSigns
