import LocalSigns.Stage4b
import LocalSigns.Theorem21
import LocalSigns.Transfer
import LocalSigns.SignsTools
import LocalSigns.Theorem12
import LocalSigns.Corollary13
import LocalSigns.LamPoly

/-!
# Intermediate implications for the sign transfer argument

This module assembles the implications from `AuxSignChanges` to Theorems 2.1 and 1.2
and the character-sum conclusions of Corollary 1.3. `Coords.lean`, `LimitSigns.lean`
and `AuxSigns.lean` supply the remaining ingredients. See `Main.lean` for the
resulting proofs and `LocalHecke.lean` for the cusp-form application.
-/

namespace LocalSigns

/-- **Theorem 2.1, assuming `AuxSignChanges`.** -/
theorem theorem_2_1_of_aux (hA : AuxSignChanges) : Theorem_2_1 :=
  Theorem21.theorem_2_1_of hA sampleTransfer blocksFromWindows

/-- **Theorem 1.2, assuming `AuxSignChanges`.** -/
theorem theorem_1_2_of_aux (hA : AuxSignChanges) : Theorem_1_2 :=
  theorem_1_2 (theorem_2_1_of_aux hA)

/-- **Corollary 1.3 (ii), (iii) and the integer-point variant, assuming `AuxSignChanges`.** -/
theorem corollary_1_3_ii_iii_of_aux (hA : AuxSignChanges) :
    Corollary_1_3_charSums ∧ Corollary_1_3_fekete ∧ Corollary_1_3_sharpIntegers :=
  ⟨corollary_1_3_charSums (theorem_2_1_of_aux hA), corollary_1_3_fekete (theorem_2_1_of_aux hA),
    corollary_1_3_sharpIntegers (theorem_2_1_of_aux hA)⟩

/-- The round-5a and 5b targets proved so far, without hypotheses. -/
theorem stage5_proved :
    (SampleTransfer ∧ BlocksFromWindows) ∧ (SignsToChanges ∧ OpenSignEvent ∧ ThresholdOrder) ∧
    (FeketeIdentity ∧ CharPeriodic ∧ OddRootsFromChanges) ∧ SharpSmoothCoords ∧ LamPolyBound :=
  ⟨⟨sampleTransfer, blocksFromWindows⟩,
    ⟨SignsTools.signsToChanges, SignsTools.openSignEvent, SignsTools.thresholdOrder⟩,
    ⟨feketeIdentity, charPeriodic, oddRootsFromChanges⟩, sharpSmoothCoords, LamPoly.lamPolyBound⟩

end LocalSigns
