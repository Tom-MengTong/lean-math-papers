import LocalSigns.Coords
import LocalSigns.LimitSigns
import LocalSigns.AuxSigns
import LocalSigns.Theorem11

/-!
# The main theorems of the paper, assembled

* **Theorem 2.1** (sign transfer), **Theorem 1.2** (character sums), **Corollary 1.3 (ii), (iii)**
  and the integer-point variant `Corollary_1_3_sharpIntegers`: proved without hypotheses.
* **Theorem 1.1** (cusp forms) and **Corollary 1.3** as a whole (its part (i) is about cusp
  forms): proved **under the explicit hypothesis `NewformInputsAll`** (`Interfaces5b.lean`):
  Lemma 3.1 of the manuscript (Deligne, Rankin–Selberg, Soundararajan–Thorner, strong
  multiplicity one) and the Atkin–Lehner–Li decomposition, which mathlib does not have.

GRH is not used anywhere.

For the final cusp-form hypothesis see `NewformInputsLocalAll` in
`Interfaces5e.lean` and its application in `LocalHecke.lean`.
-/

namespace LocalSigns

/-- (2.7) under the auxiliary weights, without hypotheses. -/
theorem auxSignChanges_holds : AuxSignChanges :=
  auxSignChanges dirichletInverseExists coordRelation localZIntegrable fixedTestsCover

/-- **Theorem 2.1**, without hypotheses. -/
theorem theorem_2_1_holds : Theorem_2_1 := theorem_2_1_of_aux auxSignChanges_holds

/-- **Theorem 1.2**, without hypotheses. -/
theorem theorem_1_2_holds : Theorem_1_2 := theorem_1_2 theorem_2_1_holds

/-- **Corollary 1.3 (ii)**, without hypotheses. -/
theorem corollary_1_3_charSums_holds : Corollary_1_3_charSums :=
  corollary_1_3_charSums theorem_2_1_holds

/-- **Corollary 1.3 (iii)**, without hypotheses. -/
theorem corollary_1_3_fekete_holds : Corollary_1_3_fekete :=
  corollary_1_3_fekete theorem_2_1_holds

/-- The integer-point variant of Corollary 1.3 (ii), without hypotheses. -/
theorem corollary_1_3_sharpIntegers_holds : Corollary_1_3_sharpIntegers :=
  corollary_1_3_sharpIntegers theorem_2_1_holds

/-- **Theorem 1.1**, under the explicit hypothesis `NewformInputsAll`. -/
theorem theorem_1_1_of_newformInputs (hnf : NewformInputsAll) : Theorem_1_1 :=
  theorem_1_1 theorem_2_1_holds hnf

/-- **Corollary 1.3**, under the explicit hypothesis `NewformInputsAll` (needed for part (i)). -/
theorem corollary_1_3_of_newformInputs (hnf : NewformInputsAll) : Corollary_1_3 :=
  fun (α β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) =>
    ⟨corollary_1_3_cusp theorem_2_1_holds hnf α β hα hαβ hβ,
      corollary_1_3_charSums_holds α β hα hαβ hβ, corollary_1_3_fekete_holds α β hα hαβ hβ⟩

end LocalSigns
