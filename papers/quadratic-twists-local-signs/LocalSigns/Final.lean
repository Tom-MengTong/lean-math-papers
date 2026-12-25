import LocalSigns.HeckeLit
import LocalSigns.DirichletPrimes

/-!
# Theorem 1.1 under the literature inputs, assembled

`Main.lean` proves Theorem 2.1, Theorem 1.2, Corollary 1.3 (ii), (iii) and the integer-point
variant without hypotheses, and Theorem 1.1 under the bundled hypothesis `NewformInputsAll`. This
file replaces that hypothesis by `NewformInputsHeckeAll` (`Interfaces5d.lean`). Its clauses are:
- Lemma 3.1 without its κ computation;
- the Hecke relation for the nebentypus;
- the Atkin–Lehner–Li spanning statement.

This step uses the following results:
- merging conjugate pairs, and `κ_j ≤ 1` (`NewformLit.lean`);
- the κ formula with `orth₃` (`HeckeLit.lean`);
- the Dirichlet prime sums (`DirichletPrimes.lean`).

For the final cusp-form hypothesis see `NewformInputsLocalAll` in
`Interfaces5e.lean` and its application in `LocalHecke.lean`.
-/

namespace LocalSigns

/-- `DirichletPrimeSum`, without hypotheses. -/
theorem dirichletPrimeSum_holds : DirichletPrimeSum :=
  fun (N : ℕ) (hN : 0 < N) (χ : DirichletCharacter ℂ N) => dirichletPrimeSum N hN χ

/-- **Theorem 1.1**, under the explicit hypothesis `NewformInputsHeckeAll`. -/
theorem theorem_1_1_of_newformInputsHecke (hnf : NewformInputsHeckeAll) : Theorem_1_1 :=
  theorem_1_1_of_newformHecke dirichletPrimeSum_holds hnf

/-- **Corollary 1.3**, under the explicit hypothesis `NewformInputsHeckeAll`. -/
theorem corollary_1_3_of_newformInputsHecke (hnf : NewformInputsHeckeAll) : Corollary_1_3 :=
  corollary_1_3_of_newformHecke dirichletPrimeSum_holds hnf

end LocalSigns
