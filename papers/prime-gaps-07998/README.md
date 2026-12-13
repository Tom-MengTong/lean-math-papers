# A bound below 0.8 for normalized prime gaps

[Theorem](Integration/Verified.lean#L128) · [Interval version](Integration/Verified.lean#L137) · [Standalone statements](Checks/Statement.lean) · [Applications](Checks/Apply.lean) · [Axiom audit](Audit.lean)

For the increasing sequence of primes starting at 2, with natural logarithms, the Lean proof gives

$$
\limsup_{n\to\infty}\frac{p_{n+1}-p_n}{\sqrt{p_n}\log p_n}
\le \frac{7997711387038939}{10^{16}} < \frac{7998}{10000}.
$$

It also proves eventual boundedness of the quotient and existence of a prime in $(x,x+0.7998\sqrt{x}\log x]$ for every sufficiently large real $x$. No effective starting point is given. This length exceeds the separation of consecutive squares for large square inputs.

## Reproduction

Use [elan](https://github.com/leanprover/elan), Git with sparse checkout, Python 3.10 or newer and a POSIX shell. Start here, in `papers/prime-gaps-07998`. The first two commands download public dependencies. Allow ample space for several large Lean projects. The proof and all imports use Lean **4.34.1**.

```sh
lake exe cache get
python3 -B scripts/check_external.py --fetch --prepare-only
sh scripts/check.sh all
sh scripts/check_exports.sh apply
```

**Run the complete check.** Plain `lake build` builds the local library only. The `all` step also builds the external developments, compiles the four integration modules, prints the theorem types and axiom lists, and replays the local and integration modules. Run `sh scripts/check.sh fresh` for a further replay of the last module and imports from an empty environment using Lean's kernel. The `apply` step typechecks three direct applications against separately compiled Mathlib-only statements.

The final declarations have no mathematical hypotheses. Their transitive axiom lists consist of `propext`, `Classical.choice` and `Quot.sound`. In particular [ordinary RH](Integration/Verified.lean#L23) is supplied by a proof term. This is a formalization of the main theorem. Intermediate reductions with explicit arguments are retained for inspection.

## Guide to the proof

The namespace is `PrimeGaps`. Start at [gapProved](Integration/Verified.lean#L123), which applies `reductionToUnitOnly` to the proven `HB.unitFloors`. The terms “column” and “prefix” refer to a vector of arithmetic weights and its restriction to an initial segment.

| Part of the argument | Source |
|---|---|
| Normalization, prime enumeration and nonvacuous limsup | [Conclusion](PrimeGaps07998/Conclusion.lean) |
| Five weights, signs of the fifteen entries and their combined cost | [FiveColumns](PrimeGaps07998/FiveColumns.lean), [CrossProof](PrimeGaps07998/CrossProof.lean#L69) |
| Admissible prefixes and the short interval estimate | [PrefixSpan](PrimeGaps07998/PrefixSpan.lean), [SharpError](PrimeGaps07998/SharpError.lean#L18), [UnitReduction](PrimeGaps07998/UnitReduction.lean) |
| Truncated convolution, product constraints and frequency sums | [Truncated](PrimeGaps07998/Truncated.lean), [FrameTotal](PrimeGaps07998/FrameTotal.lean), [Bilinear](PrimeGaps07998/Bilinear.lean), [WeightedLine](PrimeGaps07998/WeightedLine.lean#L36) |
| Ordered smooth factors and all tag costs | [FirstCut](PrimeGaps07998/FirstCut.lean), [ShellCompletion](PrimeGaps07998/ShellCompletion.lean), [UnitProved](PrimeGaps07998/UnitProved.lean#L40) |
| Sieve estimate on the two exterior regions | [RosserPair](PrimeGaps07998/RosserPair.lean), [OuterProved](PrimeGaps07998/OuterProved.lean#L64), [WingProof](PrimeGaps07998/WingProof.lean) |
| Explicit formula, insertion, majorization and limiting argument | [WeilUnderRH](Integration/WeilUnderRH.lean), [InsertionProof](PrimeGaps07998/InsertionProof.lean), [AnalyticInputs](PrimeGaps07998/AnalyticInputs.lean), [Reduction](PrimeGaps07998/Reduction.lean) |
| Fixed polygon, exterior area and absolute integral | [Nodes](PrimeGaps07998/Nodes.lean), [Witness](PrimeGaps07998/Witness.lean), [SignCell](PrimeGaps07998/SignCell.lean), [FourierProof](PrimeGaps07998/FourierProof.lean#L38) |

## Sources and scope

* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) is pinned in the Lake manifest.
* [OpenAI's ordinary RH theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) is built from its unmodified source.
* [Zeta23](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23) supplies the explicit formula. [The preparation script](scripts/check_external.py) makes eight proof syntax or lemma name changes in four files in a separate compatibility copy, checking both sets of digests. The two upstream checkouts are kept separate from this repository.
* The 325 integer ordinates come from Rafael Blanquer Robles, [Rational Fourier certificates for prime gaps, explicit intervals, and arithmetic progressions, v2](https://zenodo.org/records/24429650). To compare the data offline use `python3 -B scripts/check_nodes.py /path/to/prime-gaps-v2-supplement.zip`. No archive code is run. The proof bounds the integral by piecewise Taylor estimates with kernel-checked integer comparisons. The optional sample-based reduction is unused.

## Additional checks

To export proof terms, build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) with the same Lean 4.34.1 compiler. Put it and the standalone `con-leche` and `nanoda_bin` checkers from the [4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0) on PATH. Then run `sh scripts/check_exports.sh all`. Allow several extra GiB. [The comparison](Checks/compare.py) checks definitions and statement structure, including four compiler-generated numeral proofs. It complements proof checking. Neither program assesses the mathematical interpretation or priority of the result.

OpenAI Codex was used extensively in developing the argument, writing and checking the Lean code, and preparing this guide.
