# Local sign changes of quadratic twists of cusp forms and character sums

Lean 4 companion to the paper by Meng Tong. Start with [the statements](LocalSigns/Statements.lean), [the transfer theorem and its character applications](LocalSigns/Main.lean), and [the cusp-form application](LocalSigns/LocalHecke.lean). All declarations below are in the `LocalSigns` namespace.

## What is proved

| Paper | Declaration | Scope |
|---|---|---|
| Theorem 2.1 | `theorem_2_1_holds` | Both windows under the criterion's arithmetic and kernel hypotheses. Equation (2.1) is expressed as a coefficient recurrence. |
| Theorem 1.2 | `theorem_1_2_holds` | The minimum over all nonzero real coefficient pairs, plus integer sampling for the unsmoothed sum alone. |
| Corollary 1.3(ii) | `corollary_1_3_charSums_holds` | Character sums in the wider window. |
| Corollary 1.3(iii) | `corollary_1_3_fekete_holds` | Distinct roots of odd multiplicity in the stated interval. |
| Additional integer sampling result | `corollary_1_3_sharpIntegers_holds` | The unsmoothed sum in the wider window. |
| Theorem 1.1 and Corollary 1.3, including (i) | `theorem_1_1_of_newformLocal`, `corollary_1_3_of_newformLocal` | Both take `NewformInputsLocalAll` as a hypothesis. |

The scale is prescribed before sampling. The minimizing direction may depend on the sample. In the prime sample one may fix a reduced residue class modulo a fixed positive integer. Modulus one gives the unrestricted sample. The character-sum and Fekete results also cover fundamental discriminants.

## The five inputs for cusp forms

[Interfaces5e.lean](LocalSigns/Interfaces5e.lean) specifies `NewformInputsLocalAll`. For every even weight at least two and every positive level, one choice of data must satisfy all five conditions.

1. The normalized coefficients are multiplicative on coprime arguments.
2. At indices marked real, all the coefficients are real.
3. At each prime the prime-power coefficients come from two local parameters of modulus at most one. At good primes their product is the nebentypus at that prime.
4. The two prime sums in (2.2), with and without complex conjugation, have holomorphic remainders after subtracting the stated logarithmic terms.
5. Oldform dilations and their conjugates span the cusp space in the precise coefficient sense of the definition.

Section 3 supplies these data on paper. In particular, the passage from Rankin–Selberg theory to the two prime sums remains a mathematical input. Lean proves the coefficient recurrence from the local factors in [LocalHecke](LocalSigns/LocalHecke.lean), derives the third prime-sum relation using [HeckeLit](LocalSigns/HeckeLit.lean) and [DirichletPrimes](LocalSigns/DirichletPrimes.lean), and combines conjugate terms in [NewformLit](LocalSigns/NewformLit.lean). See [Probe.lean](verification/Probe.lean) for the conversion at a single weight and level.

## Scope of the intermediate arguments

* The general criterion uses the recurrence form of (2.1). The paper explains its equivalence with the logarithmic identity. [Fekete.lean](LocalSigns/Fekete.lean) proves the implication from sign changes to at least as many distinct odd-multiplicity roots.
* Lemma 4.1 uses the exponent −9/10. For Proposition 5.1 the formal proof uses joint convergence of weighted integrals and simultaneous nonvanishing with probability tending to one. It does not state convergence in the full uniform topology.
* For Lemma 5.2 the code defines the inverse transforms on tests by vertical integrals. The abstract existence and uniqueness statement for causal distributions remains on paper.
* For Proposition 6.1 and Lemma 6.3 the code produces positive and negative tests simultaneously in every direction and rules out bounded mollified L¹ norms in the relevant event. The paper also explains the connection with signed measures.
* Remark 3.2, Corollary 3.3 and Appendix A are outside the formalization.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and Git. Check out the revision cited by the paper. From this directory on a machine with Bash, run

```sh
lake exe cache get
bash verification/verify.sh
```

The project pins Lean 4.36.0 and [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Keep [lake-manifest.json](lake-manifest.json) unchanged. The first command downloads cached dependency artifacts. The script checks the files against [SHA256SUMS](verification/SHA256SUMS), builds the library and runs these checks.

* [Audit.lean](Audit.lean) prints types and axiom dependencies. The script compares its output byte for byte with [AUDIT.txt](AUDIT.txt).
* [Probe.lean](verification/Probe.lean) checks ten examples against the exported statements. [AllAxioms.lean](verification/AllAxioms.lean) checks the dependencies of every declaration in project modules, including generated declarations.
* `lake env leanchecker --fresh LocalSigns` replays the library and its imports from an empty environment. This step can take substantially longer than the project build.

The 61 axiom queries report only `propext`, `Classical.choice` and `Quot.sound`. The axiom check does not discharge any theorem hypotheses.

## Credits and license

Anthropic Claude produced the formalization. OpenAI Codex contributed to the manuscript, reviewed the Lean statements against it, and prepared the additional checks and this release. These were AI-assisted checks. The [repository license](../../LICENSE) applies to the original code. Dependencies retain their own licenses.
