# Lean proofs for mathematics papers

This repository collects the Lean 4 companions to papers by Meng Tong and collaborators. Each paper has its own directory with a pinned Lean toolchain and build instructions. Its guide matches the statements in the paper to the declarations that check them.

## License

Unless a file or directory specifies otherwise, the original Lean proofs, build scripts and other code in this repository are licensed under the [Apache License, Version 2.0](LICENSE) (SPDX `Apache-2.0`).

Third-party material retains its own license, copyright notices and attribution requirements. See the individual project guides for upstream sources and adaptations. The code license does not cover the accompanying papers, their TeX sources, excerpts, figures or tables. Those materials are subject to their own publication terms.

## Papers

### Local sign changes of quadratic twists of cusp forms and character sums

[Proof guide](papers/quadratic-twists-local-signs/README.md) · [Transfer and character sums](papers/quadratic-twists-local-signs/LocalSigns/Main.lean) · [Cusp forms](papers/quadratic-twists-local-signs/LocalSigns/LocalHecke.lean) · [Verification](papers/quadratic-twists-local-signs/verification/verify.sh)

Lean checks the transfer criterion and the character-sum and Fekete applications. The cusp-form results use five explicit newform inputs, including two prime-sum relations supplied on paper.

### Four-Selmer groups of prescribed order in sparse families of quadratic twists

[Proof guide](papers/four-selmer-prescribed-order/README.md) · [Main result](papers/four-selmer-prescribed-order/gaussian/NZExplicit.lean) · [Axiom queries](papers/four-selmer-prescribed-order/verification/AllResults.lean)

Lean checks the sparse-family laws under their stated local hypotheses. The comparison with natural twists in Section 10 takes a specialization of Smith's distribution theorem as an explicit hypothesis.

### Universal relations among Cassels–Tate pairings of simultaneous quadratic twists

[Proof guide](papers/universal-cassels-relations/VERIFICATION.md) · [Theorem 1.1](papers/universal-cassels-relations/arithmetic-lean/CasselsArithmetic/ConclusionCriterion.lean) · [Fixed proof version](https://github.com/Tom-MengTong/lean-math-papers/tree/632896c53cf11ecf016a0ea4fd16d67fb45e5456/papers/universal-cassels-relations)

**Main theorems formalized.** Lean verifies the universal relations, simultaneous realization and attainable ranks for the specified family using the finite-module cochain pairing. The comparison with the classical pairing on the Tate–Shafarevich group is cited from Morgan and Smith.

### A bound below 0.8 for normalized prime gaps

[Proof guide](papers/prime-gaps-07998/README.md) · [Main theorem](papers/prime-gaps-07998/Integration/Verified.lean#L128) · [Fixed proof version](https://github.com/Tom-MengTong/lean-math-papers/tree/2b3a351b6d48d919680f0fc2f6d2edf83fdf921c/papers/prime-gaps-07998)

**Main theorem formalized.** The limsup of consecutive prime gaps divided by the square root of the smaller prime times its natural logarithm is at most 0.7997711387038939. The proof uses pinned upstream proofs of ordinary RH and the explicit formula. Follow the guide for the full build, including the integration modules.

### Bounded moments of Cassels pairing kernels in a prime-parameter family of elliptic curves

[Proof guide](papers/cassels-kernel-moments/README.md) · [Signed recursion](papers/cassels-kernel-moments/CasselsMoments/Chain.lean) · [Axiom audit](papers/cassels-kernel-moments/Audit.lean)

**Partial formalization.** Lean checks the block inequality for alternating forms, the signed expansion and iteration at every positive integer moment order, and selected local and descent identities. The arithmetic and analytic estimates over primes remain in the paper.

### Three-torsion in the Tate–Shafarevich groups of quadratic twists of BSD twins

Hexagon submission `hexagon:2612.01664` · [Lean sources cited in the manuscript](https://github.com/Tom-MengTong/lean-math-papers/tree/94f7a47d54f984d23cf739fd128129158dd7c061/papers/visibility-bsd-twins)

[Proof guide](papers/visibility-bsd-twins/README.md) · [Main theorem](papers/visibility-bsd-twins/VisibilityTwins.lean#L33) · [Axiom audit](papers/visibility-bsd-twins/Audit.lean)

**Partial formalization.** For each admissible parameter, Lean proves that each of the two twists has exactly two rational points. It also checks the auxiliary curve witnesses, local descent tests, a three-torsion equivalence and selected finite counting arguments. The Selmer comparison takes explicit arithmetic hypotheses. The analytic estimates and the full Tate–Shafarevich group conclusion remain outside the formalization.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan). For simultaneous twists, keep the [two projects](papers/universal-cassels-relations/README.md#reproduction) side by side. For prime gaps, follow the [complete instructions](papers/prime-gaps-07998/README.md#reproduction). For Cassels moments, follow the [project guide](papers/cassels-kernel-moments/README.md#reproduction). For BSD twins, run the following from the repository root. The initial build needs network access to download dependencies.

```sh
cd papers/visibility-bsd-twins
lake exe cache get
lake build
lake env lean Audit.lean
```

For citations, use a link pinned to a commit so that the source and declaration references stay together. The guide for each paper records the scope of the checks and the use of AI tools.
