# Lean companion to *Three-torsion in the Tate–Shafarevich groups of quadratic twists of BSD twins*

Hexagon submission `hexagon:2612.01664` · [Lean sources cited in the manuscript](https://github.com/Tom-MengTong/lean-math-papers/tree/94f7a47d54f984d23cf739fd128129158dd7c061/papers/visibility-bsd-twins)

Start with [the entry file](VisibilityTwins.lean) and [the input definition](VisibilityTwins/Primes.lean). The project uses the mathlib groups of points on Weierstrass curves, with `Twin` for E′ and `Aux` for F. All declarations below are in the namespace `VisibilityTwins`.

`per_parameter` takes signed integers U and V in the two specified progressions, UV positive, and a natural number q equal to the given norm. It assumes primality of |U|, |V| and q. From these hypotheses alone it proves that D is positive and squarefree, that each twin has **exactly two rational points**, and that the auxiliary twist has a rational point of infinite order and a nonzero class modulo 3. The last two assertions need not use the same point. `Example.arithmetic` is a closed instance. The hypotheses of `per_parameter` do not include rank, finiteness, Selmer group sizes or a prime-values theorem.

## Reproduce

Use Lean 4.36.0 with the supplied toolchain and manifest. The mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With elan available, run these commands in this directory. The first command retrieves the matching mathlib cache and needs network access on a new installation.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the main conclusions and hypotheses and requests the transitive axiom sets of 47 declarations. The only basic axioms in the checked lists are `propext`, `Classical.choice` and `Quot.sound`, or a subset. Source inspection finds no placeholder proofs, user axioms or `native_decide`. For a slower check, `lake env leanchecker --fresh VisibilityTwins` replays the dependency closure from a fresh environment using Lean's own kernel. This is a separate check from elaboration. The theorem statements and their mathematical interpretation still require review.

## From paper markers to source

The bracketed numbers in the PDF link to its final page. The table gives relative links to declaration lines, also usable in a private checkout. A line is a convenience locator. The names in the files are authoritative.

| Marker | Mathematical content | Lean declarations |
|---|---|---|
| Start | Exact hypotheses and output | [`Consequences`](VisibilityTwins.lean#L18), [`per_parameter`](VisibilityTwins.lean#L33), [`Input.consequences`](VisibilityTwins.lean#L24) |
| 1 | Displayed models, norm and residues (1), (3)–(6) | [`model_discs`](VisibilityTwins/Curves.lean#L42), [`j_identities`](VisibilityTwins/Curves.lean#L49), [`complete_square`](VisibilityTwins/Primes.lean#L17), [`Input.q_residues`](VisibilityTwins/Primes.lean#L67), [`Input.D_residues`](VisibilityTwins/Primes.lean#L80), [`Input.inert_u`](VisibilityTwins/Primes.lean#L125), [`Input.inert_v`](VisibilityTwins/Primes.lean#L130), [`Input.at257`](VisibilityTwins/Primes.lean#L135), [`Input.UV_square`](VisibilityTwins/Primes.lean#L144) |
| 2 | Both split places (7), including the UV factor | [`Periods.gamma_nonsquare`](VisibilityTwins/Periods.lean#L111), [`Input.split_obstruction`](VisibilityTwins/Primes.lean#L193) |
| 3 | Quartic test, all local x-classes for E′ and E (9) | [`Kummer.cover_iff`](VisibilityTwins/Kummer.lean#L29), [`Input.local_images_iff`](VisibilityTwins/Kummer.lean#L107), [`Input.descent_iff`](VisibilityTwins/Descent.lean#L208), [`Input.dual_split_obstruction`](VisibilityTwins/DualDescent.lean#L126), [`Input.dual_images_iff`](VisibilityTwins/DualDescent.lean#L182) |
| 4 | Both groups of rational points are finite of order two | [`Halving.double_halves`](VisibilityTwins/Halving.lean#L112), [`torsion_by_growth`](VisibilityTwins/Rank.lean#L16), [`Input.rational_points_finite`](VisibilityTwins/Rank.lean#L84), [`Input.rational_card`](VisibilityTwins/RationalPoints.lean#L110) |
| 5 | Division polynomial, additive bijection (11) and equivariance | [`triple_some`](VisibilityTwins/Tripling.lean#L28), [`Hessian.threeEquiv`](VisibilityTwins/Transfer.lean#L136), [`Hessian.equivariant`](VisibilityTwins/Galois.lean#L54) |
| 6 | Mod 7 tests and exclusion of a stable nonzero point up to sign | [`Lines.tests`](VisibilityTwins/Lines.lean#L22), [`Lines.no_line`](VisibilityTwins/Lines.lean#L74) |
| 7 | The auxiliary point (12), infinite order and nontrivial quotient mod 3 | [`Input.coordinates`](VisibilityTwins/Witness.lean#L22), [`Input.witness_infinite`](VisibilityTwins/Witness.lean#L52), [`Input.aux_not_three_divisible`](VisibilityTwins/Comparison.lean#L17) |
| 8 | No local 3-torsion at 3 on E and F | [`Input.no_three_torsion`](VisibilityTwins/AtThree.lean#L104), [`Input.aux_no_three_torsion`](VisibilityTwins/Galois.lean#L65) |
| 9 | Dimension inequality (13) and conditional transfer | [`Comparison.bound`](VisibilityTwins/Comparison.lean#L54), [`Comparison.transfer`](VisibilityTwins/Comparison.lean#L82) |
| 10 | Allowed pairs modulo every prime (15) | [`Densities.count`](VisibilityTwins/Densities.lean#L121), [`Densities.count_bad`](VisibilityTwins/Densities.lean#L132) |
| 11 | Finite weighted square and signed error matrix (19) | [`Sieve.main_term`](VisibilityTwins/Sieve.lean#L39), [`Sieve.upper`](VisibilityTwins/Sieve.lean#L59) |
| 12 | No collisions and size of D in the transfer to (2) | [`Input.ofPrimePair`](VisibilityTwins/Parameters.lean#L29), [`Input.parameter_bound`](VisibilityTwins/Parameters.lean#L42), [`Input.D_injective`](VisibilityTwins/Parameters.lean#L55), [`Input.count`](VisibilityTwins/Parameters.lean#L87) |
| 13 | Support and step inequalities in Appendix A | [`Energy.triple`](VisibilityTwins/Energy.lean#L18), [`Energy.step_energy`](VisibilityTwins/Energy.lean#L47) |
| 14 | Example with Lucas certificates | [`Example.example_descent`](VisibilityTwins/Example.lean#L44), [`Example.arithmetic`](VisibilityTwins.lean#L39) |

## Reading boundaries

- **Descent.** `Kummer.value` is 1 at infinity, b at (0,0) and x elsewhere on C(a,b). For each squarefree integer d the two local image theorems quantify over the reals and every p-adic field. Both select exactly 1 and 65. The conversion to isogeny Selmer groups uses classical descent outside Lean. The formal dual calculation avoids the isogeny ratio formula.
- **Rational points.** Halving and Northcott finiteness with the approximate parallelogram law give finiteness. Growth of the translated 2-adic coordinate under doubling excludes further points. The paper gives a shorter good reduction argument for the last step.
- **Three-torsion.** The map acts on the actual kernels of multiplication by three, including the origin. It is an additive equivalence for any nonzero twist over a characteristic-zero field and commutes with field automorphisms fixing the twist. The standard interpretation of a rational cyclic isogeny as a stable line remains external.
- **Comparison.** `Comparison.cut` is the intersection of a common subspace with a local preimage. `Comparison.transfer` explicitly assumes finite dimensions, a bound on the auxiliary local condition, even dimensions of the two cuts, Kummer maps with the displayed exactness properties, and a dual composite. Neither the groups in cohomology nor these arithmetic hypotheses are constructed from scratch. In particular the proof does not verify the global root numbers or the parity theorem.
- **Counting.** The residue count is in the original progression variables. The quadratic identity takes the equations for the weights as hypotheses. The analytic appendix uses the Gowers estimates, sieve and prime ideal theorem on paper. No assertion of infinitude or lower bound of a given order of growth is machine checked.
- **Scope.** The machine-checked part does not establish all the BSD data, construct the Tate–Shafarevich groups or prove the whole theorem. The Lean sources were prepared with OpenAI Codex.
