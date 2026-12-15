# Bounded moments of Cassels pairing kernels in a prime-parameter family of elliptic curves

This Lean 4 companion proves the finite linear algebra and signed recursion used in Section 4, as well as selected identities from Sections 1, 2 and 6. The average over primes in Theorem 1.1 remains a paper proof.

## Reproduction

Install [elan](https://github.com/leanprover/elan) and run from the repository root.

```sh
cd papers/cassels-kernel-moments
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain is Lean 4.36.0. The manifest pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The first run downloads dependencies. [Audit.lean](Audit.lean) imports the [library](CasselsMoments.lean) and runs 31 axiom queries. The build used for this draft returned only subsets of `propext`, `Classical.choice` and `Quot.sound`. Review the hypotheses as well as the axiom output.

## Checking the recursion

All names below are in `CasselsMoments`. Let O be the old space in an enlarged space V and T the test space. The quantities Z, S and Z′ count the old radical, its kernel against T, and the enlarged radical. Put D = 2^(dim V − dim O) and u = 1/|T|.

| File | Statements and scope |
| --- | --- |
| [Block](CasselsMoments/Block.lean) | `block_dimensions` proves the dimension inequalities for any finite-dimensional alternating form over a field. `card_binary` converts binary dimensions to cardinalities. |
| [Signs](CasselsMoments/Signs.lean) | `radical_sum`, `tested_sum` and `decompose` give S = uZ + 1 − u + E by binary orthogonality. `signed_products` expands Z^n E with the same form in all factors and both distinguished vectors nonzero. |
| [Moment](CasselsMoments/Moment.lean) | `signed_secant` and `moment_step` use rational arithmetic for every integer order k = n + 1, including the case T = 0. |
| [Chain](CasselsMoments/Chain.lean) | `fromForm` constructs a `Step` from a binary alternating form and O, T. `Step.bound` applies the moment inequality to it. `pointwise` and `pointwise_nonnegative` iterate over linked sizes given an initial bound. `expansion` identifies the signed terms multiplied by the later multipliers. |

For example, `(fromForm B O T alt).bound n` gives the one-step inequality directly from an alternating form. The signed terms may be negative. Nonnegativity holds for the resulting majorant at each linked step.

## Additional checks and limits

[Local](CasselsMoments/Local.lean) verifies the cleared tangent identity, the Gram determinant and the numerator of the residue norm. `Local.finite_split` and `Local.finite_inert` give the power identities used to evaluate the two residue symbols. The local points, valuations, Hilbert symbols and ray class transport are established in the manuscript.

[Descent](CasselsMoments/Descent.lean) proves `Descent.cardinal_ratio` for finite groups given exactness, surjectivity and equality of the two kernel sizes. `Descent.isogeny_comparison` assumes the filtration identities and dimension bounds. The arithmetic identifications, the construction of the blocks, the character estimates, the sieve, the limiting distribution and the full moment theorem lie outside this library.

AI tools were used to develop the arguments, write the Lean proofs and prepare this guide.
