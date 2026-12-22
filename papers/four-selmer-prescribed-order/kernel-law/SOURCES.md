# Upstream code and modifications

[The Tau Ceti contributors, TauCeti](https://github.com/TauCetiProject/TauCeti/tree/158368fae077f8a205ba5e719301c313f12b12de/TauCeti), revision
`158368fae077f8a205ba5e719301c313f12b12de`, Lean 4.38.0-rc2.
The three derived files retain their copyright and the [Apache 2.0 license](LICENSE).
All paths in this table are relative to the upstream `TauCeti/` directory.

| Local file | Source paths |
| --- | --- |
| Border.lean | LinearAlgebra/Matrix/Symmetric/BorderRank.lean, LinearAlgebra/Dual/Lemmas.lean, LinearAlgebra/Matrix/Range.lean, LinearAlgebra/Matrix/Rank.lean |
| RankCount.lean | LinearAlgebra/Matrix/Symmetric/RankCount.lean, LinearAlgebra/Matrix/Symmetric.lean, Algebra/BigOperators/Finset/Range.lean |
| KernelLaw.lean | LinearAlgebra/Matrix/Symmetric/NullityLaw.lean |

The port targets mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on Lean 4.36.0.
We use ordinary modules, collect mathlib imports at the first point of use, and copy only
the prerequisite lemmas needed for this proof. They include the rank and kernel dimension
lemmas, a dual hyperplane lemma, the two range criteria, the symmetric border equivalence,
the symmetric cardinality and a finite range identity. We use the definition of rank for
the range dimension and restrict the rank reindexing lemma to finite index types over a
commutative semiring for the older API. No prebuilt 4.38 objects are loaded. The port
should not be imported alongside a second copy of the same declarations.

MacWilliams's symmetric enumeration and the symmetric probability formula belong to the
upstream development. The local contribution in Flip, Parity, AltLaw and PaperKernel
is the formal reduction to it and the normalization used in this paper. We claim no
priority for a new matrix counting formula. See the upstream references in RankCount.

For the combined build the local copy of the dual hyperplane lemma is named
`Module.Dual.finrank_ker_inf_add_one_backport`. The older upstream
`TauCeti.LinearAlgebra.Dual.Lemmas` is imported transitively by the elliptic
curve code and retains the original name. This change keeps the matrix port
usable on its own, and avoids a duplicate declaration when joining the two.
