# Four-Selmer groups of prescribed order in sparse families of quadratic twists

Lean 4 companion to the paper by Meng Tong. [AllResults.lean](verification/AllResults.lean) imports the proofs and queries the axioms of 19 declarations. The [expected output](verification/entrypoints.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. These queries inspect dependencies. Read each theorem's hypotheses separately.

## What the proofs cover

All names below are in the namespace `FourSelmer`.

| Paper | Where to start |
| --- | --- |
| Theorems 1.1 and 2.1 | [PrimeSample.intro_theorem](gaussian/NZExplicit.lean), [Pick.general_law](cups/ZZLaw.lean) and [the prime samples](conclusion/NHResults.lean) |
| Section 4 | [Split.actual_entries](cups/ZZEntries.lean), [reciprocity](reciprocity/RCSide.lean) and [Place.short_any_point](reciprocity/RCRepresentative.lean) |
| Sections 5–7 | [Quadric estimates](quadric/QUniform.lean), [affine_clique_closed](direct/FinalClique.lean) and [the replacement estimate](cups/ZZGeneral.lean) |
| Sections 8–9 | [Pick.mixed_rank_and_replacement](interval-rank/RZResults.lean), [large two-primary part](gaussian/OGFull.lean) and [Pick.all_distributions](gaussian/OZResults.lean) |
| Section 10 | [Completions.single_level](reflection/PYResults.lean) and its [distribution hypothesis](reflection/PYUniform.lean) |

The sparse-family results retain the local hypotheses of the paper, including (L) where required. The arithmetic matrix uses the cohomological cup-product pairing. Lean proves that its radical is the image from four-Selmer. Comparison with an independently defined classical pairing on the Tate–Shafarevich group is outside this development. In Lemma 4.3 the branch is fixed. The short point is chosen before the arbitrary rational norm point and the target prime. Only the short denominator has to be prime to that target.

Section 10 assumes an explicit specialization of Alexander Smith, *The distribution of ℓ∞-Selmer groups in degree ℓ twist families II*, [Theorem 2.14](https://arxiv.org/abs/2207.05143v2). Identifying the arithmetic data with Smith's framework is a paper argument. Lean derives the parity weights by signed reflection. The sparse-family law does not use the distribution hypothesis.

## License

The original code in this companion is licensed under the [Apache License, Version 2.0](../../LICENSE). The [finite matrix port](kernel-law/SOURCES.md) retains its [upstream license](kernel-law/LICENSE) and notices. The code license does not cover the paper.

## Upstream developments

We thank the developers of the following projects. All eight pinned checkouts carry the Apache License 2.0. Links in the first column identify the exact revisions. Credits follow the projects' citation metadata, copyright notices or project names.

| Source | Credit and use |
| --- | --- |
| [DINGCHUAN-ZHENG/QuadraticLargeSieve `cc16b92e`](https://github.com/DINGCHUAN-ZHENG/QuadraticLargeSieve/tree/cc16b92e3897755302bae13d814eb98c7351fdcf) | DINGCHUAN-ZHENG, Heath-Brown’s quadratic large sieve |
| [charliedorsey/weil-bounds-toolkit `7adcd236`](https://github.com/charliedorsey/weil-bounds-toolkit/tree/7adcd23667b063ae54cc0e8707c89ce259e8fd31) | Charlie Dorsey, *Weil Bounds Toolkit* v0.1.0, prime Kloosterman bound |
| [kimihiro64/bombieri-vinogradov `7a174830`](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac) | Jonas Whidden, *Bombieri-Vinogradov in Lean*, weighted distribution estimate |
| [kimihiro64/PrimeNumberTheoremAnd `0f15a38c`](https://github.com/kimihiro64/PrimeNumberTheoremAnd/tree/0f15a38c619298b5cd786d39a84dd4bb8997324c) | Fork of [Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), organized by Alex Kontorovich and Terence Tao. Analytic dependencies of the distribution estimate |
| [kimihiro64/Robin1984 `bfa72aec`](https://github.com/kimihiro64/Robin1984/tree/bfa72aec0c25c8ee29cefe4449d778ff30412bee) | Jonas Whidden, *Robin1984*, auxiliary dependencies of the analytic development |
| [hanwenzhu/LeanArchitect `d9013cc0`](https://github.com/hanwenzhu/LeanArchitect/tree/d9013cc08bd2b5483e837368dfa4cc7ead92a5c2) | LeanArchitect contributors, blueprint infrastructure imported by the analytic sources |
| [TauCetiProject/TauCeti `d91980bd`](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | The Tau Ceti contributors, descent, Selmer groups and Tate–Shafarevich groups |
| [leanprover-community/mathlib4 `fc4f59e5`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | The mathlib Community, [The Lean Mathematical Library](https://doi.org/10.1145/3372885.3373824), CPP 2020 |

The [finite matrix port](kernel-law/SOURCES.md) credits a separate Tau Ceti revision. [fetch.sh](fetch.sh) also retrieves a [legacy mathlib tactic](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Tactic/LinearCombinationPrime.lean). The [preparation scripts](verification/prepare.py) reorganize imports and adapt upstream proofs to Lean 4.36.0. In particular, [bridge.py](bridge.py) turns the weighted estimate used in an intermediate conversion into an explicit argument of `fromWeighted`. The [rejected-pair bound](direct/FinalClique.lean) supplies the upstream weighted theorem directly. We take responsibility for our adaptations.

## Reproduction

Use a full Git checkout of this repository at the cited commit on Linux with elan, Git, curl, Bash, GNU coreutils and Python 3.11 or newer. Keep the adjacent [simultaneous twists project](../universal-cassels-relations/README.md). From this directory run

```bash
bash check.sh
```

The script builds both adjacent libraries, downloads the [pinned sources](sources.tsv) and an older mathlib tactic with a fixed digest, and prepares the remaining Tau Ceti imports. It then compiles, replays and checks the proofs. Allow several hours and ample disk space for the dependencies and proof objects. The script prints a new scratch directory and keeps it for inspection. Set `TMPDIR` to choose its parent and `JOBS` to adjust the two default project compilers. Use `bash check.sh --prepared` if both adjacent libraries and mathlib are already built. Set `CHECKOUTS` to an absolute directory populated by [fetch.sh](fetch.sh) to reuse those source checkouts.

* Lean 4.36.0, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Tau Ceti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` are pinned. [base.py](verification/base.py) also checks the Git trees of the adjacent sources. See [port credits](kernel-law/SOURCES.md) for the finite matrix calculation.
* [modules.tsv](verification/modules.tsv) fixes the names and SHA-256 digests of 1,002 project modules and 136 modules generated by [prepare.py](verification/prepare.py). The latter have paths starting with `@/`. The replay covers these 1,138 modules and uses the compiled base libraries.
* Check the last lines of `build/replay.txt` and `build/axioms.txt` for `complete 1138` and `checked 1138`. [Axioms.lean](verification/Axioms.lean) follows the dependencies of local theorems through imported declarations. [Routes.lean](verification/Routes.lean) traces the local dependencies of [17 selected declarations](verification/targets.txt) into `build/routes.txt`.

AI systems assisted with the mathematics, implementation and review. The recorded outputs are author-side checks. An independent reading of earlier theorem statements did not include rebuilding the project.
