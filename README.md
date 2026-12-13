# Lean proofs for mathematics papers

This repository collects the Lean 4 companions to papers by Meng Tong and collaborators. Each paper has its own Lake project, pinned Lean toolchain and dependency manifest. Its guide matches the statements in the paper to the declarations that check them.

## Papers

### Three-torsion in the Tate–Shafarevich groups of quadratic twists of BSD twins

Hexagon submission `hexagon:2612.01664` · [Lean sources cited in the manuscript](https://github.com/Tom-MengTong/lean-math-papers/tree/94f7a47d54f984d23cf739fd128129158dd7c061/papers/visibility-bsd-twins)

[Proof guide](papers/visibility-bsd-twins/README.md) · [Main theorem](papers/visibility-bsd-twins/VisibilityTwins.lean#L33) · [Axiom audit](papers/visibility-bsd-twins/Audit.lean)

**Partial formalization.** For each admissible parameter, Lean proves that each of the two twists has exactly two rational points. It also checks the auxiliary curve witnesses, local descent tests, a three-torsion equivalence and selected finite counting arguments. The Selmer comparison takes explicit arithmetic hypotheses. The analytic estimates and the full Tate–Shafarevich group conclusion remain outside the formalization.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and run the following from the repository root. The initial build needs network access to download dependencies.

```sh
cd papers/visibility-bsd-twins
lake exe cache get
lake build
lake env lean Audit.lean
```

For citations, use a link pinned to a commit so that the source and declaration references stay together. The guide for each paper records the scope of the checks and the use of AI tools.
