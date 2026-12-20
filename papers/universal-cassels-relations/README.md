# Universal relations among Cassels–Tate pairings of simultaneous quadratic twists

Lean 4 companion to the paper by Meng Tong.

[Reproduction and theorem guide](VERIFICATION.md) · [Theorem 1.1](arithmetic-lean/CasselsArithmetic/ConclusionCriterion.lean) · [Theorem 1.2](arithmetic-lean/CasselsArithmetic/StatementSimultaneous.lean) · [Proposition 4.2](arithmetic-lean/CasselsArithmetic/StatementPrescription.lean) · [Corollary 4.3](arithmetic-lean/CasselsArithmetic/RanksRealize.lean)

The main theorems concern the marked first pairings in the family and congruence classes specified in the paper. Lean verifies the squareclass criteria, the simultaneous construction and the attainable ranks of each sum of forms. The examples with 42 and 76 curves have minimum pure dimensions 10 and 14.

The proofs use the finite-module cochain definition of Morgan and Smith. The identification with a separately constructed classical pairing on the Tate–Shafarevich group is cited from [Morgan and Smith, §6.1](https://arxiv.org/abs/2103.08530v3). That comparison and the numerical PARI/GP illustration are outside the Lean proofs.

## Reproduction

Keep both projects side by side. Install elan and run these commands from this directory. The first build downloads pinned dependencies and can take several hours.

```sh
(cd formalization && bash check.sh --replay)
(cd arithmetic-lean && bash check.sh --bulk)
(cd arithmetic-lean && lake env lean scripts/Statements.lean)
```

For a faster first build, omit the replay flags. For separate runs of the stock checker on each arithmetic module, use `bash check.sh --replay` in `arithmetic-lean`. The [guide](VERIFICATION.md) explains both modes. The file `current/examples.tex` contains only the two parameter tables used to check the transcription.

AI systems assisted extensively with the mathematics, Lean proofs, verification programs and writing.
