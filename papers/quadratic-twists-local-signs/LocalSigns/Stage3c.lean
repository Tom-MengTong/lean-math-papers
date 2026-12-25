import LocalSigns.NodeCLT
import LocalSigns.Prop51
import LocalSigns.Prop53

/-!
# Round 3c of stage 3, assembled

The four targets of `Interfaces3c.lean`, without hypotheses: `proposition_5_1` of `Prop51.lean`
assumed `NodeCLT` (proved in `NodeCLT.lean`), and `proposition_5_3` of `Prop53.lean` assumed
`Proposition_5_1`. With this, Propositions 5.1 and 5.3 of the manuscript hold, in the forms of
`Interfaces3c.lean`.
-/

namespace LocalSigns

/-- **Proposition 5.1** (functional form), without hypotheses. -/
theorem proposition_5_1_holds : Proposition_5_1 :=
  proposition_5_1 nodeCLT

/-- **Proposition 5.3**, without hypotheses. -/
theorem proposition_5_3_holds : Proposition_5_3 :=
  proposition_5_3 proposition_5_1_holds

/-- All four round-3c interfaces hold. -/
theorem round3c : NodeCLT ∧ LimitObjectExists ∧ Proposition_5_1 ∧ Proposition_5_3 :=
  ⟨nodeCLT, limitObjectExists, proposition_5_1_holds, proposition_5_3_holds⟩

end LocalSigns
