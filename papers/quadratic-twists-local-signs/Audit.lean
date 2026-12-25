import LocalSigns

/-! Prints the main proved results and their axioms; the statement layer is printed for
reading. Run with `lake env lean Audit.lean`. -/

open LocalSigns

-- Elimination of directions (abstract Proposition 6.1)
#check @ae_iInf_survive_eq_bot
#check @exists_measurable_selection
#check @exists_measurable_selection_of_hits
#print axioms ae_iInf_survive_eq_bot
#print axioms exists_measurable_selection

-- Sign-change counting
#check @natCast_le_signChanges_iff
#check @add_le_signChanges_union
#check @signChanges_comp_of_strictMonoOn
#check @signChanges_comp_of_strictAntiOn
#check @signChanges_mul_pos
#check @signChanges_const_mul
#check @signChanges_neg
#check @signChanges_le_signChanges_natCast
#check @natCast_le_signChanges_of_integrals
#check @ENat.iInf_le_natCast_iff
#print axioms natCast_le_signChanges_iff
#print axioms add_le_signChanges_union
#print axioms signChanges_comp_of_strictMonoOn
#print axioms signChanges_comp_of_strictAntiOn
#print axioms signChanges_mul_pos
#print axioms signChanges_const_mul
#print axioms signChanges_neg
#print axioms signChanges_le_signChanges_natCast
#print axioms natCast_le_signChanges_of_integrals
#print axioms ENat.iInf_le_natCast_iff

-- Regression: the kernels of §3.3 satisfy the kernel hypotheses of Theorem 2.1
#check @SharpSmooth.kernelHyp
#print axioms SharpSmooth.kernelHyp

-- Stage 1 (interfaces in `Interfaces.lean`): each proof is checked against its interface
example : Kronecker_primeDisc := kronecker_primeDisc
example : Lemma_4_1 := lemma_4_1
example : Lemma_4_2 := lemma_4_2
example : Proposition_4_3 := proposition_4_3
example : MellinContAnalytic := mellinContAnalytic
example : AdaptedBasis := adaptedBasis
example : NewformKernelsHyp := newformKernelsHyp
#check @SharpSmooth.hyp
#print axioms kronecker_primeDisc
#print axioms lemma_4_1
#print axioms lemma_4_2
#print axioms proposition_4_3
#print axioms mellinContAnalytic
#print axioms adaptedBasis
#print axioms newformKernelsHyp
#print axioms SharpSmooth.primeSum_holEquiv
#print axioms SharpSmooth.arithHyp
#print axioms SharpSmooth.hyp

-- Stage 2 (interfaces in `Interfaces2.lean`), assembled in `Stage2.lean`
#check @stage2
#print axioms stage2
#print axioms LaplaceFunction.not_lapPairRealAllLines

-- Stage 3, round 3a (interfaces in `Interfaces3.lean`), assembled in `Stage3a.lean`
#check @round3a
#print axioms round3a
#print axioms analyticVersion_of_isWhiteNoise
#print axioms CharSumCLT.tendsto_momDiff

-- Stage 3, round 3b (interfaces in `Interfaces3b.lean`), assembled in `Stage3b.lean`
#check @round3b
#print axioms round3b
#print axioms logRatio

-- Stage 3, round 3c (interfaces in `Interfaces3c.lean`), assembled in `Stage3c.lean`
#check @round3c
#print axioms round3c
#print axioms proposition_5_1_holds
#print axioms proposition_5_3_holds

-- Stage 4, round 4a (interfaces in `Interfaces4a.lean`), assembled in `Stage4a.lean`
#check @round4a
#print axioms round4a

-- Stage 4, round 4b (interfaces in `Interfaces4b.lean`), assembled in `Stage4b.lean`
#check @round4b
#print axioms round4b
#print axioms proposition_6_1_holds

-- Stage 5, intermediate blocks (interfaces in `Interfaces5a.lean`, `Interfaces5b.lean`);
-- `Main.lean` supplies the proof of `Theorem_2_1`
#check @feketeIdentity
#print axioms feketeIdentity
#check @charPeriodic
#print axioms charPeriodic
#check @oddRootsFromChanges
#print axioms oddRootsFromChanges
#check @sharpSmoothCoords
#print axioms sharpSmoothCoords
#check @theorem_1_2
#print axioms theorem_1_2

-- Stage 5 so far, assembled in `Stage5.lean`
#check @stage5_proved
#print axioms stage5_proved
#check @theorem_2_1_of_aux
#print axioms theorem_2_1_of_aux
#check @theorem_1_2_of_aux
#print axioms theorem_1_2_of_aux
#check @corollary_1_3_ii_iii_of_aux
#print axioms corollary_1_3_ii_iii_of_aux

-- The main theorems, assembled in `Main.lean`
#check @auxSignChanges_holds
#print axioms auxSignChanges_holds
#check @theorem_2_1_holds
#print axioms theorem_2_1_holds
#check @theorem_1_2_holds
#print axioms theorem_1_2_holds
#check @corollary_1_3_charSums_holds
#print axioms corollary_1_3_charSums_holds
#check @corollary_1_3_fekete_holds
#print axioms corollary_1_3_fekete_holds
#check @corollary_1_3_sharpIntegers_holds
#print axioms corollary_1_3_sharpIntegers_holds
#check @theorem_1_1_of_newformInputs
#print axioms theorem_1_1_of_newformInputs
#check @corollary_1_3_of_newformInputs
#print axioms corollary_1_3_of_newformInputs
example : Theorem_2_1 := theorem_2_1_holds
example : Theorem_1_2 := theorem_1_2_holds
example : Corollary_1_3_sharpIntegers := corollary_1_3_sharpIntegers_holds
example : NewformInputsAll → Theorem_1_1 := theorem_1_1_of_newformInputs
example : NewformInputsAll → Corollary_1_3 := corollary_1_3_of_newformInputs
#print NewformInputs

-- Theorem 1.1 under the literature inputs (rounds 5c, 5d), assembled in `Final.lean`
#check @newformLitToInputs
#print axioms newformLitToInputs
#check @heckeToLit
#print axioms heckeToLit
#check @dirichletPrimeSum_holds
#print axioms dirichletPrimeSum_holds
#check @theorem_1_1_of_newformInputsHecke
#print axioms theorem_1_1_of_newformInputsHecke
#check @corollary_1_3_of_newformInputsHecke
#print axioms corollary_1_3_of_newformInputsHecke
example : NewformInputsHeckeAll → Theorem_1_1 := theorem_1_1_of_newformInputsHecke
example : NewformInputsHeckeAll → Corollary_1_3 := corollary_1_3_of_newformInputsHecke
#print NewformInputsHecke
#print ArithData.HypLit
#print DirichletPrimeSum

-- Theorem 1.1 under the local factors (round 5e), `LocalHecke.lean`
#check @localToHecke
#print axioms localToHecke
#check @theorem_1_1_of_newformLocal
#print axioms theorem_1_1_of_newformLocal
#check @corollary_1_3_of_newformLocal
#print axioms corollary_1_3_of_newformLocal
example : NewformInputsLocalAll → Theorem_1_1 := theorem_1_1_of_newformLocal
example : NewformInputsLocalAll → Corollary_1_3 := corollary_1_3_of_newformLocal
#print NewformInputsLocal
#print localCoeff

-- Statement layer (definitions of propositions; nothing proved)
#print Theorem_1_1
#print Theorem_1_2
#print Corollary_1_3
#print Corollary_1_3_sharpIntegers
#print KernelData.Hyp
#print Theorem_2_1
#print Lemma_4_1
#print Lemma_4_2
#print Proposition_4_3
#print MellinContAnalytic
#print AdaptedBasis
#print NewformKernelsHyp
#print LapPairReal
#print IsWhiteNoise
#print AnalyticVersion
#print CharSumCLT
#print ArithCovariance
#print Lemma52
#print LogRatio
#print BilateralTransform
#print Proposition_5_1
#print Proposition_5_3
#print LaplaceFunction.LapPairRealAllLines
