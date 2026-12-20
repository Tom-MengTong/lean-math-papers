module

public import CasselsArithmetic.CommonSelmer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

theorem originX (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] :
    (Xcurve r D).toAffine.Nonsingular 0 0 := by
  apply equation_iff_nonsingular.mp
  rw [equation_iff];simp [Xcurve,model]

theorem originY (r : Row) (D : ℕ) :
    (Xcurve r D).toAffine.polynomialY.evalEval 0 0 = 0 := by
  rw [evalEval_polynomialY_zero];rfl

abbrev markedTest (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] :=
  (Xcurve r D).twoTorsionCharacter (originX r D) (originY r D) (two_unit ℚ)

/-- Intrinsic global square classes that are projections of actual two-Selmer classes. -/
def liftSpace (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] (τ : Places) : AddSubgroup (ScalarH ℚ) :=
  ((tests (markedTest r D)).comp ((Xcurve r D).selmerGroup (L := Loc) τ 2).subtype).range

theorem origin_into (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] :
    intoFour _ ((Xcurve r D).twoTorsionCoeff (originX r D) (originY r D)) =
      marked4 (-2*coeffA r D) (coeffT r D) := by
  apply Subtype.ext
  change ((Xcurve r D).twoTorsionCoeff _ _).val = _
  rw [coe_twoTorsionCoeff,basePointCoeff_some]
  apply congrArg (Xcurve r D).pointCoeffEquiv
  erw [Point.some.injEq,map_zero]
  exact ⟨rfl,rfl⟩

variable {r s : Row} {D : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {f : Site n I → ℕ}
  (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
  (a : Aligned o L f D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s)


theorem common_test (x : H1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)) :
    tests (markedTest s D) (explicitCoeff1 _ _ (matchTwo h k hg) continuous_of_discreteTopology x) =
      tests (markedTest r D) x := by
  refine carry_test _ _ _ _ _ (matchTwo_bijective h k hg).injective ?_ x
  apply intoFour_inj
  change intoFour _ (restrictTwo (matchFour h k hg) ((Xcurve r D).twoTorsionCoeff
    (originX r D) (originY r D))) = _
  rw [restriction,origin_into,origin_into,matchMarked]

include h k hg a c b v w in
theorem common_lift_space (τ : Places) : liftSpace r D τ = liftSpace s D τ := by
  let e := ordinaryIso h k hg a c b v w τ
  have test (x : (Xcurve r D).selmerGroup (L := Loc) τ 2) :
      tests (markedTest s D) (e x).val = tests (markedTest r D) x.val :=
    common_test h k hg x.val
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e x,test x⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective z
    exact ⟨x,(test x).symm⟩

end
end CasselsRelations.Arith
