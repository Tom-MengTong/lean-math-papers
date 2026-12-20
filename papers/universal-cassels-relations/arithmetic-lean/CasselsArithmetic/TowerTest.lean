module

public import CasselsArithmetic.QuadraticRes

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [DecidableEq L] (ι : SeparableClosure K →ₐ[K] SeparableClosure L)

variable {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
  {x y : L} (p : (W⁄L).toAffine.Nonsingular x 0) (e : (W⁄L).toAffine.polynomialY.evalEval x 0 = 0)
  (q : (V⁄L).toAffine.Nonsingular y 0) (d : (V⁄L).toAffine.polynomialY.evalEval y 0 = 0)

abbrev extensionTest (p : (W⁄L).toAffine.Nonsingular x 0)
    (e : (W⁄L).toAffine.polynomialY.evalEval x 0 = 0) :=
  (tests ((W⁄L).twoTorsionCharacter p e (two_unit L))).comp (W.torsionRes ι 2)

omit [CharZero K] in
theorem tower_char {t : W.TorsionCoeff 2}
    (a : W.torsionCoeffBaseChange ι 2 t = (W⁄L).twoTorsionCoeff p e) (v : W.TorsionCoeff 2) :
    (W⁄L).twoTorsionCharacter p e (two_unit L) (W.torsionCoeffBaseChange ι 2 v) = 0 ↔
    v = 0 ∨ v = t := by
  have i : Function.Injective (W.torsionCoeffBaseChange ι 2) := by
    intro c d eq
    rw [← sub_eq_zero] at eq ⊢
    rw [← map_sub] at eq
    apply Subtype.ext
    apply (base_zero (W := W) ι _).mp
    rw [← W.coe_torsionCoeffBaseChange ι 2 (c-d),eq,ZeroMemClass.coe_zero]
  rw [test_kernel,← a,← map_zero (W.torsionCoeffBaseChange ι 2),i.eq_iff,i.eq_iff]

omit [CharZero K] in
theorem tower_test (f : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] V.TorsionCoeff 2)
    (j : Function.Injective f) (t : W.TorsionCoeff 2)
    (a : W.torsionCoeffBaseChange ι 2 t = (W⁄L).twoTorsionCoeff p e)
    (b : V.torsionCoeffBaseChange ι 2 (f t) = (V⁄L).twoTorsionCoeff q d)
    (z : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)) :
    extensionTest ι q d (explicitCoeff1 _ _ f continuous_of_discreteTopology z) =
      extensionTest ι p e z := by
  have eq (v : W.TorsionCoeff 2) :
      (V⁄L).twoTorsionCharacter q d (two_unit L) (V.torsionCoeffBaseChange ι 2 (f v)) =
      (W⁄L).twoTorsionCharacter p e (two_unit L) (W.torsionCoeffBaseChange ι 2 v) := by
    apply two_ext (natCard_kummerCoeff (two_unit L))
    rw [tower_char ι q d b,tower_char ι p e a,← map_zero f,j.eq_iff,j.eq_iff]
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [extensionTest,AddMonoidHom.comp_apply,tests,torsionRes_eq_explicitMap1,
      explicitCoeff1_mk,explicitMap1_mk]
    apply congrArg (fun y : Z1 (AbsoluteGaloisGroup L) (KummerCoeff L 2) =>
      (y : H1 (AbsoluteGaloisGroup L) (KummerCoeff L 2)))
    apply Subtype.ext
    funext σ
    erw [cocyclesMap1_apply,cocyclesMap1_apply,cocyclesMap1_apply,
      cocyclesMap1_apply,cocyclesMap1_apply]
    exact eq _
end
end CasselsRelations.Arith
