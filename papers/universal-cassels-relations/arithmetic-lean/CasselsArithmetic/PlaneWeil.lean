module

public import CasselsArithmetic.MarkedFormula

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
variable {K : Type} [Field K] [CharZero K] {X Y : WeierstrassCurve K}
  [X.IsElliptic] [Y.IsElliptic]
  (f : X.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] Y.TorsionCoeff 2)
  (hf : Function.Injective f)
include hf

theorem weil (x y : X.TorsionCoeff 2) :
    Y.torsionCoeffWeilPairing 2 (two_unit K) (f x) (f y) =
      X.torsionCoeffWeilPairing 2 (two_unit K) x y := by
  by_cases h : x = 0
  · simp [h]
  by_cases k : y = 0
  · simp [k]
  by_cases e : x = y
  · subst y
    rw [torsionCoeffWeilPairing_self,torsionCoeffWeilPairing_self]
  rw [X.torsionCoeffWeilPairing_two_eq_mu2NegOne _ h k e,
    Y.torsionCoeffWeilPairing_two_eq_mu2NegOne _ (fun u => h (hf (u.trans (map_zero f).symm)))
      (fun u => k (hf (u.trans (map_zero f).symm))) (fun he => e (hf he))]

/-- An injective Galois map of two-torsion planes preserves the Brauer cup. -/
theorem brauer (x y : H1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)) :
    Y.torsionWeilBrauerPairing 2 (two_unit K)
      (explicitCoeff1 _ _ f continuous_of_discreteTopology x)
      (explicitCoeff1 _ _ f continuous_of_discreteTopology y) =
      X.torsionWeilBrauerPairing 2 (two_unit K) x y := by
  rw [torsionWeilBrauerPairing_apply,torsionWeilBrauerPairing_apply,
    torsionH1WeilPairing_eq_explicitCup11,torsionH1WeilPairing_eq_explicitCup11]
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    induction y using QuotientAddGroup.induction_on with
    | _ b =>
      rw [explicitCoeff1_mk,explicitCoeff1_mk,explicitCup11_mk,explicitCup11_mk]
      congr 2
      apply congrArg (fun z : Z2 (AbsoluteGaloisGroup K) (KummerCoeff K 2) =>
        (z : H2 (AbsoluteGaloisGroup K) (KummerCoeff K 2)))
      apply Subtype.ext
      funext q
      change Y.torsionCoeffWeilPairing 2 _ _ _ = X.torsionCoeffWeilPairing 2 _ _ _
      erw [cocyclesMap1_apply,cocyclesMap1_apply,← map_smul f]
      exact weil f hf _ _

end Plane
end
end CasselsRelations.Arith
