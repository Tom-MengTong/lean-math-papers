import ZYCell
import ZYFactor

/-! Read the binary test at a rational root, with the exact convention
for rational embeddings and the scalar cocycle specified. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine TauCeti ContCohomology CasselsRelations.Arith
open Polynomial
namespace FourSelmer.Bridge
open Delta Mixed
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {e : ℚ}
    {f : ℚ[X]} {u : W.toAffine.Aˣ} {a : ℚˣ}
local notation "C" => SeparableClosure ℚ
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "idC" => AlgHom.id ℚ C
local notation "W₀" => W⁄ℚ
set_option maxHeartbeats 1100000

omit [W.IsElliptic] in
theorem same_axis (h : W.toAffine.Nonsingular e 0) (k : W.toAffine.polynomialY.evalEval e 0 = 0)
    (p : (W₀).toAffine.Nonsingular e 0) (q : (W₀).toAffine.polynomialY.evalEval e 0 = 0) :
    W.torsionCoeffBaseChange idC 2 (W.twoTorsionCoeff h k) = (W₀).twoTorsionCoeff p q := by
  apply Subtype.ext
  erw [coe_torsionCoeffBaseChange,coe_twoTorsionCoeff]

theorem same_test (h : W.toAffine.Nonsingular e 0) (k : W.toAffine.polynomialY.evalEval e 0 = 0)
    (p : (W₀).toAffine.Nonsingular e 0) (q : (W₀).toAffine.polynomialY.evalEval e 0 = 0)
    (x : Z1 G (W.TorsionCoeff 2)) (g : G) :
    test ((W₀).twoTorsionCoeff_ne_zero p q) ((localRep idC x).val g) =
    test (W.twoTorsionCoeff_ne_zero h k) (x.val g) := by
  have j : absoluteGaloisGroupMap idC g = g := by
    apply AlgEquiv.ext
    intro y
    exact absoluteGaloisGroupMap_commutes idC g y
  rw [test_eval,test_eval,←same_axis h k p q]
  change lineChip _ (W.torsionCoeffBaseChange idC 2 (x.val (absoluteGaloisGroupMap idC g))) = _
  rw [j]
  exact chip_inj (atTwo idC W).toAddMonoidHom (atTwo idC W).injective _ _

variable [W.toAffine.IsCharNeTwoNF]
theorem root_test (h : W.toAffine.Nonsingular e 0)
    (k : W.toAffine.polynomialY.evalEval e 0 = 0)
    (x : Z1 G (W.TorsionCoeff 2))
    (b : (u:W.toAffine.M) = TwoDescent.cohomologicalMap W (two_unit ℚ)
      (Multiplicative.ofAdd (H1pi _ _ x)))
    (w : (u:W.toAffine.A) = AdjoinRoot.mk W.toAffine.f f) (l : f.eval e = a)
    (g : G) : Sees (K:=ℚ) g (algebraMap ℚ C a) (test (W.twoTorsionCoeff_ne_zero h k) (x.val g)) := by
  have p : (W₀).toAffine.Nonsingular e 0 := by
    have j := (W.toAffine.map_nonsingular (algebraMap ℚ ℚ).injective e 0).mpr h
    rw [map_zero,Algebra.algebraMap_self,RingHom.id_apply] at j
    exact j
  have q := (W₀).toAffine.evalEval_polynomialY_zero_eq_zero_of_isCharNeTwoNF e
  have m := evaluate_at h p q _ b w l
  rw [←local_class] at m
  rw [←same_test h k p q]
  exact character_test p q _ m g

#print axioms same_axis
#print axioms same_test
#print axioms root_test
end FourSelmer.Bridge
