import ZSAxes
import FamilyModel
import CasselsArithmetic.LiftFourExact

/-! The two axes and the cohomological pairing on the actual split family.
Both signs of the affine sample are included by allowing arbitrary P and M. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourSelmer.Split
open Family Delta
variable {K : Type} [Field K] [DecidableEq K] {d P M : K} [(curve d P M).IsElliptic]
local notation "W" => curve d P M

omit [DecidableEq K] in
theorem root_nonsing {x : K} (h : x = 0 ∨ x = -(2*d*P) ∨ x = 2*d*M) :
    (W).toAffine.Nonsingular x 0 := by
  rw [← (W).toAffine.equation_iff_nonsingular,(W).toAffine.equation_iff,cubic]
  rcases h with rfl|rfl|rfl <;> ring

omit [DecidableEq K] [(curve d P M).IsElliptic] in
theorem root_dy (x : K) : (W).toAffine.polynomialY.evalEval x 0 = 0 := by
  simp [evalEval_polynomialY,curve]

def axis {x : K} (h : x = 0 ∨ x = -(2*d*P) ∨ x = 2*d*M) : (W).TorsionCoeff 2 :=
  (W).twoTorsionCoeff (root_nonsing h) (root_dy x)

theorem axis_nz {x : K} (h : x = 0 ∨ x = -(2*d*P) ∨ x = 2*d*M) :
    axis h ≠ 0 := twoTorsionCoeff_ne_zero _ _ _

theorem axis_fixed {x : K} (h : x = 0 ∨ x = -(2*d*P) ∨ x = 2*d*M)
    (s : AbsoluteGaloisGroup K) : s • axis h = axis h :=
  smul_baseTorsionCoeff _ _ _

theorem axes_ne {x y : K} (h : x = 0 ∨ x = -(2*d*P) ∨ x = 2*d*M)
    (j : y = 0 ∨ y = -(2*d*P) ∨ y = 2*d*M) (n : x ≠ y) : axis h ≠ axis j := by
  intro e
  have i := congrArg Subtype.val e
  rw [axis,axis,coe_twoTorsionCoeff,coe_twoTorsionCoeff] at i
  exact n (Point.some.inj ((W).basePointCoeff_injective i)).1

section Rational
variable {d P M : ℚ} [(curve d P M).IsElliptic]
def splitBasis (h : 2*d*P ≠ 0) : Basis (curve d P M) where
  p := axis (d:=d) (P:=P) (M:=M) (x:=0) (.inl rfl)
  q := axis (d:=d) (P:=P) (M:=M) (x:=-(2*d*P)) (.inr (.inl rfl))
  hp := axis_nz _
  hq := axis_nz _
  neq := axes_ne _ _ (Ne.symm (neg_ne_zero.mpr h))
  fp := axis_fixed _
  fq := axis_fixed _

variable (h : 2*d*P ≠ 0) (τ : Places)

abbrev cochainPair (h : 2*d*P ≠ 0) (M : ℚ) [(curve d P M).IsElliptic] (τ : Places) :=
  Absolute.pairing ((splitBasis (M:=M) h).complete τ)

theorem alternating (s : (curve d P M).selmerGroup (L:=Loc) τ 2) :
    cochainPair h M τ s s = 0 := Absolute.alternating _ rfl rfl s

theorem rational (s t : (curve d P M).selmerGroup (L:=Loc) τ 2)
    (i : s.val ∈ ((curve d P M).kummerMap 2 (two_unit ℚ)).range) :
    cochainPair h M τ s t = 0 := Absolute.points _ s t i

theorem lifted :
    (LiftFour.project (curve d P M) τ).range ≤ (cochainPair h M τ).ker :=
  LiftFour.inclusion _

theorem kernel (a : LiftFour.Exact (curve d P M) τ) :
    (cochainPair h M τ).ker = (LiftFour.project (curve d P M) τ).range :=
  LiftFour.equality _ a

#print axioms alternating
#print axioms rational
#print axioms lifted
#print axioms kernel
end Rational
end FourSelmer.Split
