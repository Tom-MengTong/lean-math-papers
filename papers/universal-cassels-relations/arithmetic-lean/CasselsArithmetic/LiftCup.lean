module

public import CasselsArithmetic.MiddleKummer
public import CasselsArithmetic.FullTate

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)


/-- Global cup of two lifts. Its finite local readings will be the
sum of the two orders of the Tate test. -/
def liftCup (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2)
    (z w : rawMiddle ψ) : Br ℚ :=
  W.torsionWeilBrauerPairing ψ.degree (by rw [d];exact two_unit ℚ) z w

omit [V.IsElliptic] in
theorem liftCup_two (z w : rawMiddle ψ) : (2:ℕ) • liftCup ψ d z w = 0 := by
  have e := W.nsmul_torsionWeilBrauerPairing ψ.degree (by rw [d];exact two_unit ℚ) z w
  exact (congrArg (fun n : ℕ => n • liftCup ψ d z w) d).symm.trans e

variable {x y : ψ.dual.selmerGroup (L := Loc) τ}
  {z w : rawMiddle ψ} (ez : rawOut ψ z = x.val) (ew : rawOut ψ w = y.val)
  {a b} (ha : Represents ψ τ z a) (hb : Represents ψ τ w b)

include ez ew ha hb in
set_option maxHeartbeats 650000 in
theorem liftCup_place (v : Place) (u : IsUnit ((ψ.baseChange (Loc v)).degree : Loc v)) :
    brBaseChange ℚ (Loc v) (liftCup ψ d z w) =
      (ψ.baseChange (Loc v)).kerWeilBrauerPairing u (a v) (localArgument ψ τ v y).val +
      (ψ.baseChange (Loc v)).kerWeilBrauerPairing u (b v) (localArgument ψ τ v x).val := by
  rw [liftCup, restrict_middle_weil ψ (τ v) _ u,
    localArgument_val, localArgument_val, ← ew, ← ez, middle_out, middle_out]
  exact local_weil_expansion _ u _ _ (a v) (b v) (middle_kummer ψ τ ha v u)
    (middle_kummer ψ τ hb v u)

theorem real_test_zero (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
    (u : IsUnit ((ψ.baseChange (Loc .real)).degree : Loc .real))
    (c : rawKernel (ψ.baseChange (Loc .real))) (t : ψ.dual.selmerGroup (L := Loc) τ) :
    (ψ.baseChange (Loc .real)).kerWeilBrauerPairing u c (localArgument ψ τ .real t).val = 0 :=
  ((ψ.baseChange (Loc .real)).kerWeilBrauerPairing_eq_zero_iff u _ _).mpr
    ((ψ.baseChange (Loc .real)).kerH1WeilPairing_eq_zero_of_mem_range_kummerMap u
      (s c) (localArgument ψ τ .real t).property)

include ez ew ha hb in
theorem liftCup_real (s : Function.Surjective (ψ.baseChange ℝ).kummerMap) :
    brBaseChange ℚ ℝ (liftCup ψ d z w) = 0 := by
  have u : IsUnit ((ψ.baseChange (Loc .real)).degree : Loc .real) := by
    rw [local_degree,d];exact two_unit _
  exact (liftCup_place ψ τ d ez ew ha hb .real u).trans
    ((congrArg₂ (· + ·) (real_test_zero ψ τ s u _ y) (real_test_zero ψ τ s u _ x)).trans
      (zero_add _))

end
end CasselsRelations.Arith
