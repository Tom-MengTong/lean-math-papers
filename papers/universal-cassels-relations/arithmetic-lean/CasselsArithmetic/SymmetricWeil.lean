module

public import CasselsArithmetic.WeilRestriction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open TauCeti.ClassFieldTheory
variable {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ)
  (u : IsUnit (m : K))

/-- The two signs cancel. Interchanging degree-one arguments in the
cup product and interchanging Weil arguments each introduces a minus. -/
theorem symmetric_weil_cup (x y : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    W.torsionH1WeilPairing m u x y = W.torsionH1WeilPairing m u y x := by
  rw [W.torsionH1WeilPairing_eq_explicitCup11, W.torsionH1WeilPairing_eq_explicitCup11,
    explicitCup11_eq_neg_flip]
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    induction y using QuotientAddGroup.induction_on with
    | _ b =>
      rw [explicitCup11_mk,explicitCup11_mk]
      apply congrArg (fun z : Z2 (AbsoluteGaloisGroup K) (KummerCoeff K m) =>
        (z : H2 (AbsoluteGaloisGroup K) (KummerCoeff K m)))
      apply Subtype.ext
      funext q
      exact W.neg_torsionCoeffWeilPairing m u (q.1 • a.val q.2) (b.val q.1)

theorem symmetric_weil (x y : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    W.torsionWeilBrauerPairing m u x y = W.torsionWeilBrauerPairing m u y x := by
  rw [W.torsionWeilBrauerPairing_apply, W.torsionWeilBrauerPairing_apply,
    symmetric_weil_cup W m u x y]

theorem weil_kummer_zero [DecidableEq K]
    {x y : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)}
    (hx : x ∈ (W.kummerMap m u).range) (hy : y ∈ (W.kummerMap m u).range) :
    W.torsionWeilBrauerPairing m u x y = 0 := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  exact (W.torsionWeilBrauerPairing_eq_zero_iff m u _ _).mpr
    (W.torsionH1WeilPairing_kummerMap_kummerMap_eq_zero m u P Q)

end
end CasselsRelations.Arith
