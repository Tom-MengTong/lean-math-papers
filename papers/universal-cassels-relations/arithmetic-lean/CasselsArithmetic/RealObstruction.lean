module

public import CasselsArithmetic.LocalTuple
public import CasselsArithmetic.SplitFiber

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic]
  [(model (coeffA r D) (coeffB r D)).IsElliptic] (h : Good r D)
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (d : ψ.degree = 2)

include h d in
theorem real_full : Function.Surjective (ψ.baseChange ℝ).kummerMap := by
  have m := base_read ψ.dual ℝ (ψ.degree_dual.trans d) h.only_two.1
  change read_here (a := coeffA r D) (b := coeffB r D) (V := Xcurve r D)
    (K := ℝ) (ψ.dual.baseChange ℝ).dual at m
  have e : (ψ.dual.baseChange ℝ).dual = ψ.baseChange ℝ := by
    change (ψ.dual.map (algebraMap ℚ ℝ)).dual = _
    rw [Isogeny.dual_map,Isogeny.dual_dual]
  rw [e] at m
  obtain ⟨ξ,i,j⟩ := m
  intro x
  obtain ⟨v,hv⟩ := kummerMap_surjective (two_unit ℝ)
    (.ofAdd (explicitCoeff1 _ _ ξ continuous_of_discreteTopology x))
  obtain ⟨u,l,P,b⟩ := (at_infinity h v.ne_zero).2
  rw [show u = v from Units.ext l] at b
  refine ⟨P,(explicitCoeff1_bijective _ _ i).injective ?_⟩
  rw [j,b]
  exact congrArg Multiplicative.toAdd hv

include h d in
theorem real_error_zero (z : LocalError ψ .real) : z = 0 := by
  refine QuotientAddGroup.induction_on z fun x => ?_
  exact (QuotientAddGroup.eq_zero_iff _).mpr (real_full h ψ d x)

end
end CasselsRelations.Arith
