module

public import CasselsArithmetic.ThetaTransport
public import CasselsArithmetic.ThetaKernel
public import CasselsArithmetic.ThetaMarked

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (a : W.a₁ = 0) (b : W.a₃ = 0)

open XWeight

variable (T : W.toAffine.Point) (n : T ≠ 0) (ht : T+T = 0)
  (kill : (ofIsogeny ψ).pointMap T = 0)

def xLocal (a : W.a₁ = 0) (b : W.a₃ = 0)
    (n : T ≠ 0) (ht : T+T = 0) (kill : (ofIsogeny ψ).pointMap T = 0)
    (v : Place) :
    ThetaLocal (ψ.baseChange (Loc v)) (placeUnit ψ d v)
      (localArgument ψ τ v (connecting ψ.dual (L:=Loc) τ T)).val := by
  have a' : (W⁄(Loc v)).a₁ = 0 := by change algebraMap ℚ (Loc v) W.a₁ = 0;rw [a,map_zero]
  have b' : (W⁄(Loc v)).a₃ = 0 := by change algebraMap ℚ (Loc v) W.a₃ = 0;rw [b,map_zero]
  let d' := (local_degree ψ (Loc v)).trans d
  let A := indexed a' b' d'
  have i := indexed_weil a' b' d' (placeUnit ψ d v)
  refine ⟨A.q,A.q_add i,A.q_kummer i,?_⟩
  intro z
  rw [marked_res]
  have m : W.toAffine.pointMap (Loc v) T + W.toAffine.pointMap (Loc v) T =
      (0 : (W⁄(Loc v)).toAffine.Point) := by
    apply (W⁄(Loc v)).basePointCoeff_injective
    rw [map_add,← W.pointCoeffBaseChange_basePointCoeff (τ v),← map_add,← map_add,ht,
      map_zero,map_zero,map_zero]
  exact ThetaWeight.line_value _ i d' _ m
    (marked_line ψ d (τ v) T n kill) z

/-- The quadratic refinement and its localizations, constructed from
the x-coordinate on a model with a₁ = a₃ = 0. -/
def xTheta (a : W.a₁ = 0) (b : W.a₃ = 0)
    (n : T ≠ 0) (ht : T+T = 0) (kill : (ofIsogeny ψ).pointMap T = 0) :
    ThetaData ψ τ d (connecting ψ.dual (L:=Loc) τ T) where
  q := (indexed a b d).q
  two := q_two a b d
  atPlace := xLocal ψ τ d T a b n ht kill
  res z v := theta_change ψ d (τ v) a b
    (by change algebraMap ℚ (Loc v) W.a₁ = 0;rw [a,map_zero])
    (by change algebraMap ℚ (Loc v) W.a₃ = 0;rw [b,map_zero]) z

include a b n ht kill in
theorem fullTate_alternating (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
    (h : tateRight ψ τ d = ⊤) (y : ψ.dual.selmerGroup (L := Loc) τ) :
    fullTate ψ τ d h y y = 0 :=
  theta_rational ψ τ d s h T (xTheta ψ τ d T a b n ht kill) y

end
end CasselsRelations.Arith
