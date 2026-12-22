import Mathlib.Basic.Real.Basic
import FamilyModel
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.EtaleTwoDescent

/-! Specialize the model comparison to the affine family, all finite places of ℚ
and the real place. The embeddings of separable closures remain parameters. -/
open scoped Classical
open IsDedekindDomain
noncomputable section

-- Use the same tower instances as the general descent theorem over K.
attribute [-instance] DivisionRing.toRatAlgebra
local instance : Algebra ℚ ℝ := DivisionRing.toRatAlgebra
namespace FourSelmer.Family

def descent_equiv {d P M : ℚ} (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (τ : (v : HeightOneSpectrum ℤ) →
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (σ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ) :
    letI := elliptic hd hp hm hs
    let W := curve d P M
    (W.selmerGroup τ 2 ⊓ W.selmerGroup (fun _ : Unit => σ) 2).toSubgroup ≃*
      (W.toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ)) := by
  let _ := elliptic hd hp hm hs
  exact (curve d P M).selmerGroupTwoMulEquivSelmerGroup₂
    (by norm_num) ℤ (fun _ : Unit => ℝ) τ (fun _ => σ)

#print axioms descent_equiv
#print axioms WeierstrassCurve.mem_selmerGroup_two_iff_forall_cohomologicalMap_mem_range_μ
#print axioms WeierstrassCurve.selmerGroupTwoMulEquivSelmerGroup₂
end FourSelmer.Family
