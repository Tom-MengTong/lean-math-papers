module

public import CasselsArithmetic.FlexibleEvery
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Flexible
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

include s in
theorem transpose {w : J → F} (u : passes D q w 0 0) (nw : w ≠ 0) :
    ∃ k : J → F, k ≠ 0 ∧ passes D q k (dot (eps ∘ q) k) 1 := by
  let M := readMatrix q l D
  have z := (row_zeros M w).mpr ((s.sp.target_passes w).mp u)
  have e : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w,nw,funext z⟩
  obtain ⟨k,nk,t⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr e
  refine ⟨k,nk,(s.sp.source_passes _).mpr ((col_zeros M k).mp ?_)⟩
  intro i
  simp only [mul_comm (M _ i)]
  exact congrFun t i

end Flexible
end
end CasselsRelations.Arith
