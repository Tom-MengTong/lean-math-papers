import PXArithmetic
import ZTChange
import NBCycles

/-! Fix the two rational axes once. The coordinate formulas then hold
at every completion, with no restriction on the lift to an algebraic closure. -/
noncomputable section
open TauCeti ContCohomology CasselsRelations.Arith WeierstrassCurve WeierstrassCurve.Affine
open Classical FourSelmer.Twist
namespace FourSelmer.Signed
open Patch Plane
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {e a b : ℚ} (r : Roots W e a b)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
local notation "φ" => algebraMap ℚ K

omit [W.IsElliptic] [DecidableEq K] in
include r in
theorem Roots.atField : Roots (W⁄K) (φ e) (φ a) (φ b) := by
  refine ⟨?_,?_,?_,?_,?_,(map_ne_zero φ).mpr r.left,(map_ne_zero φ).mpr r.right,
    (RingHom.injective φ).ne r.diff⟩
  · exact (congrArg φ r.A1).trans (map_zero φ)
  · change φ W.a₂ = _
    rw [r.A2,map_neg,map_add,map_add,map_mul,map_ofNat]
  · exact (congrArg φ r.A3).trans (map_zero φ)
  · change φ W.a₄ = _
    rw [r.A4]
    simp only [map_add,map_mul,map_pow,map_ofNat]
  change φ W.a₆ = _
  rw [r.A6]
  simp only [map_add,map_mul,map_neg]

theorem Roots.map_line (j : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    {x y z : K} (s : Roots (W⁄K) x y z) (u : φ e = x) :
    atTwo j W r.line = s.line := by
  subst x
  apply Subtype.ext
  change (W.torsionCoeffBaseChange j 2 r.line).val = _
  erw [coe_torsionCoeffBaseChange,Roots.line,coe_twoTorsionCoeff,Roots.line,coe_twoTorsionCoeff,
    pointCoeffBaseChange_basePointCoeff,pointMap_some,basePointCoeff_some]
  erw [Point.some.injEq]
  exact ⟨rfl,by simp only [map_zero]⟩

theorem Aligned.base {r : Roots W e a b} {D : Flat W} (t : Aligned D r)
    (j : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :
    Aligned (Patch.base j D) r.atField := by
  constructor
  · change atTwo j W D.a = _
    rw [t.1]
    exact r.map_line j _ rfl
  change atTwo j W D.b = _
  rw [t.2]
  exact r.swap.map_line j _ (map_add φ e a)

#print axioms Aligned.base
end FourSelmer.Signed
