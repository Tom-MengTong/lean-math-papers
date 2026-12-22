import ZURes
import ZUChord
import ZTChange

/-! Ordered rational roots provide the geometric faces used in the
local calculation. The ordering matters for both norm equations. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine TauCeti Classical
namespace FourSelmer.Bridge
variable {K L : Type} [Field K] [Field L]
    {W : WeierstrassCurve K} {e i j : K}

structure Frame (W : WeierstrassCurve K) (e i j : K) : Prop where
  a1 : W.a₁ = 0
  a3 : W.a₃ = 0
  a2 : W.a₂ = -(e+i+j)
  a4 : W.a₄ = e*i+e*j+i*j
  a6 : W.a₆ = -(e*i*j)
  ie : i ≠ e
  je : j ≠ e
  ji : j ≠ i

namespace Frame
variable (E : Frame W e i j)
include E

theorem roots : Roots W e i j := by
  refine ⟨E.a1,E.a3,E.a2,fun x => ?_,E.ie,E.je,E.ji⟩
  rw [E.a2,E.a4,E.a6];ring

theorem flip : Frame W i e j :=
  ⟨E.a1,E.a3,by rw [E.a2];ring,by rw [E.a4];ring,by rw [E.a6];ring,
    E.ie.symm,E.ji,E.je⟩

theorem last : Frame W j i e :=
  ⟨E.a1,E.a3,by rw [E.a2];ring,by rw [E.a4];ring,by rw [E.a6];ring,
    E.ji.symm,E.je.symm,E.ie.symm⟩

theorem dy : W.toAffine.polynomialY.evalEval e 0 = 0 := by
  simp [evalEval_polynomialY,E.a1,E.a3]

theorem extend (f : K →+* L) : Frame (W.map f) (f e) (f i) (f j) := by
  refine ⟨?_,?_,?_,?_,?_,f.injective.ne E.ie,f.injective.ne E.je,f.injective.ne E.ji⟩ <;>
    simp [E.a1,E.a3,E.a2,E.a4,E.a6]

theorem overField (L : Type) [Field L] [Algebra K L] :
    Frame (W⁄L) (algebraMap K L e) (algebraMap K L i) (algebraMap K L j) :=
  E.extend (algebraMap K L)

variable [W.IsElliptic] [DecidableEq K]
theorem face : Face (W.twoTorsionCoeff E.roots.base E.dy) (algebraMap K (SeparableClosure K) e) := by
  have a := E.overField (SeparableClosure K)
  refine ⟨a.roots.base,a.dy,?_,fun g => g.commutes _⟩
  rw [coe_twoTorsionCoeff,basePointCoeff_some]
  apply congrArg W.pointCoeffEquiv
  erw [Point.some.injEq]
  exact ⟨rfl,map_zero _⟩

end Frame

variable {X : WeierstrassCurve ℚ} {e₀ i₀ j₀ : ℚ} [CharZero K]
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "C" => SeparableClosure ℚ
local notation "D" => SeparableClosure K
local notation "r" => algebraMap ℚ C

theorem along (z : ℚ) : ι (r z) = algebraMap K D (algebraMap ℚ K z) :=
  (ι.commutes z).trans (IsScalarTower.algebraMap_apply ℚ K D z)

theorem Frame.localize (E : Frame X e₀ i₀ j₀) :
    Frame ((X⁄K)⁄D) (ι (r e₀)) (ι (r i₀)) (ι (r j₀)) := by
  erw [along,along,along]
  exact (E.overField K).overField D

#print axioms Frame.face
#print axioms Frame.localize
end FourSelmer.Bridge
