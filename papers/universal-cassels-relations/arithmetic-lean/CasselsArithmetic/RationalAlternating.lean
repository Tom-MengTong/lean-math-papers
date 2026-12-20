module

public import CasselsArithmetic.XTheta
public import CasselsArithmetic.RationalTwo
public import CasselsArithmetic.ShaForm

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
  (a : W.a₁ = 0) (b : W.a₃ = 0)
  (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

include a b

/-- A degree-two kernel has a rational generator, even if the source
has more than one nonidentity rational two-torsion point. -/
theorem rational_alternating (y : ψ.dual.selmerGroup (L := Loc) τ) :
    fullTate ψ τ d (right_of_real ψ τ d s) y y = 0 := by
  obtain ⟨T,n,e⟩ := rational_kernel ψ d
  have p := ψ.pointMap_dual_pointMap T
  rw [e,(ofIsogeny ψ.dual).pointMap_zero,d,two_smul] at p
  exact fullTate_alternating ψ τ d a b T n p.symm e s _ y

theorem shaForm_alternating (x : ShaDefect ψ τ d) :
    shaForm ψ τ d s x x = 0 := by
  obtain ⟨y,rfl⟩ := obstruction_onto ψ τ d x
  rw [shaForm_eval]
  exact rational_alternating ψ τ d a b s y

end
end CasselsRelations.Arith
