import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

/-! Apply mathlib's descent theorem with the naïve height of an
elliptic curve over the rationals. Only the weak descent is needed. -/
open WeierstrassCurve.Affine
noncomputable section
namespace FourSelmer.Family

theorem descent (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
    {T : Type*} [AddCommGroup T] [Finite T] (f : W.Point →+ T)
    (hf : ∀ x, f x = 0 ↔ ∃ y, (2:ℕ) • y = x) :
    AddGroup.FG W.Point := by
  have e : (nsmulAddMonoidHom 2 : W.Point →+ W.Point).range = f.ker := by
    ext x
    exact (hf x).symm
  obtain ⟨C,h⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (h:=Point.naiveHeight (W:=W)) (by rw [e]; infer_instance)
    (fun P => Height.logHeight_nonneg P.xRep) h

#print axioms descent
end FourSelmer.Family
