module

public import CasselsArithmetic.SymmetricTate

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {A B : WeierstrassCurve K} [A.IsElliptic] [B.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine)

abbrev thetaIn (φ : Isogeny A.toAffine B.toAffine) :=
  explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology

/-- Local theta laws needed for a self-test. The last law allows a nonzero
restriction, represented by a distinguished dual class. -/
structure ThetaLocal (φ : Isogeny A.toAffine B.toAffine)
    (u : IsUnit (φ.degree : K)) (t : rawKernel φ.dual) where
  q : H1 (AbsoluteGaloisGroup K) (A.TorsionCoeff φ.degree) → Br K
  polar : ∀ x y, q (x+y) = q x + q y + A.torsionWeilBrauerPairing φ.degree u x y
  kummer : ∀ x ∈ (A.kummerMap φ.degree u).range, q x = 0
  onLine : ∀ a, q (thetaIn φ a) = φ.kerWeilBrauerPairing u a t

theorem ThetaLocal.expand {u : IsUnit (φ.degree : K)} {t : rawKernel φ.dual}
    (Q : ThetaLocal φ u t) (x : H1 (AbsoluteGaloisGroup K) (A.TorsionCoeff φ.degree))
    (a : rawKernel φ) (hx : x - thetaIn φ a ∈ (A.kummerMap φ.degree u).range) :
    Q.q x = φ.kerWeilBrauerPairing u a t + φ.kerWeilBrauerPairing u a
      (explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology x) := by
  have e := Q.polar (thetaIn φ a) (x - thetaIn φ a)
  rw [add_sub_cancel, Q.kummer _ hx, add_zero, Q.onLine, map_sub,
    show A.torsionWeilBrauerPairing φ.degree u (thetaIn φ a) (thetaIn φ a) = 0 from
      kernel_isotropic φ u a a, sub_zero] at e
  rw [φ.kerWeilBrauerPairing_explicitCoeff1_torsionCoeffToDualKerCoeff]
  exact e

end
end CasselsRelations.Arith
