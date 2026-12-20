module

public import CasselsArithmetic.SymmetricWeil

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open TauCeti.ClassFieldTheory

/-- Bilinear expansion with a symmetric pairing and two isotropic subgroups.
Only the indicated pairs need to be isotropic. -/
theorem isotropic_expansion {M P : Type} [AddCommGroup M] [AddCommGroup P]
    (B : M →+ M →+ P) (s : ∀ x y, B x y = B y x) (x y a b : M)
    (z : B a b = 0) (k : B (x-a) (y-b) = 0) : B x y = B a y + B b x := by
  rw [map_sub B x a,AddMonoidHom.sub_apply,map_sub,map_sub,z,sub_zero,s x b] at k
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp k))

variable {K : Type} [Field K] [CharZero K] {A B : WeierstrassCurve K}
    [A.IsElliptic] [B.IsElliptic] (φ : Isogeny A.toAffine B.toAffine)

theorem kernel_isotropic (u : IsUnit (φ.degree : K)) (a b : rawKernel φ) :
    A.torsionWeilBrauerPairing φ.degree u
      (explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology a)
      (explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology b) = 0 := by
  rw [← φ.kerWeilBrauerPairing_explicitCoeff1_torsionCoeffToDualKerCoeff]
  have k : explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology b ∈
      (explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology).ker := by
    rw [← φ.range_explicitCoeff1_kerCoeffToTorsionCoeff]
    exact ⟨b,rfl⟩
  rw [AddMonoidHom.mem_ker.mp k, map_zero]

theorem local_weil_expansion [DecidableEq K] (u : IsUnit (φ.degree : K))
    (x y : H1 (AbsoluteGaloisGroup K) (A.TorsionCoeff φ.degree)) (a b : rawKernel φ)
    (hx : x - explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology a ∈
      (A.kummerMap φ.degree u).range)
    (hy : y - explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology b ∈
      (A.kummerMap φ.degree u).range) :
    A.torsionWeilBrauerPairing φ.degree u x y =
      φ.kerWeilBrauerPairing u a
        (explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology y) +
      φ.kerWeilBrauerPairing u b
        (explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology x) := by
  rw [φ.kerWeilBrauerPairing_explicitCoeff1_torsionCoeffToDualKerCoeff,
    φ.kerWeilBrauerPairing_explicitCoeff1_torsionCoeffToDualKerCoeff]
  exact isotropic_expansion _ (symmetric_weil A φ.degree u) x y _ _
    (kernel_isotropic φ u a b) (weil_kummer_zero A φ.degree u hx hy)

end
end CasselsRelations.Arith
