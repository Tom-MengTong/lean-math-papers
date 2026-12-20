module

public import CasselsArithmetic.GeometricField
public import CasselsArithmetic.GeometricInvariant
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Padic

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti
namespace Geometric
open ValuativeRel
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000

/-- An isogeny over the algebraic closure preserves integrality of j
at every nonarchimedean local realization. -/
theorem necessary (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (A B : WeierstrassCurve ℚ) [A.IsElliptic] [B.IsElliptic]
    (φ : Isogeny (A⁄(AlgebraicClosure ℚ)).toAffine (B⁄(AlgebraicClosure ℚ)).toAffine) :
    IsLocalization.IsInteger 𝒪[K] ((A⁄K).j) ↔ IsLocalization.IsInteger 𝒪[K] ((B⁄K).j) := by
  obtain ⟨ψ⟩ := transport A B φ K
  obtain ⟨M,fin,⟨η⟩⟩ := finite_stage (A⁄K) (B⁄K) ψ
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) M
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) M
  let := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) M
  let := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) M
  exact (base (L:=M) (A⁄K)).symm.trans
    (η.hasPotentialGoodReduction_iff.trans (base (L:=M) (B⁄K)))

end Geometric
end
end CasselsRelations.Arith
