module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti
namespace Geometric
open ValuativeRel
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 90000

variable {K L : Type} [Field K] [Field L] [ValuativeRel K] [ValuativeRel L]
    [TopologicalSpace K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField K] [IsNonarchimedeanLocalField L]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem integer (x : K) : IsLocalization.IsInteger 𝒪[K] x ↔ x ≤ᵥ 1 := by
  rw [(valuation K).vle_iff_le,map_one]
  constructor
  · rintro ⟨u,rfl⟩
    exact u.property
  exact fun h => ⟨⟨x,h⟩,rfl⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem base [Algebra K L] [ValuativeExtension K L] (W : WeierstrassCurve K) [W.IsElliptic] :
    (W⁄L).HasPotentialGoodReduction 𝒪[L] ↔ IsLocalization.IsInteger 𝒪[K] W.j := by
  rw [hasPotentialGoodReduction_iff_isInteger_j,integer,integer]
  change (W.map (algebraMap K L)).j ≤ᵥ 1 ↔ _
  rw [map_j,← map_one (algebraMap K L),ValuativeExtension.vle_iff_vle]

end Geometric
end
end CasselsRelations.Arith
