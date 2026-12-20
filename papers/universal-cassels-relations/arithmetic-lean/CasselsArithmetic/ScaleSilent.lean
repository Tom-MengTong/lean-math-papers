module

public import CasselsArithmetic.SignedTransfer
public import CasselsArithmetic.CofiniteKummer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

/-- Unramified representatives stay unramified under any equivariant
coefficient map. We need neither injectivity nor a point map here. -/
theorem carry_silent {G M N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [DiscreteTopology N]
    [DistribMulAction G M] [ContinuousSMul G M]
    [DistribMulAction G N] [ContinuousSMul G N] (I : Subgroup G)
    (f : M →+[G] N) (z : H1 G M) (hz : z ∈ (silentMap M I).range) :
    explicitCoeff1 G M f continuous_of_discreteTopology z ∈ (silentMap N I).range := by
  obtain ⟨⟨c,hc⟩,rfl⟩ := hz
  change explicitCoeff1 G M f _ (c : H1 G M) ∈ _
  rw [explicitCoeff1_mk]
  refine ⟨⟨cocyclesMap1 G M G N (ContinuousMonoidHom.id G) f continuous_of_discreteTopology
    (fun g m => f.map_smul g m) c,?_⟩,rfl⟩
  intro σ hσ
  erw [cocyclesMap1_apply]
  change f (c.val σ) = 0
  rw [show c.val σ = 0 from hc σ hσ,map_zero]

end Signed
end
end CasselsRelations.Arith
