module

public import CasselsArithmetic.ClearDenominator

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ValuativeRel Filter

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- If two conjugates differ by a unit they cannot coalesce under inertia.
We only need integrality of the inverse of the difference when it is nonzero. -/
theorem inertia_separates_in (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] [Normal K L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
    {σ : Gal(AlgebraicClosure K/K)} (hs : σ ∈ inertiaSubgroup K)
    (x : L) (hx : _root_.IsIntegral 𝒪[K] x)
    (hu : _root_.IsIntegral 𝒪[K] (((σ.restrictNormal L) x - x)⁻¹)) :
    σ.restrictNormal L x = x := by
  have b := restrictNormal_mem_lowerRamificationGroup_zero L hs
  rw [LocalFieldsRamification.lowerRamificationGroup_def,
    TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff] at b
  let X : 𝒪[L] := ⟨x,(Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation K)) x).mp hx⟩
  let U : 𝒪[L] := ⟨_,(Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation K)) _).mp hu⟩
  have k := b X
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at k
  by_contra h
  apply k
  apply IsUnit.of_mul_eq_one U
  apply Subtype.ext
  change ((↑(σ.restrictNormal L • X) : L) - x) * ((σ.restrictNormal L x - x)⁻¹) = 1
  rw [AlgEquiv.coe_smul_integerRing]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr h)

theorem inertia_separates {σ : Gal(AlgebraicClosure K/K)} (hs : σ ∈ inertiaSubgroup K)
    (x : AlgebraicClosure K) (hx : _root_.IsIntegral 𝒪[K] x)
    (hu : _root_.IsIntegral 𝒪[K] ((σ x - x)⁻¹)) : σ x = x := by
  let E := IntermediateField.adjoin K {x}
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun y _ =>
    Algebra.IsIntegral.isIntegral y
  let L := IntermediateField.normalClosure K E (AlgebraicClosure K)
  let z : L := ⟨x, IntermediateField.le_normalClosure E
    (IntermediateField.subset_adjoin K _ (Set.mem_singleton x))⟩
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  let j := L.val.restrictScalars 𝒪[K]
  suffices σ.restrictNormal L z = z by
    exact (AlgEquiv.restrictNormal_apply L σ z).symm.trans (congrArg Subtype.val this)
  apply inertia_separates_in L hs z
  · exact (isIntegral_algHom_iff j j.injective).mp hx
  · rw [← isIntegral_algHom_iff j j.injective, map_inv₀, map_sub]
    change _root_.IsIntegral 𝒪[K] (((↑(σ.restrictNormal L z) : AlgebraicClosure K) - x)⁻¹)
    rw [AlgEquiv.restrictNormal_apply]
    exact hu

end
end CasselsRelations.Arith
