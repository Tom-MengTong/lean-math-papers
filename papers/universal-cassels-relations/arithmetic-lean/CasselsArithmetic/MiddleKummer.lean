module

public import CasselsArithmetic.WeilExpansion

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [CharZero K] {A B : WeierstrassCurve K}
    [A.IsElliptic] [B.IsElliptic] (φ : Isogeny A.toAffine B.toAffine)

theorem two_readings {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (i : X →+ Y) (hi : Function.Injective i) (j : X ≃+ Z) (x y : X) :
    i x + i y = 0 ↔ j x + j y = 0 := by
  rw [← map_add, map_eq_zero_iff _ hi, ← map_add, AddEquiv.map_eq_zero_iff]

omit [CharZero K] in
theorem brauer_sum_zero [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (u : IsUnit (φ.degree : K)) (a b : rawKernel φ) (s t : rawKernel φ.dual) :
    φ.kerWeilBrauerPairing u a t + φ.kerWeilBrauerPairing u b s = 0 ↔
      φ.localTateKerWeilPairing u a t + φ.localTateKerWeilPairing u b s = 0 := by
  rw [φ.kerWeilBrauerPairing_apply,φ.kerWeilBrauerPairing_apply,
    φ.localTateKerWeilPairing_apply,φ.localTateKerWeilPairing_apply]
  exact two_readings _ (h2MuToBr_injective _ _ u) (h2MuEquivZMod K u) _ _

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)


omit [W.IsElliptic] [V.IsElliptic] in
theorem middle_point (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (z : rawMiddle ψ) :
    W.pointRes ι (pointClass ψ z) =
      explicitCoeff1 _ _ ((W⁄K).torsionCoeffIncl (ψ.baseChange K).degree)
        continuous_of_discreteTopology (middleRes ψ ι z) := by
  rw [pointClass,explicitCoeff1_eq_explicitMap1,explicitCoeff1_eq_explicitMap1,
    W.pointRes_eq_explicitMap1 ι,middleRes]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by
      ext1 a
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass, torsionCoeffIncl_apply]
      rfl) z

/-- The difference between a localized global lift and a representative of
its error is in the ordinary Kummer image at the same place. -/
theorem middle_kummer {z : rawMiddle ψ} {a} (ha : Represents ψ τ z a) (v : Place)
    (u : IsUnit ((ψ.baseChange (Loc v)).degree : Loc v)) :
    middleRes ψ (τ v) z -
      explicitCoeff1 _ _ (ψ.baseChange (Loc v)).kerCoeffToTorsionCoeff
        continuous_of_discreteTopology (a v) ∈
          ((W⁄(Loc v)).kummerMap (ψ.baseChange (Loc v)).degree u).range := by
  rw [WeierstrassCurve.range_kummerMap, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact (middle_point ψ (τ v) z).symm.trans ((ha v).symm.trans
    ((ψ.baseChange (Loc v)).explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff (a v)).symm)

end
end CasselsRelations.Arith
