module

public import CasselsArithmetic.IsogenyFormula
public import CasselsArithmetic.RationalAlternating
public import CasselsArithmetic.ResTwo
public import CasselsArithmetic.Infinity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ


/-- Both real square classes have rational representatives. -/
theorem sign (x : ℝˣ) : ∃ u : ℚˣ, value (Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) u) = value x := by
  rcases le_total 0 (x:ℝ) with h|h
  · refine ⟨1,(value_eq_square _ _).mpr (real_square ?_)⟩
    simpa using h
  · refine ⟨-1,(value_eq_square _ _).mpr (real_square ?_)⟩
    simpa using h

include d in
theorem res_onto (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ) :
    Function.Surjective (ψ.kerRes ι) := by
  obtain ⟨η,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.natCard_kerCoeff_eq_degree.trans d) (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨ξ,j⟩ := identify_two (G := AbsoluteGaloisGroup ℝ)
    ((ψ.baseChange ℝ).natCard_kerCoeff_eq_degree.trans ((local_degree ψ ℝ).trans d))
    (natCard_kummerCoeff (two_unit ℝ))
  intro y
  obtain ⟨x,hx⟩ := kummerMap_surjective (two_unit ℝ)
    (.ofAdd (explicitCoeff1 _ _ ξ continuous_of_discreteTopology y))
  obtain ⟨u,hu⟩ := sign x
  obtain ⟨c,hc⟩ := (explicitCoeff1_bijective _ _ i).surjective (value u)
  exact ⟨c,(explicitCoeff1_bijective _ _ j).injective
    ((two_restrict ι ψ i j c u hc).trans (hu.trans (congrArg Multiplicative.toAdd hx)))⟩

abbrev Errors (ψ : Isogeny W.toAffine V.toAffine) :=
  ∀ v : Place, rawKernel (ψ.baseChange (Loc v))

theorem diag_rep (b : rawKernel ψ) :
    Represents ψ τ (rawIn ψ b) (fun v => ψ.kerRes (τ v) b) :=
  fun v => ((congrArg (W.pointRes (τ v))
    (ψ.explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff b)).trans
    (ψ.pointRes_kerCoeffIncl (τ v) b)).symm

include d in
/-- Cancel the real error with one global kernel correction, without
requiring surjectivity of the real isogeny Kummer map. -/
theorem normalize (x : S) :
    ∃ z, rawOut ψ z = x.val ∧ ∃ a : Errors ψ, Represents ψ τ z a ∧ a .real = 0 := by
  obtain ⟨z,hz⟩ := global_lift ψ τ d x
  obtain ⟨a,ha⟩ := local_tuple ψ τ x z hz
  obtain ⟨b,hb⟩ := res_onto ψ d (τ .real) (a .real)
  refine ⟨z-rawIn ψ b,?_,_,rep_sub ψ τ ha (diag_rep ψ τ b),sub_eq_zero.mpr hb.symm⟩
  rw [map_sub,(raw_exact ψ _).mpr ⟨b,rfl⟩,sub_zero,hz]

end Signed
end
end CasselsRelations.Arith
