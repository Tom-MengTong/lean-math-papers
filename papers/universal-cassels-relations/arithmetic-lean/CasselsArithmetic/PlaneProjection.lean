module

public import CasselsArithmetic.PlaneIndex

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {X E : WeierstrassCurve K} [X.IsElliptic] [E.IsElliptic]
    (ψ : Isogeny X.toAffine E.toAffine) (d : ψ.degree = 2)
    {x y : K} (p : X.toAffine.Nonsingular x y) (b : X.toAffine.polynomialY.evalEval x y = 0)
    (kill : (ofIsogeny ψ).pointMap (.some x y p) = 0)

include kill in
theorem marked_projection
    (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K 2)
    (i : Function.Bijective ξ) (z : Coh X ψ.degree) :
    tests (X.twoTorsionCharacter p b (two_unit K)) (idx X d z) =
      explicitCoeff1 _ _ ξ continuous_of_discreteTopology
        (explicitCoeff1 _ _ ψ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology z) := by
  have h : ξ.comp ψ.torsionCoeffToDualKerCoeff =
      reindex (W := X) d (X.twoTorsionCharacter p b (two_unit K)) := by
    ext1 a
    apply two_ext (natCard_kummerCoeff (two_unit K))
    obtain ⟨t,ht,et⟩ := reindex_eq (W := X) d (X.twoTorsionCharacter p b (two_unit K)) a
    change ξ (ψ.torsionCoeffToDualKerCoeff a) = 0 ↔ _
    rw [← map_zero ξ,i.injective.eq_iff,map_zero,et,twoTorsionCharacter_eq_zero_iff,
      geometric_kernel p ψ d kill,ht]
  rw [idx_test,← AddMonoidHom.comp_apply,← explicitCoeff1_comp]
  exact congrArg (fun f : X.TorsionCoeff ψ.degree →+[AbsoluteGaloisGroup K] KummerCoeff K 2 =>
    explicitCoeff1 _ _ f continuous_of_discreteTopology z) h.symm

include kill in
/-- Local errors live exactly in the kernel of the marked test.
The class in the kernel-line cohomology need not be unique. -/
theorem test_range (z : Coh X 2) :
    tests (X.twoTorsionCharacter p b (two_unit K)) z = 0 ↔
    ∃ a : rawKernel ψ, idx X d
      (explicitCoeff1 _ _ ψ.kerCoeffToTorsionCoeff continuous_of_discreteTopology a) = z := by
  obtain ⟨ξ,i⟩ := identify_two (G := AbsoluteGaloisGroup K)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans (ψ.degree_dual.trans d))
    (natCard_kummerCoeff (two_unit K))
  obtain ⟨z,rfl⟩ := (idx X d).surjective z
  simp only [marked_projection ψ d p b kill ξ i, (idx X d).injective.eq_iff]
  rw [map_eq_zero_iff _ (explicitCoeff1_bijective _ _ i).injective,← AddMonoidHom.mem_ker,
    ← ψ.range_explicitCoeff1_kerCoeffToTorsionCoeff]
  rfl

end Plane
end
end CasselsRelations.Arith
