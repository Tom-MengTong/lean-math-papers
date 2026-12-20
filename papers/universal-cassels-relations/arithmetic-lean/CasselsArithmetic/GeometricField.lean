module

public import CasselsArithmetic.GeometricDescent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti
namespace Geometric
variable {K L : Type} [Field K] [Field L]
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 80000

theorem across [Algebra K L] (M : IntermediateField K L)
    (V : WeierstrassCurve K) : (V⁄M)⁄L = V⁄L := by
  change (V.map (algebraMap K M)).map (algebraMap M L) = V.map (algebraMap K L)
  exact congrArg V.map (IsScalarTower.algebraMap_eq K M L).symm

theorem subfield [Algebra K L] (M : IntermediateField K L) [IsGalois M L]
    (A B : WeierstrassCurve K) {p q : Fraction L}
    (h : Displays (A⁄L) (B⁄L) p q) (e : ∀ z ∈ data p ∪ data q, z ∈ M) :
    Nonempty (Isogeny (A⁄M).toAffine (B⁄M).toAffine) := by
  apply descent (A⁄M) (B⁄M) (p := p) (q := q)
  · rw [across,across]
    exact h
  intro σ z hz
  exact σ.commutes (⟨z,e z hz⟩ : M)

theorem finite_symbols [Algebra K L] [Algebra.IsIntegral K L] (s : Finset L) :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧ ∀ z ∈ s, z ∈ M :=
  ⟨IntermediateField.adjoin K (s : Set L),
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    fun _ hz => IntermediateField.subset_adjoin K (s : Set L) hz⟩

set_option maxHeartbeats 560000 in
/-- The two pullbacks descend to the same finite extension.
We will apply this over a p-adic field. -/
theorem finite_stage [CharZero K] (A B : WeierstrassCurve K)
    (φ : Isogeny (A⁄(AlgebraicClosure K)).toAffine (B⁄(AlgebraicClosure K)).toAffine) :
    ∃ M : IntermediateField K (AlgebraicClosure K), FiniteDimensional K M ∧
      Nonempty (Isogeny (A⁄M).toAffine (B⁄M).toAffine) := by
  obtain ⟨p,q,h⟩ := displays φ
  obtain ⟨M,m,u⟩ := finite_symbols (K:=K) (data p ∪ data q)
  exact ⟨M,m,subfield M A B h u⟩

/-- An isogeny over an algebraic closure of Q gives one over the
algebraic closure of any characteristic-zero field containing Q. -/
theorem transport (A B : WeierstrassCurve ℚ)
    (φ : Isogeny (A⁄(AlgebraicClosure ℚ)).toAffine (B⁄(AlgebraicClosure ℚ)).toAffine)
    (K : Type) [Field K] [CharZero K] :
    Nonempty (Isogeny ((A⁄K)⁄(AlgebraicClosure K)).toAffine
      ((B⁄K)⁄(AlgebraicClosure K)).toAffine) := by
  let t : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  have eq (V : WeierstrassCurve ℚ) :
      (V⁄(AlgebraicClosure ℚ)).map t.toRingHom = (V⁄K)⁄(AlgebraicClosure K) := by
    change (V.map (algebraMap ℚ (AlgebraicClosure ℚ))).map t.toRingHom =
      (V.map (algebraMap ℚ K)).map (algebraMap K (AlgebraicClosure K))
    rw [map_map,map_map]
    exact congrArg V.map (Subsingleton.elim _ _)
  rw [← eq A,← eq B]
  exact ⟨φ.map t.toRingHom⟩

end Geometric
end
end CasselsRelations.Arith
