module

public import CasselsArithmetic.Everywhere
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.EtaleTwoDescent

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open TauCeti TauCeti.ContCohomology IsDedekindDomain

scoped instance rational_nf (a b : ℚ) : (model a b).toAffine.IsCharNeTwoNF := ⟨rfl,rfl⟩
scoped instance extension_nf (a b : ℚ) (K : Type) [Field K] [CharZero K] :
    ((model a b)⁄K).toAffine.IsCharNeTwoNF :=
  ⟨map_zero (algebraMap ℚ K),map_zero (algebraMap ℚ K)⟩

variable {a b : ℚ} [(model a b).IsElliptic]
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

/-- The marked character has precisely the prescribed kernel, over any extension. -/
theorem character_kernel (S : ((model a b)⁄K).TorsionCoeff 2) :
    ((model a b)⁄K).twoTorsionCharacter marked_smooth marked_y (two_unit K) S = 0 ↔
      (S : ((model a b)⁄K).PointCoeff) = 0 ∨
      (S : ((model a b)⁄K).PointCoeff) =
        ((model a b)⁄K).basePointCoeff (.some 0 0 marked_smooth) :=
  twoTorsionCharacter_eq_zero_iff _ _ _ _

/-- Equivalently, quantify over local cohomology classes satisfying
the explicit descent condition in the cubic étale algebra. -/
theorem hit_explicit (z : K) : hit a b z ↔
    ∃ v : Kˣ, (v:K) = z ∧ ∃ c : H1 (AbsoluteGaloisGroup K) (((model a b)⁄K).TorsionCoeff 2),
      TwoDescent.cohomologicalMap ((model a b)⁄K) (two_unit K) (.ofAdd c) ∈
        (Affine.μ (W := ((model a b)⁄K).toAffine)).range ∧
      explicitCoeff1 (AbsoluteGaloisGroup K) (((model a b)⁄K).TorsionCoeff 2)
        (((model a b)⁄K).twoTorsionCharacter marked_smooth marked_y (two_unit K))
        continuous_of_discreteTopology c = value v := by
  simp only [TwoDescent.cohomologicalMap_mem_range_μ_iff]
  constructor
  · rintro ⟨v,rfl,P,eq⟩
    exact ⟨v,rfl,_,⟨P,rfl⟩,eq⟩
  · rintro ⟨v,rfl,c,⟨P,rfl⟩,eq⟩
    exact ⟨v,rfl,P,eq⟩

/-- Ordinary, unreduced two-Selmer over the rationals. The two local
families are all finite places of the integers and one real place. -/
def explicitEquiv
    (τ : (v : HeightOneSpectrum ℤ) → SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (ι : Unit → SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ) :
    ((model a b).selmerGroup τ 2 ⊓
      (model a b).selmerGroup (L := fun _ : Unit => ℝ) ι 2).toSubgroup ≃*
        (model a b).toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ) :=
  (model a b).selmerGroupTwoMulEquivSelmerGroup₂ (two_unit ℚ) ℤ (fun _ : Unit => ℝ) τ ι

theorem explicit_global
    (τ : (v : HeightOneSpectrum ℤ) → SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (ι : Unit → SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ)
    (c : H1 (AbsoluteGaloisGroup ℚ) ((model a b).TorsionCoeff 2)) :
    TwoDescent.cohomologicalMap (model a b) (two_unit ℚ) (.ofAdd c) ∈
      (model a b).toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ) ↔
    c ∈ (model a b).selmerGroup τ 2 ∧
    c ∈ (model a b).selmerGroup (L := fun _ : Unit => ℝ) ι 2 :=
  (model a b).cohomologicalMap_mem_selmerGroup₂_iff (two_unit ℚ) ℤ (fun _ : Unit => ℝ) τ ι

end
end CasselsRelations.Arith
