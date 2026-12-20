module

public import CasselsArithmetic.SignedMap
public import CasselsArithmetic.SignedTower

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
  (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

abbrev carry (h : Good r D) (k : Good r B) (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :=
  explicitCoeff1 (AbsoluteGaloisGroup K) (((E r D)⁄K).TorsionCoeff 2) (atMap (K := K) τ (matchTwo h k hg)) continuous_of_discreteTopology

omit [DecidableEq K] in
theorem carry_bijective : Function.Bijective (carry h k hg τ) :=
  explicitCoeff1_bijective _ _ (atMap_bij (K := K) τ _ (matchTwo_bijective h k hg))


omit [(E r B).IsElliptic] in
theorem mark_bc :
    (E r D).torsionCoeffBaseChange τ 2 (T r D) =
      ((E r D)⁄K).twoTorsionCoeff marked_smooth marked_y := by
  apply Subtype.ext
  unfold T
  rw [(E r D).coe_torsionCoeffBaseChange τ,coe_twoTorsionCoeff,coe_twoTorsionCoeff,
    basePointCoeff_some,basePointCoeff_some]
  erw [(E r D).pointCoeffBaseChange_pointCoeffEquiv_some τ]
  apply congrArg ((E r D)⁄K).pointCoeffEquiv
  erw [Point.some.injEq,map_zero,map_zero,map_zero]
  exact ⟨rfl,rfl⟩

theorem carry_first (z : H1 (AbsoluteGaloisGroup K) (((E r D)⁄K).TorsionCoeff 2)) :
    read r B K (carry h k hg τ z) = read r D K z := by
  refine carry_test _ _ _ _ _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective ?_ _
  rw [← mark_bc (r := r) (D := D) τ,← mark_bc (r := r) (D := B) τ,atMap_base,match_T]

variable {L : Type} [Field L] [CharZero L] [Algebra K L] [DecidableEq L]
    (ι : SeparableClosure K →ₐ[K] SeparableClosure L) {u' : L} (hu : u'^2 = 5)
omit [DecidableEq K] in
theorem tower_carry {j : Closure} (hj : j^2 = 5)
    (tag : ι (τ j) = algebraMap L (SeparableClosure L) u') (z : Plane.Coh ((E r D)⁄K) 2) :
    towerRead ι r B hu (carry h k hg τ z) = towerRead ι r D hu z := by
  refine tower_test ι _ _ _ _ _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective _
    (root_twice ι h hj τ hu tag) ?_ z
  rw [atMap_base,label_match h k hg hj]
  exact root_twice ι k hj τ hu tag

end Signed
end
end CasselsRelations.Arith
