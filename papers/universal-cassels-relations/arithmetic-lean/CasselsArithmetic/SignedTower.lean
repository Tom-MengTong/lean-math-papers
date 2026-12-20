module

public import CasselsArithmetic.SignedRoots

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (ι : SeparableClosure K →ₐ[K] SeparableClosure L)
variable {r s : Row} {D : ℕ} [(E r D).IsElliptic] [(E s D).IsElliptic]
    (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    {u : L} (hu : u^2 = 5) (label : ι (τ g) = algebraMap L (SeparableClosure L) u)

abbrev towerW (r : Row) (D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] :=
  ((E r D)⁄K)⁄L

omit [DecidableEq K] [DecidableEq L] [(E s D).IsElliptic] in
theorem tower_root (K : Type) [Field K] [CharZero K] [Algebra K L] (r : Row) (D : ℕ)
    [(E r D).IsElliptic] (hu : u^2 = 5) :
    (towerW r D K L).toAffine.Nonsingular (sourceX r D u) 0 := by
  have eq : towerW r D K L = (E r D)⁄L :=
    (E r D).map_baseChange (IsScalarTower.toAlgHom ℚ K L)
  rw [eq]
  exact root_smooth (source_root r D u hu)

omit [DecidableEq K] [DecidableEq L] [(E r D).IsElliptic] [(E s D).IsElliptic]
    [CharZero L] in
theorem tower_y (K : Type) [Field K] [CharZero K] [Algebra K L] (r : Row) (D : ℕ) (x : L) :
    (towerW r D K L).toAffine.polynomialY.evalEval x 0 = 0 := by
  rw [evalEval_polynomialY];simp [towerW,E,model]

omit [DecidableEq K] [(E s D).IsElliptic] in
include label in
theorem root_twice :
    ((E r D)⁄K).torsionCoeffBaseChange ι 2
      ((E r D).torsionCoeffBaseChange τ 2 (root h hg)) =
      (towerW r D K L).twoTorsionCoeff (tower_root K r D hu) (tower_y K r D _) := by
  apply Subtype.ext
  rw [((E r D)⁄K).coe_torsionCoeffBaseChange ι,(E r D).coe_torsionCoeffBaseChange τ,
    coe_twoTorsionCoeff,basePointCoeff_some]
  simp only [root,pointAt]
  erw [(E r D).pointCoeffBaseChange_pointCoeffEquiv_some τ,
    ((E r D)⁄K).pointCoeffBaseChange_pointCoeffEquiv_some ι]
  apply congrArg (towerW r D K L).pointCoeffEquiv
  erw [Point.some.injEq]
  change ι (τ (sourceX r D g)) = algebraMap L (SeparableClosure L) (sourceX r D u) ∧
      ι (τ 0) = algebraMap L (SeparableClosure L) 0
  simp only [sourceX,map_neg,map_div₀,map_add,map_mul,map_ratCast,map_intCast,map_natCast,map_ofNat,
    label,map_zero,and_true]

abbrev towerRead (r : Row) (D : ℕ) [(E r D).IsElliptic] (hu : u^2 = 5) :=
  extensionTest (W := (E r D)⁄K) ι (tower_root K r D hu) (tower_y K r D _)


end Signed
end
end CasselsRelations.Arith
