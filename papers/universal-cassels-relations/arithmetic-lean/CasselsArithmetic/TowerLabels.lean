module

public import CasselsArithmetic.TowerTest
public import CasselsArithmetic.SplitFiber

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (ι : SeparableClosure K →ₐ[K] SeparableClosure L)
variable {r s : Row} {D : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    {u : L} (hu : u^2 = 5) (label : ι (τ g) = algebraMap L (SeparableClosure L) u)

abbrev towerW (r : Row) (D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] :=
  ((Xcurve r D)⁄K)⁄L

omit [DecidableEq K] [DecidableEq L] [(Xcurve s D).IsElliptic] in
theorem tower_root (K : Type) [Field K] [CharZero K] [Algebra K L] (r : Row) (D : ℕ)
    [(Xcurve r D).IsElliptic] (hu : u^2 = 5) :
    (towerW r D K L).toAffine.Nonsingular (targetX r D u) 0 := by
  have eq : towerW r D K L = (Xcurve r D)⁄L :=
    (Xcurve r D).map_baseChange (IsScalarTower.toAlgHom ℚ K L)
  rw [eq]
  exact root_smooth (target_root r D u hu)

omit [DecidableEq K] [DecidableEq L] [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    [CharZero L] in
theorem tower_y (K : Type) [Field K] [CharZero K] [Algebra K L] (r : Row) (D : ℕ) (x : L) :
    (towerW r D K L).toAffine.polynomialY.evalEval x 0 = 0 := by
  rw [evalEval_polynomialY];simp [towerW,Xcurve,model]

omit [DecidableEq K] [(Xcurve s D).IsElliptic] in
include label in
theorem root_twice :
    ((Xcurve r D)⁄K).torsionCoeffBaseChange ι 2
      ((Xcurve r D).torsionCoeffBaseChange τ 2 (globalLabel h hg)) =
      (towerW r D K L).twoTorsionCoeff (tower_root K r D hu) (tower_y K r D _) := by
  apply Subtype.ext
  rw [((Xcurve r D)⁄K).coe_torsionCoeffBaseChange ι,(Xcurve r D).coe_torsionCoeffBaseChange τ,
    coe_twoTorsionCoeff,basePointCoeff_some]
  simp only [globalLabel,pointAt]
  erw [(Xcurve r D).pointCoeffBaseChange_pointCoeffEquiv_some τ,
    ((Xcurve r D)⁄K).pointCoeffBaseChange_pointCoeffEquiv_some ι]
  apply congrArg (towerW r D K L).pointCoeffEquiv
  erw [Point.some.injEq]
  change ι (τ (targetX r D g)) = algebraMap L (SeparableClosure L) (targetX r D u) ∧
      ι (τ 0) = algebraMap L (SeparableClosure L) 0
  simp only [targetX,map_add,map_mul,map_ratCast,map_intCast,map_natCast,map_pow,map_ofNat,
    label,map_zero,and_true]

omit [DecidableEq K] [DecidableEq L] [CharZero K] [CharZero L] in
theorem label_match {j : Closure} (hj : j^2 = 5) :
    matchTwo h k hg (globalLabel h hj) = globalLabel k hj := by
  have a {i : Row} [(Xcurve i D).IsElliptic] (t : Good i D) :
      intoFour _ (globalLabel t hj) = (rad_data t hj).lift4 + (rad_data t hj).lift4 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add]
    change (Xcurve i D).pointCoeffEquiv (pointAt _) = (Xcurve i D).pointCoeffEquiv
      (rad_data t hj).liftPoint + (Xcurve i D).pointCoeffEquiv (rad_data t hj).liftPoint
    rw [← map_add,(rad_data t hj).twice_lift]
    apply congrArg (Xcurve i D).pointCoeffEquiv
    unfold pointAt
    erw [Point.some.injEq]
    exact ⟨(first_sq i D hj).symm,rfl⟩
  apply intoFour_inj
  change intoFour _ (restrictTwo (matchFour h k hg) _) = _
  rw [restriction,a,a,map_add,matchBoth h k hg hj]

abbrev towerRead (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] (hu : u^2 = 5) :=
  extensionTest (W := (Xcurve r D)⁄K) ι (tower_root K r D hu) (tower_y K r D _)

omit [DecidableEq K] in
theorem tower_carry {j : Closure} (hj : j^2 = 5)
    (tag : ι (τ j) = algebraMap L (SeparableClosure L) u) (z : XH r D K) :
    towerRead ι s D hu (carry h k hg τ z) = towerRead ι r D hu z := by
  refine tower_test ι _ _ _ _ _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective _
    (root_twice ι h hj τ hu tag) ?_ z
  rw [atMap_base,label_match h k hg hj]
  exact root_twice ι k hj τ hu tag
end
end CasselsRelations.Arith
