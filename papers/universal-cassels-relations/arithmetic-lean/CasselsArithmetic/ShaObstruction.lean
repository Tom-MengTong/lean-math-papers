module

public import CasselsArithmetic.ShaPush
public import CasselsArithmetic.Defect

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

/-- Sha(V)[ψ̂] / ψ Sha(W)[2]. Neither Sha is assumed finite. -/
abbrev ShaDefect (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) :=
  ψ.dual.shafarevichTateGroupKer (L := Loc) τ ⧸ (shaPush ψ τ d).range

def obstruction (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) :
    ψ.dual.selmerGroup (L := Loc) τ →+ ShaDefect ψ τ d :=
  (mk' (shaPush ψ τ d).range).comp (ψ.dual.selmerShaMap (L := Loc) τ)

theorem obstruction_exact :
    Function.Exact (ψ.selmerGroupTorsionToDual (L := Loc) τ) (obstruction ψ τ d) :=
  square_defect _ _ _ (W.selmerShaMap (L := Loc) τ ψ.degree) (push_square ψ τ d)
    (W.selmerShaMap_surjective (L := Loc) τ (by rw [d];exact two_unit ℚ))
    (dual_kummer_lifts ψ τ d)

theorem obstruction_onto : Function.Surjective (obstruction ψ τ d) := by
  intro y
  refine induction_on y fun z => ?_
  obtain ⟨x,rfl⟩ := ψ.dual.selmerShaMap_surjective (L := Loc) τ z
  exact ⟨x,rfl⟩

theorem defect_two (z : ShaDefect ψ τ d) : (2:ℕ) • z = 0 := by
  refine induction_on z fun y => ?_
  have n : (2:ℕ) • y = 0 := by
    apply Subtype.ext
    have m := (le_of_eq (ψ.dual.shafarevichTateGroupKer_eq_ker_shafarevichTateMap (L := Loc) τ)) y.property
    have t := (ofIsogeny ψ.dual).ker_shafarevichTateMap_le_torsionBy (L := Loc) τ m
    have e := AddSubgroup.torsionBy.nsmul_iff.mp t
    rw [Isogeny.Hom.degree_ofIsogeny,ψ.degree_dual,d] at e
    exact e
  exact (map_nsmul (mk' (shaPush ψ τ d).range) 2 y).symm.trans (by rw [n,map_zero])

variable {T : W.toAffine.Point} (t : OnlyTwo (W := W) T)

abbrev reducedJ (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {T : W.toAffine.Point} (t : OnlyTwo (W := W) T) :=
  pureProjection (ψ.selmerGroupTorsionToDual (L := Loc) τ)
    (middle ψ (L := Loc) τ d T) (middle_twice ψ (L := Loc) τ d t)

set_option maxHeartbeats 650000 in
abbrev pureObstruction (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {T : W.toAffine.Point} (t : OnlyTwo (W := W) T) :=
  factorDefect (C := ShaDefect ψ τ d) (ψ.selmerGroupTorsionToDual (L := Loc) τ) (obstruction ψ τ d)
    (middle ψ (L := Loc) τ d T) (middle_twice ψ (L := Loc) τ d t) (obstruction_exact ψ τ d)

set_option maxHeartbeats 700000 in
theorem pure_obstruction_exact : Function.Exact (reducedJ ψ τ d t) (pureObstruction ψ τ d t) :=
  factor_exact (C := ShaDefect ψ τ d) (ψ.selmerGroupTorsionToDual (L := Loc) τ) (obstruction ψ τ d)
    (middle ψ (L := Loc) τ d T) (middle_twice ψ (L := Loc) τ d t) (obstruction_exact ψ τ d)

set_option maxHeartbeats 700000 in
theorem pure_obstruction_onto : Function.Surjective (pureObstruction ψ τ d t) :=
  factor_onto (C := ShaDefect ψ τ d) (ψ.selmerGroupTorsionToDual (L := Loc) τ) (obstruction ψ τ d)
    (middle ψ (L := Loc) τ d T) (middle_twice ψ (L := Loc) τ d t) (obstruction_exact ψ τ d) (obstruction_onto ψ τ d)

end
end CasselsRelations.Arith
