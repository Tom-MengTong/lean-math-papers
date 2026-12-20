module

public import CasselsArithmetic.LiftSpace
public import CasselsArithmetic.ObstructionDual

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic]
    {V : WeierstrassCurve ℚ} [V.IsElliptic] (h : Good r D)
    (ψ : Isogeny (Xcurve r D).toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
    (i : Function.Bijective ξ)

include h i d in
theorem projection_character :
    ξ.comp ψ.torsionCoeffToDualKerCoeff =
      reindex (W := Xcurve r D) d (markedTest r D) := by
  ext1 z
  apply two_ext (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨y,hy,ey⟩ := reindex_eq (W := Xcurve r D) d (markedTest r D) z
  change ξ (ψ.torsionCoeffToDualKerCoeff z) = 0 ↔ _
  rw [← map_zero ξ,i.injective.eq_iff,map_zero,ey,markedTest,twoTorsionCharacter_eq_zero_iff,
    geometric_kernel (originX r D) ψ d (kills_mark ψ d h.only_two.2),hy]

theorem lift_reindex {n : ℕ} (e : n = 2) (y : ScalarH ℚ) :
    y ∈ liftSpace r D τ ↔ ∃ z : (Xcurve r D).selmerGroup (L := Loc) τ n,
      explicitCoeff1 _ _ (reindex (W := Xcurve r D) e (markedTest r D))
        continuous_of_discreteTopology z.val = y := by
  subst n
  rfl

include h i in
theorem projection_read (x : (Xcurve r D).selmerGroup (L := Loc) τ ψ.degree) :
    readSel ψ.dual τ ξ (ψ.selmerGroupTorsionToDual (L := Loc) τ x) =
      explicitCoeff1 _ _ (reindex (W := Xcurve r D) d (markedTest r D))
        continuous_of_discreteTopology x.val := by
  rw [readSel,AddMonoidHom.comp_apply,AddSubgroup.coe_subtype]
  erw [ψ.coe_selmerGroupTorsionToDual (L := Loc) τ]
  rw [← AddMonoidHom.comp_apply,← explicitCoeff1_comp]
  exact congrArg (fun χ : (Xcurve r D).TorsionCoeff ψ.degree →+[AbsoluteGaloisGroup ℚ]
    KummerCoeff ℚ 2 => explicitCoeff1 _ _ χ continuous_of_discreteTopology x.val)
    (projection_character h ψ d ξ i)

include h i in
theorem obstruction_test (x : ψ.dual.selmerGroup (L := Loc) τ) :
    obstruction ψ τ d x = 0 ↔ readSel ψ.dual τ ξ x ∈ liftSpace r D τ := by
  rw [obstruction_exact ψ τ d x,lift_reindex (r := r) (D := D) τ d]
  apply exists_congr
  intro z
  rw [← projection_read h ψ τ d ξ i, (readSel_inj ψ.dual τ ξ i).eq_iff]

end
end CasselsRelations.Arith
