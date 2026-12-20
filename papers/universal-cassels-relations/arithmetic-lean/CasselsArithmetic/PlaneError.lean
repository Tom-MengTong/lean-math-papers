module

public import CasselsArithmetic.PlaneProjection
public import CasselsArithmetic.PlaneValue

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
variable {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic]
  {E : WeierstrassCurve ℚ} [E.IsElliptic]
  (h : Good r D) (ψ : Isogeny (Xcurve r D).toAffine E.toAffine) (d : ψ.degree = 2)
  (τ : Places)
  (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
  (j : Function.Bijective ξ)
local notation "X" => Xcurve r D
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ

include h j in
theorem projection (z : rawMiddle ψ) (x : S) :
    tests (markedTest r D) (idx X d z) = readSel ψ.dual τ ξ x ↔ rawOut ψ z = x.val := by
  rw [marked_projection ψ d (originX r D) (originY r D) (kills_mark ψ d h.only_two.2) ξ j,
    readSel,AddMonoidHom.comp_apply,AddSubgroup.coe_subtype]
  exact (explicitCoeff1_bijective _ _ j).injective.eq_iff

def err (ψ : Isogeny (Xcurve r D).toAffine E.toAffine) (d : ψ.degree = 2)
    (i : Place) (a : rawKernel (ψ.baseChange (Loc i))) : Coh (X⁄(Loc i)) 2 :=
  idx (X⁄(Loc i)) ((local_degree ψ _).trans d)
    (explicitCoeff1 _ _ (ψ.baseChange (Loc i)).kerCoeffToTorsionCoeff
      continuous_of_discreteTopology a)

include h in
theorem error_range (i : Place) (u : Coh (X⁄(Loc i)) 2) :
    readT (-2*coeffA r D) (coeffT r D) (Loc i) u = 0 ↔
      ∃ a, err ψ d i a = u :=
  test_range (ψ.baseChange (Loc i)) ((local_degree ψ _).trans d) marked_smooth marked_y
    (killed_over (a := -2*coeffA r D) (b := coeffT r D) ψ (Loc i) d h.only_two.2) u

theorem kummer (i : Place) (z : rawMiddle ψ) (a : rawKernel (ψ.baseChange (Loc i))) :
    (X).torsionRes (τ i) 2 (idx X d z) - err ψ d i a ∈ (ordMap X (Loc i)).range ↔
    middleRes ψ (τ i) z - explicitCoeff1 _ _ (ψ.baseChange (Loc i)).kerCoeffToTorsionCoeff
      continuous_of_discreteTopology a ∈
      ((X⁄(Loc i)).kummerMap (ψ.baseChange (Loc i)).degree (placeUnit ψ d i)).range := by
  rw [idx_loc,err,← map_sub]
  exact idx_kummer _ _ _

theorem cup (i : Place) (w : rawMiddle ψ) (a : rawKernel (ψ.baseChange (Loc i))) :
    (X⁄(Loc i)).torsionWeilBrauerPairing 2 (two_unit (Loc i)) (err ψ d i a)
      ((X).torsionRes (τ i) 2 (idx X d w)) =
    (ψ.baseChange (Loc i)).kerWeilBrauerPairing (placeUnit ψ d i) a
      (rightRes ψ (τ i) (rawOut ψ w)) := by
  rw [idx_loc,err,middle_out,
    (ψ.baseChange (Loc i)).kerWeilBrauerPairing_explicitCoeff1_torsionCoeffToDualKerCoeff]
  exact idx_cup _ _ _ _

end Plane
end
end CasselsRelations.Arith
