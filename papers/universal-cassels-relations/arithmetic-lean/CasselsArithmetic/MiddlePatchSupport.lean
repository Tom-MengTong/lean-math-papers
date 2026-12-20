module

public import CasselsArithmetic.LiftFourExact
public import CasselsArithmetic.ExactSumLaw
public import CasselsArithmetic.ExactSumAdd
public import CasselsArithmetic.SymmetricWeil

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MiddlePatch
open Primes CasselsRelations.Frame Plane LiftFour Filter
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "Sq" => W.selmerGroup (L := Loc) τ 2
local notation "Sm" => ψ.selmerGroup (L := Loc) τ
local notation "Sp" => ψ.dual.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

open Delta
variable (W) in
def spread (τ : Places) (z : Coh W 2) : Errors W := fun i => W.torsionRes (τ i) 2 z

theorem good_spread (z : Coh W 2) :
    Restricted (spread W τ z) := by
  filter_upwards [cofinite_kummer W (by decide : (2:ℕ) ≠ 0) z] with p hp
  exact hp (τ (fp p))

theorem reciprocal (z : Coh W 2) :
    Orthogonal τ (spread W τ z) := by
  intro y
  let w := W.torsionWeilBrauerPairing 2 (two_unit ℚ) z y.val
  have eq : cups W τ (spread W τ z) y.val = ExactSum.base w := by
    funext v
    exact (W.brBaseChange_torsionWeilBrauerPairing 2 (two_unit ℚ) (τ v) z y.val).symm
  rw [eq]
  exact ExactSum.all w (W.nsmul_torsionWeilBrauerPairing 2 (two_unit ℚ) z y.val)

theorem finite_cups (w : Errors W) (hw : Restricted w) (y : Sq) :
    Function.HasFiniteSupport (MS.finiteInv (cups W τ w y.val)) := by
  have a := (W.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L := Loc)
    τ (two_unit ℚ)).mp y.property
  apply (eventually_cofinite.mp hw).subset
  intro p hp e
  exact hp ((ExactSum.finite_zero _ p).mpr
    (weil_kummer_zero _ 2 (two_unit _) e (a (fp p))))

theorem remove_global (w : Errors W) (f : Restricted w) (k : Orthogonal τ w)
    (z : Coh W 2) :
    Restricted (w - spread W τ z) ∧ Orthogonal τ (w - spread W τ z) := by
  have h : Restricted (w - spread W τ z) := by
    filter_upwards [f,good_spread τ z] with p hp hq
    exact AddSubgroup.sub_mem _ hp hq
  refine ⟨h,fun y => ?_⟩
  have e : cups W τ (w - spread W τ z) y.val + cups W τ (spread W τ z) y.val =
      cups W τ w y.val := by
    funext v
    simp only [cups,Pi.add_apply,Pi.sub_apply,map_sub,AddMonoidHom.sub_apply,sub_add_cancel]
  have u := ExactSum.total_add (finite_cups τ _ h y) (finite_cups τ _ (good_spread τ z) y)
  rw [e,k y,reciprocal τ z y,add_zero] at u
  exact u.symm

end MiddlePatch
end
end CasselsRelations.Arith
