module

public import CasselsArithmetic.MiddlePatchSupport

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

/-- Work modulo the actual Kummer images, with no preferred local sections. -/
def Same (w u : Errors W) := ∀ i, w i - u i ∈ (ordMap W (Loc i)).range

theorem replace (w u : Errors W) (e : Same w u)
    (f : Restricted w) (k : Orthogonal τ w) :
    Restricted u ∧ Orthogonal τ u := by
  constructor
  · filter_upwards [f] with p hp
    have a := (ordMap W (Loc (fp p))).range.sub_mem hp (e (fp p))
    rwa [sub_sub_cancel] at a
  intro y
  have m := (W.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap
    (L := Loc) τ (two_unit ℚ)).mp y.property
  have eq : cups W τ w y.val = cups W τ u y.val := by
    funext i
    have z := weil_kummer_zero _ 2 (two_unit _) (e i) (m i)
    rw [map_sub,AddMonoidHom.sub_apply,sub_eq_zero] at z
    exact z
  rw [← eq]
  exact k y

theorem finish (w u : Errors W) (x : Coh W 2) (e : Same (w - spread W τ x) u)
    (h : Global τ u) : Global τ w := by
  obtain ⟨y,hy⟩ := h
  refine ⟨x+y,fun i => ?_⟩
  have m := (ordMap W (Loc i)).range.add_mem (e i) (hy i)
  rw [Pi.sub_apply,spread,sub_add_sub_cancel,sub_sub] at m
  rwa [map_add]

end MiddlePatch
end
end CasselsRelations.Arith
