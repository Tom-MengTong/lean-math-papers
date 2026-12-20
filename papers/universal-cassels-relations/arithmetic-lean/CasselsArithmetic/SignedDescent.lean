module

public import CasselsArithmetic.SignedSum

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ


set_option maxHeartbeats 1200000
theorem projected (x : S)
    (p : x ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range) :
    form ψ τ d x = 0 := by
  obtain ⟨u,rfl⟩ := p
  have r : Represents ψ τ u.val (0 : Errors ψ) := by
    have m := (W.mem_selmerGroup_iff (L := Loc) τ ψ.degree).mp u.property
    intro v
    exact (map_zero (kernelClass (ψ.baseChange (Loc v)))).trans (((W.mem_shafarevichTateGroup_iff (L := Loc) τ).mp m v).symm)
  apply AddMonoidHom.ext
  intro y
  change row ψ τ d _ y = 0
  rw [symmetry,← evaluate ψ τ d (ψ.coe_selmerGroupTorsionToDual (L := Loc) τ u).symm
    r (zero_real ψ τ d (a := 0) rfl y)]
  have q : tupleClass ψ 0 = 0 := by funext v; exact map_zero (QuotientAddGroup.mk' (ψ.baseChange (Loc v)).kummerMap.range)
  rw [q,map_zero]
  simp

theorem descent :
    ∃! B : ShaDefect ψ τ d →+ ShaDefect ψ τ d →+ ZMod 2,
      ∀ x y, B (obstruction ψ τ d x) (obstruction ψ τ d y) = form ψ τ d x y :=
  @pair_descends ↥(ψ.dual.selmerGroup (L := Loc) τ) (ShaDefect ψ τ d) (ZMod 2)
    inferInstance inferInstance inferInstance (obstruction ψ τ d) (obstruction_onto ψ τ d)
    (form ψ τ d) (symmetry ψ τ d)
    fun x h => projected ψ τ d x ((obstruction_exact ψ τ d x).mp h)

theorem congruent {x y u v : S}
    (e : ψ.dual.selmerShaMap (L := Loc) τ u = ψ.dual.selmerShaMap (L := Loc) τ x)
    (f : ψ.dual.selmerShaMap (L := Loc) τ v = ψ.dual.selmerShaMap (L := Loc) τ y) :
    form ψ τ d u v = form ψ τ d x y := by
  obtain ⟨B,h⟩ := (descent ψ τ d).exists
  let q := QuotientAddGroup.mk' (shaPush ψ τ d).range
  rw [← h,← h,show obstruction ψ τ d u = obstruction ψ τ d x from congrArg q e,
    show obstruction ψ τ d v = obstruction ψ τ d y from congrArg q f]

end Signed
end
end CasselsRelations.Arith
