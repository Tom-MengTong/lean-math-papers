module

public import CasselsArithmetic.DeltaLift
public import CasselsArithmetic.FourRecover

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "C" => Z1 G (X.TorsionCoeff 2)
variable {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}

variable (m : Mark X Y)

def point (x : C) : Prop :=
  ∃ P : Y.PointCoeff, ∀ g : G, (m.two (x.val g)).val = g • P - P

theorem lower (a : Lift x) (e : a.onCurve m) : point m x := by
  obtain ⟨P,t⟩ := e
  refine ⟨(2:ℕ) • P,fun g => ?_⟩
  have h : (2:ℕ) • m.f (a.a.val g) = up Y (m.two (x.val g)) := by
    rw [← map_nsmul,a.twice,m.on_two]
  have j := congrArg Subtype.val h
  rw [AddSubgroup.coe_nsmul,t,smul_sub,smul_comm (2:ℕ)] at j
  exact j.symm

theorem on_curve_sub (a b : Lift x) (e : a.onCurve m) (d : b.onCurve m) :
    point m (diff a b) := by
  obtain ⟨P,t⟩ := e
  obtain ⟨Q,r⟩ := d
  refine ⟨Q-P,fun g => ?_⟩
  change (m.f (up X ((diff a b).val g))).val = _
  rw [diff_eq,map_sub,AddSubgroup.coe_sub,t,r,smul_sub]
  abel

/-- Retain the prescribed division point, including its full eight-torsion
coordinate when the starting point is two-torsion. -/
theorem lift_at (P : Y.PointCoeff)
    (two : ∀ g : G, (2:ℕ) • (g • P - P) = (m.two (x.val g)).val) :
    ∃ a : Lift x, ∀ g : G, (m.f (a.a.val g)).val = g • P - P := by
  let i := (AddSubgroup.torsionBy Y.PointCoeff ((4:ℕ):ℤ)).subtype.comp m.f.toAddMonoidHom
  have val (z) : i z = (m.f z).val := rfl
  have inj' : Function.Injective i := fun _ _ h => m.f.injective (Subtype.ext h)
  have sm (g : G) (z) : i (g • z) = g • i z := by rw [val,m.act,coe_smul_torsionCoeff,val]
  have mem (g : G) : g • P - P ∈ i.range := by
    have kill : (4:ℕ) • (g • P - P) = 0 := by
      rw [show (4:ℕ) = 2*2 by rfl,mul_smul,two]
      exact AddSubgroup.torsionBy.nsmul_iff.mp (m.two (x.val g)).property
    let b : Y.TorsionCoeff 4 := ⟨_,AddSubgroup.torsionBy.nsmul_iff.mpr kill⟩
    exact ⟨m.f.symm b, by rw [val,AddEquiv.apply_symm_apply]⟩
  obtain ⟨a,h⟩ := MS.coef_Z1 (W := Y) i inj' sm (fun g : G => g • P - P)
    ((continuous_id.smul continuous_const).sub continuous_const)
    (by intro g k;rw [mul_smul,smul_sub];abel) mem
  have twice (g : G) : (2:ℕ) • a.val g = up X (x.val g) := by
    apply inj'
    rw [map_nsmul,h,two]
    rfl
  exact ⟨⟨a,twice⟩,h⟩

variable [CharZero K] [Y.IsElliptic]

theorem exists_lift (e : point m x) : ∃ a : Lift x, a.onCurve m := by
  obtain ⟨Q,t⟩ := e
  obtain ⟨P,p⟩ := (Y.kummerShortExact 2 (two_unit K)).proj_surjective Q
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply] at p
  have two (g : G) : (2:ℕ) • (g • P - P) = (m.two (x.val g)).val := by
    rw [smul_sub,smul_comm (2:ℕ),p,t]
  obtain ⟨a,h⟩ := lift_at m P two
  exact ⟨a,P,h⟩

theorem point_iff [DecidableEq K] (x : C) :
    point m x ↔ explicitCoeff1 _ _ m.two continuous_of_discreteTopology (H1pi _ _ x) ∈
      (Y.kummerMap 2 (two_unit K)).range := by
  rw [WeierstrassCurve.range_kummerMap,AddMonoidHom.mem_ker,QuotientAddGroup.mk'_apply,
    explicitCoeff1_mk,explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff]
  constructor
  · rintro ⟨P,h⟩
    refine ⟨P,fun g => ?_⟩
    erw [cocyclesMap1_apply,WeierstrassCurve.torsionCoeffIncl_apply,cocyclesMap1_apply]
    exact (h g).symm
  · rintro ⟨P,h⟩
    refine ⟨P,fun g => ?_⟩
    have e := h g
    erw [cocyclesMap1_apply,WeierstrassCurve.torsionCoeffIncl_apply,cocyclesMap1_apply] at e
    exact e.symm

end Delta
end
end CasselsRelations.Arith
