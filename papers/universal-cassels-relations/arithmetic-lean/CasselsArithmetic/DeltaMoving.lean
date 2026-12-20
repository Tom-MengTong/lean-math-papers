module

public import CasselsArithmetic.DeltaEight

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

variable {m : Mark X Y} {n : Mark X Z} (M : Eight m) (N : Eight n)

def half (P : X.TorsionCoeff 8) : X.TorsionCoeff 4 :=
  ⟨(2:ℕ) • P.val,AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [← mul_smul];exact AddSubgroup.torsionBy.nsmul_iff.mp P.property)⟩

def Projects (P : X.TorsionCoeff 8) (x : C) : Prop :=
  ∀ g : G, g • half P - half P = up X (x.val g)

/-- The label [4]P is fixed, so [2]P gives a two-Kummer cocycle. -/
theorem tame_input (P : X.TorsionCoeff 8)
    (fixed : ∀ g : G, g • ((4:ℕ) • P) = (4:ℕ) • P) :
    ∃ x, Projects P x := by
  let i := (AddSubgroup.torsionBy X.PointCoeff ((2:ℕ):ℤ)).subtype
  let Q := (half P).val
  have mem (g : G) : g • Q - Q ∈ i.range := by
    have t : (2:ℕ) • Q = ((4:ℕ) • P).val := by
      change (2:ℕ) • ((2:ℕ) • P.val) = _
      rw [← mul_smul,AddSubgroup.coe_nsmul];rfl
    have k : (2:ℕ) • (g • Q - Q) = 0 := by
      rw [smul_sub,smul_comm (2:ℕ),t,← coe_smul_torsionCoeff,fixed,sub_self]
    exact ⟨⟨_,AddSubgroup.torsionBy.nsmul_iff.mpr k⟩,rfl⟩
  obtain ⟨b,h⟩ := MS.coef_Z1 (W := X) i (fun _ _ e => Subtype.ext e)
    (fun g z => coe_smul_torsionCoeff _ _ _) (fun g : G => g • Q - Q)
    ((continuous_id.smul continuous_const).sub continuous_const)
    (by intro g k;rw [mul_smul,smul_sub];abel) mem
  refine ⟨b,fun g => Subtype.ext ?_⟩
  rw [AddSubgroup.coe_sub,coe_smul_torsionCoeff]
  exact (h g).symm

theorem eighth_lift {P : X.TorsionCoeff 8} (e : Projects P x) :
    ∃ a : Lift x, a.onCurve m ∧ ∀ g : G,
      inc X (a.a.val g) = M.action g P - P := by
  have q : (2:ℕ) • (M.A P).val = (m.f (half P)).val := by
    rw [← AddSubgroup.coe_nsmul,← map_nsmul,
      show (2:ℕ) • P = inc X (half P) from rfl,M.base]
    rfl
  have t (g : G) : (2:ℕ) • (g • (M.A P).val - (M.A P).val) = (m.two (x.val g)).val := by
    rw [smul_sub,smul_comm (2:ℕ),q,← coe_smul_torsionCoeff,← m.act,
      ← AddSubgroup.coe_sub,← map_sub,e]
    rfl
  obtain ⟨a,j⟩ := lift_at m _ t
  refine ⟨a,⟨_,j⟩,fun g => ?_⟩
  apply M.A.injective
  rw [M.base,map_sub,show M.A (M.action g P) = g • M.A P from M.A.apply_symm_apply _]
  apply Subtype.ext
  rw [AddSubgroup.coe_sub,coe_smul_torsionCoeff]
  exact j g

theorem moving_diff {P : X.TorsionCoeff 8} (e : Projects P x) :
    ∃ a b : Lift x, a.onCurve m ∧ b.onCurve n ∧
      ∀ g : G, (diff a b).val g = bit M N g P := by
  obtain ⟨a,u,i⟩ := eighth_lift M e
  obtain ⟨b,v,j⟩ := eighth_lift N e
  refine ⟨a,b,u,v,fun g => inj X (inc_inj X ?_)⟩
  rw [read_bit,diff_eq,map_sub,i,j,sub_sub_sub_cancel_right]
  rfl

end Delta
end
end CasselsRelations.Arith
