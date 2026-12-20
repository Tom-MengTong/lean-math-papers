module

public import CasselsArithmetic.ThetaClass

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
variable {K : Type} [Field K] {W : WeierstrassCurve K} [W.IsElliptic]
  {m : ℕ} {u : IsUnit (m : K)}
local notation "G" => AbsoluteGaloisGroup K
local notation "M" => W.TorsionCoeff m
local notation "U" => UnitsCoeff K

namespace ThetaWeight
variable (A : ThetaWeight W m)

theorem fixed_weight (x : M) (P : W.PointCoeff) (h : x.val = 0 ∨ x.val = -((2:ℕ) • P))
    (z : M) : A.c z x + A.w (z+x) P = A.w z P + A.w x P := by
  rw [c,A.act]
  rcases h with h|h
  · rw [h,zero_add]
  · rw [h,two_smul,neg_add_rev,add_assoc,neg_add_cancel,add_zero,A.neg]

theorem half_step (a : Z1 G M) (b : Z1 G M) (P : W.PointCoeff)
    (e : ∀ g : G, (b.val g).val = g • P - P)
    (r : ∀ g h : G, (g • a.val h).val = 0 ∨ (g • a.val h).val = -((2:ℕ) • P))
    (g h : G) :
    g • A.w (a.val h) P - A.w (a.val (g*h)) P + A.w (a.val g) P =
      A.c (a.val g) (g • a.val h) - (A.c (b.val g) (g • a.val h) -
        A.c (g • a.val h) (b.val g)) := by
  have hx := A.fixed_weight _ P (r g h) (a.val g)
  have hz := A.fixed_weight _ P (r g h) (b.val g)
  have hy := A.act (g • a.val h) (b.val g) P
  change A.c (g • a.val h) (b.val g) + _ = _ at hy
  rw [e,sub_add_cancel,A.gal,add_comm (g • a.val h)] at hy
  rw [(mem_Z1_iff.mp a.property).2,add_comm (g • a.val h),
    eq_sub_of_add_eq hx,eq_sub_of_add_eq hz,eq_sub_of_add_eq hy]
  abel

theorem half_formula (i : A.Weil u) (a b : Z1 G M) (P : W.PointCoeff)
    (e : ∀ g : G, (b.val g).val = g • P - P)
    (r : ∀ g h : G, (g • a.val h).val = 0 ∨ (g • a.val h).val = -((2:ℕ) • P)) :
    A.q (H1pi G M a) = W.torsionWeilBrauerPairing m u (H1pi G M b) (H1pi G M a) := by
  rw [A.q_mk i,WeierstrassCurve.torsionWeilBrauerPairing_apply,
      h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2,
      WeierstrassCurve.torsionH1WeilPairing_eq_explicitCup11,
      QuotientAddGroup.mk'_apply,QuotientAddGroup.mk'_apply,explicitCup11_mk,explicitCoeff2_mk]
  unfold obstruction
  rw [AddEquiv.apply_eq_iff_eq,← sub_eq_zero]
  change H2pi G U (A.factor a) - H2pi G U _ = 0
  erw [← map_sub (H2pi G U),QuotientAddGroup.mk'_apply,H2pi_eq_zero_iff,mem_B2_iff']
  refine ⟨fun g => A.w (a.val g) P,?_,fun g h => ?_⟩
  · exact (continuous_of_discreteTopology (f:=fun x : M => A.w x P)).comp
      (mem_Z1_iff.mp a.property).1
  simp only [AddSubgroup.coe_sub,Pi.sub_apply]
  erw [cocyclesMap2_apply]
  have k := A.half_step a b P e r g h
  rw [i] at k
  exact k
end ThetaWeight

end
end CasselsRelations.Arith
