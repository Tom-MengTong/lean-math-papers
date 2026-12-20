module

public import CasselsArithmetic.ThetaFactor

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

def Weil (u : IsUnit (m : K)) : Prop := ∀ x y, A.c x y - A.c y x =
  kummerCoeffInclHom K m (W.torsionCoeffWeilPairing m u x y)

def obstruction (a : Z1 G M) : Br K := unitsRepH2Equiv K (A.factor a)

theorem polar (e : A.Weil u) (a b : Z1 G M) :
    A.obstruction (a+b) = A.obstruction a + A.obstruction b +
      W.torsionWeilBrauerPairing m u b a := by
  rw [WeierstrassCurve.torsionWeilBrauerPairing_apply,h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2,
      WeierstrassCurve.torsionH1WeilPairing_eq_explicitCup11,explicitCup11_mk,explicitCoeff2_mk]
  unfold obstruction
  rw [← map_add,← map_add, AddEquiv.apply_eq_iff_eq]
  have aux (x y z w : H2 G U) : x - y - z - w = 0 → x = y + z + w :=
    fun e => by rw [← sub_eq_zero,show x - (y+z+w) = x-y-z-w by abel];exact e
  apply aux
  change (H2pi G U (A.factor (a+b)) - H2pi G U (A.factor a) - H2pi G U (A.factor b) -
    H2pi G U _) = 0
  erw [← map_sub (H2pi G U),QuotientAddGroup.mk'_apply,H2pi_eq_zero_iff,mem_B2_iff']
  refine ⟨fun g => -A.c (a.val g) (b.val g),?_,fun g h => ?_⟩
  · exact ((continuous_of_discreteTopology (f:=fun p : M × M => A.c p.1 p.2)).comp
      ((mem_Z1_iff.mp a.property).1.prodMk (mem_Z1_iff.mp b.property).1)).neg
  simp only [AddSubgroup.coe_sub,Pi.sub_apply]
  erw [cocyclesMap2_apply]
  change g • (-A.c (a.val h) (b.val h)) - -A.c (a.val (g*h)) (b.val (g*h)) +
    -A.c (a.val g) (b.val g) =
    A.c (a.val g+b.val g) (g • (a.val h+b.val h)) - A.c (a.val g) (g • a.val h) -
      A.c (b.val g) (g • b.val h) - kummerCoeffInclHom K m
        (W.torsionCoeffWeilPairing m u (b.val g) (g • a.val h))
  rw [← e,smul_add,A.exchange,smul_neg,← A.equiv,(mem_Z1_iff.mp a.property).2,
    (mem_Z1_iff.mp b.property).2,add_comm (g • a.val h),add_comm (g • b.val h)]
  abel

theorem point_zero (a : Z1 G M) (P : W.PointCoeff)
    (e : ∀ g : G, (a.val g).val = g • P - P) : A.obstruction a = 0 := by
  rw [obstruction,map_eq_zero_iff _ (unitsRepH2Equiv K).injective,H2pi_eq_zero_iff,mem_B2_iff']
  refine ⟨fun g => A.w (a.val g) (-(g • P)),?_,fun g h => ?_⟩
  · exact (continuous_of_discreteTopology (f:=fun p : M × W.PointCoeff => A.w p.1 p.2)).comp
      ((mem_Z1_iff.mp a.property).1.prodMk (continuous_id.smul continuous_const).neg)
  change g • A.w (a.val h) (-(h • P)) - A.w (a.val (g*h)) (-((g*h) • P)) +
    A.w (a.val g) (-(g • P)) = A.w (a.val g) (g • a.val h).val
  have r := A.act (a.val g) (g • a.val h) (-((g*h) • P))
  rw [add_comm (a.val g),← (mem_Z1_iff.mp a.property).2,show (g • a.val h).val +
    -((g*h) • P) = -(g • P) by rw [coe_smul_torsionCoeff,e,smul_sub,mul_smul];abel,
    mul_smul,← smul_neg,A.gal] at r
  rw [smul_neg] at r
  rw [mul_smul]
  exact (by rw [eq_sub_of_add_eq r];abel)

end ThetaWeight

end
end CasselsRelations.Arith
