module

public import CasselsArithmetic.ThetaPolar

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
variable {K : Type} [Field K] {W : WeierstrassCurve K} [W.IsElliptic]
  {m : ℕ}
local notation "G" => AbsoluteGaloisGroup K
local notation "M" => W.TorsionCoeff m
local notation "U" => UnitsCoeff K

/-- Scalar of a lifted translation on the quartic embedding.
Units are written additively. The value at O normalizes the lifts. -/
structure Quarta (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) where
  w : W.TorsionCoeff m → W.PointCoeff → UnitsCoeff K
  origin : ∀ x, w x 0 = 0
  gal : ∀ (g : G) x P, w (g • x) (g • P) = g • w x P
  act : ∀ x y P, w x y.val + w (x+y) P = w x (y.val + P) + w y P

namespace Quarta
variable (A : Quarta W m)
def c (x y : M) : U := A.w x y.val

theorem assoc (x y z : M) : A.c x y + A.c (x+y) z = A.c x (y+z) + A.c y z :=
  A.act x y z.val

theorem equiv (g : G) (x y : M) : A.c (g • x) (g • y) = g • A.c x y := by
  exact A.gal g x y.val

def factor (a : Z1 G M) : Z2 G U :=
  ⟨fun p => A.c (a.val p.1) (p.1 • a.val p.2), by
    obtain ⟨h,e⟩ := mem_Z1_iff.mp a.property
    apply mem_Z2_iff.mpr
    constructor
    · exact (continuous_of_discreteTopology (f:=fun p : M × M => A.c p.1 p.2)).comp
        ((h.comp continuous_fst).prodMk (continuous_fst.smul (h.comp continuous_snd)))
    intro g h k
    dsimp only
    rw [e g h,e h k,← equiv,mul_smul,add_comm (g • a.val h),add_comm (h • a.val k),
      smul_add,add_comm (A.c _ _) (A.c _ _),A.assoc,add_comm (A.c _ _) (A.c _ _)]⟩

theorem exchange (x y z t : M) :
    A.c (x+y) (z+t) - A.c x z - A.c y t - (A.c y z - A.c z y) =
      -(A.c z t - A.c (x+z) (y+t) + A.c x y) := by
  have h := A.assoc x y (z+t)
  have k := A.assoc x z (y+t)
  rw [show y+(z+t) = z+(y+t) by abel] at h
  have b := A.assoc z y t
  rw [add_comm z y] at b
  rw [show A.c (x+y) (z+t) = _ from eq_sub_of_add_eq' h,
      show A.c (x+z) (y+t) = _ from eq_sub_of_add_eq' k,
      show A.c y (z+t) = _ from eq_sub_of_add_eq (A.assoc y z t).symm,
      show A.c z (y+t) = _ from eq_sub_of_add_eq b.symm]
  abel
def obstruction (a : Z1 G M) : Br K := unitsRepH2Equiv K (A.factor a)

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

end Quarta
end
end CasselsRelations.Arith
