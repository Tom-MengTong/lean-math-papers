module

public import CasselsArithmetic.ThetaGlobal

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

/-- Scalar of a lifted translation on the homogeneous x-coordinate.
Units are written additively. The value at O normalizes the lifts. -/
structure ThetaWeight (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) where
  w : W.TorsionCoeff m → W.PointCoeff → UnitsCoeff K
  origin : ∀ x, w x 0 = 0
  neg : ∀ x P, w x (-P) = w x P
  gal : ∀ (g : G) x P, w (g • x) (g • P) = g • w x P
  act : ∀ x y P, w x y.val + w (x+y) P = w x (y.val + P) + w y P

namespace ThetaWeight
variable (A : ThetaWeight W m)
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
end ThetaWeight

end
end CasselsRelations.Arith
