import ZUReg
import ZUAdjust

/-! One axis of a split cubic, in geometric coordinates. Build the
correction from its norm point before choosing any local Kummer lift. -/
noncomputable section
open TauCeti ContCohomology WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith
open Classical
namespace FourSelmer.Bridge
open Mixed Delta
variable {K : Type} [Field K] {X : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K
local notation "V" => X.TorsionCoeff 2

structure Face (T : V) (e : L) : Prop where
  ns : (X⁄(SeparableClosure K)).toAffine.Nonsingular e 0
  dy : (X⁄(SeparableClosure K)).toAffine.polynomialY.evalEval e 0 = 0
  coord : T.val = X.pointCoeffEquiv (.some _ _ ns)
  fixed : ∀ g : G, g e = e

variable {T U : X.TorsionCoeff 2} {e i : SeparableClosure K}
theorem Face.nz (t : Face T e) : T ≠ 0 := by
  intro eq
  have d := t.coord
  exact Point.some_ne_zero t.ns (X.pointCoeffEquiv.injective (d.symm.trans ((congrArg Subtype.val eq).trans (map_zero _).symm)))

theorem Face.ne (t : Face T e) (u : Face U i) (p : e ≠ i) : T ≠ U := by
  intro eq
  exact p (Point.some.inj (X.pointCoeffEquiv.injective
    (t.coord.symm.trans ((congrArg Subtype.val eq).trans u.coord)))).1

theorem Face.invariant (t : Face T e) (g : G) : g • T = T := by
  apply Subtype.ext
  rw [coe_smul_torsionCoeff,t.coord,smul_pointCoeffEquiv,Point.map_some]
  apply congrArg X.pointCoeffEquiv
  rw [Point.some.injEq]
  exact ⟨t.fixed _,map_zero _⟩

structure NormDatum (s n a b : L) : Prop where
  first : ∀ g : G, g a = a
  second : ∀ g : G, g b = b
  norm : a^2-s^2*b^2 = n

variable [CharZero K] [X.IsElliptic]
variable {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)} {A : CharBit K}
    {s a b : SeparableClosure K} {H : X.TorsionCoeff 4}

theorem one_axis (t : Face T e) (u : Face U i) (k : i ≠ e)
    (m : Controlled A s) (N : NormDatum s (i-e) a b)
    (p : ∀ g : G, x.val g = select T (A.bit g))
    (q : (2:ℕ) • H = up X T) :
    ∃ c : G → Bit, Continuous c ∧
      (∀ g h, c h - c (g*h) + c g = test u.nz (boundary (raise A p q) g h)) ∧
      ∀ g : G, A.bit g = 0 → Sees (K:=K) g (gamma s a b (i-e)) (c g) := by
  have r := motion_read u.nz u.ns u.dy t.ns u.coord t.coord u.fixed q t.invariant
  obtain ⟨c,cc,d,w⟩ := coeff A m N.norm (sub_ne_zero.mpr k) N.first N.second
    (fun g => by rw [map_sub,u.fixed,t.fixed]) _ r
  refine ⟨c,cc,fun g h => ?_,w⟩
  rw [carry_test A p q t.invariant _ (test_ne u.nz t.nz (t.ne u (Ne.symm k)))]
  exact d g h

#print axioms one_axis
end FourSelmer.Bridge
