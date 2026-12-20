module

public import CasselsArithmetic.QuartaFactor
public import CasselsArithmetic.QuarticMap
public import CasselsArithmetic.QuarticLaw
public import CasselsArithmetic.DeltaMark
public import CasselsArithmetic.XScalar

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quarta
open Delta
variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} [W.IsElliptic]
  (a : W.a₁ = 0) (b : W.a₃ = 0)
local notation "G" => AbsoluteGaloisGroup K
local notation "C" => SeparableClosure K
local notation "E" => (W⁄(SeparableClosure K))
local notation "M" => W.TorsionCoeff 2
local notation "A" => W.TorsionCoeff 4
local notation "U" => UnitsCoeff K
local notation "rP" => W.pointCoeffEquiv.symm
set_option maxHeartbeats 1600000

def liftVal (T P : W.PointCoeff) : C :=
  Quartic.weight E (rP T) (rP P)

omit [CharZero K] [W.IsElliptic] in
theorem killed (T : A) : (4:ℕ) • rP T.val = 0 := by
  rw [← map_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp T.property,map_zero]

omit [CharZero K] [W.IsElliptic] in
theorem lift_gal (g : G) (T P : W.PointCoeff) :
    liftVal (g • T) (g • P) = g (liftVal T P) := by
  let π := (rP).toAddMonoidHom.comp
    ((DistribMulAction.toAddMonoidEnd G W.PointCoeff g).comp W.pointCoeffEquiv.toAddMonoidHom)
  have act (p : (E).toAffine.Point) : π p = rP (g • W.pointCoeffEquiv p) := rfl
  have h (x y : C) (f : (E).toAffine.Nonsingular x y) :
      ∃ k, π (.some x y f) = .some (g x) (g y) k := by
    rw [act,pointCoeffEquiv_symm_smul,AddEquiv.symm_apply_apply,Point.map_some]
    exact ⟨_,rfl⟩
  unfold liftVal
  have e₂ : (E).a₂ = g (E).a₂ := (g.commutes W.a₂).symm
  have e₄ : (E).a₄ = g (E).a₄ := (g.commutes W.a₄).symm
  simpa only [act,AddEquiv.apply_symm_apply] using!
    (Quartic.transfer g.toRingEquiv.toRingHom π h e₂ e₄ (rP T) (rP P))

def build (a : W.a₁ = 0) (b : W.a₃ = 0) : Quarta W 4 where
  w T P := Additive.ofMul (Units.mk0 (liftVal T.val P)
    (Quartic.nonzero (by change algebraMap K C W.a₁ = 0;rw [a,map_zero])
      (by change algebraMap K C W.a₃ = 0;rw [b,map_zero]) _ _ (killed T)))
  origin T := by
    apply Additive.toMul.injective
    apply Units.ext
    change liftVal T.val 0 = 1
    unfold liftVal
    rw [map_zero,Quartic.origin]
  gal g T P := by
    apply Additive.toMul.injective
    apply Units.ext
    simp only [Additive.toMul_smul,AlgEquiv.smul_units_def,Units.coe_map,toMul_ofMul,
      Units.val_mk0,coe_smul_torsionCoeff]
    exact lift_gal g _ _
  act T S P := by
    apply Additive.toMul.injective
    apply Units.ext
    simp only [toMul_add,Units.val_mul,toMul_ofMul,Units.val_mk0,liftVal,
      AddSubgroup.coe_add,map_add]
    exact Quartic.law (by change algebraMap K C W.a₁ = 0;rw [a,map_zero])
      (by change algebraMap K C W.a₃ = 0;rw [b,map_zero]) _ _ _ (killed T) (killed S)

end Quarta
end
end CasselsRelations.Arith
