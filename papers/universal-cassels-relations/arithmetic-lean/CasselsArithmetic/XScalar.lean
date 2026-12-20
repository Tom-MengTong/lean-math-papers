module

public import CasselsArithmetic.XAction
public import CasselsArithmetic.ThetaHalf

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace XWeight
variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} [W.IsElliptic]
  (a : W.a₁ = 0) (b : W.a₃ = 0)
local notation "G" => AbsoluteGaloisGroup K
local notation "C" => SeparableClosure K
local notation "Ec" => (W⁄(SeparableClosure K))
local notation "M" => W.TorsionCoeff 2

def liftVal (T P : W.PointCoeff) : C :=
  weight Ec (W.pointCoeffEquiv.symm T) (W.pointCoeffEquiv.symm P)

omit [CharZero K] [W.IsElliptic] in
theorem killed (T : M) :
    W.pointCoeffEquiv.symm T.val + W.pointCoeffEquiv.symm T.val = 0 := by
  rw [← map_add,← two_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp T.property,map_zero]

omit [W.IsElliptic] in
theorem lift_gal (g : G) (T P : W.PointCoeff) :
    liftVal (g • T) (g • P) = g (liftVal T P) := by
  unfold liftVal
  rw [pointCoeffEquiv_symm_smul,pointCoeffEquiv_symm_smul]
  rcases W.pointCoeffEquiv.symm T with _ | ⟨u,y,h⟩ <;>
    rcases W.pointCoeffEquiv.symm P with _ | ⟨x,z,p⟩ <;>
    simp only [← Point.zero_def,map_zero,Point.map_some]
  · exact (map_one g).symm
  · exact (map_one g).symm
  · exact (map_one g).symm
  simp only [weight,den,AlgEquiv.coe_toAlgHom,g.injective.eq_iff]
  split
  · change 3*g u^2+2*algebraMap K C W.a₂*g u+algebraMap K C W.a₄ =
      g (3*u^2+2*algebraMap K C W.a₂*u+algebraMap K C W.a₄)
    simp [map_ofNat]
  · exact (map_sub g x u).symm

def build (a : W.a₁ = 0) (b : W.a₃ = 0) : ThetaWeight W 2 where
  w T P := Additive.ofMul (Units.mk0 (liftVal T.val P)
    (nonzero (E := Ec) (by change algebraMap K C W.a₁ = 0;rw [a,map_zero])
      (by change algebraMap K C W.a₃ = 0;rw [b,map_zero]) _ _ (killed T)))
  origin T := by
    apply Additive.toMul.injective
    apply Units.ext
    change liftVal T.val 0 = 1
    unfold liftVal
    rw [map_zero]
    cases W.pointCoeffEquiv.symm T.val <;> rfl
  neg T P := by
    apply Additive.toMul.injective
    apply Units.ext
    change liftVal T.val (-P) = liftVal T.val P
    unfold liftVal
    rw [map_neg,weight_neg]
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
    exact law (E := Ec) (by change algebraMap K C W.a₁ = 0;rw [a,map_zero])
      (by change algebraMap K C W.a₃ = 0;rw [b,map_zero]) _ _ _ (killed T) (killed S)

end XWeight

end
end CasselsRelations.Arith
