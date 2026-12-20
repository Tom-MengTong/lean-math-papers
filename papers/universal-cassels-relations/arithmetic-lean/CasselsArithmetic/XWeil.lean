module

public import CasselsArithmetic.XScalar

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
local notation "E" => (W⁄(SeparableClosure K))
local notation "M" => W.TorsionCoeff 2
omit [W.IsElliptic] in
theorem skew (x y : M) (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    (a : W.a₁ = 0) (b : W.a₃ = 0) : liftVal x.val y.val = -liftVal y.val x.val := by
  have p : (E).a₁ = 0 := by change algebraMap K C W.a₁ = 0;rw [a,map_zero]
  have q : (E).a₃ = 0 := by change algebraMap K C W.a₃ = 0;rw [b,map_zero]
  obtain h|⟨u,t,ht⟩ := torsion_cases p q _ (killed x)
  · exact (nx (Subtype.ext ((map_eq_zero_iff _ W.pointCoeffEquiv.symm.injective).mp h))).elim
  obtain h|⟨v,s,hs⟩ := torsion_cases p q _ (killed y)
  · exact (ny (Subtype.ext ((map_eq_zero_iff _ W.pointCoeffEquiv.symm.injective).mp h))).elim
  have uv : u ≠ v := by
    rintro rfl
    exact ne (Subtype.ext (W.pointCoeffEquiv.symm.injective (ht.trans hs.symm)))
  unfold liftVal
  rw [ht,hs]
  simp [weight,den,uv,uv.symm]

theorem weil (a : W.a₁ = 0) (b : W.a₃ = 0) (u : IsUnit ((2:ℕ) : K)) :
    (build a b).Weil u := by
  intro x y
  by_cases hx : x = 0
  · subst x
    rw [map_zero,AddMonoidHom.zero_apply,map_zero,ThetaWeight.c,ThetaWeight.c,
      AddSubgroup.coe_zero,ThetaWeight.origin,sub_zero]
    apply Additive.toMul.injective
    apply Units.ext
    change liftVal (W:=W) 0 y.val = 1
    unfold liftVal
    rw [map_zero]
    rfl
  by_cases hy : y = 0
  · subst y
    rw [map_zero,map_zero,ThetaWeight.c,ThetaWeight.c,AddSubgroup.coe_zero,
      ThetaWeight.origin,sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    change 1 = liftVal (W:=W) 0 x.val
    unfold liftVal
    rw [map_zero]
    rfl
  by_cases e : x = y
  · subst y;rw [sub_self,torsionCoeffWeilPairing_self,map_zero]
  rw [W.torsionCoeffWeilPairing_two_eq_mu2NegOne u hx hy e,kummerCoeffInclHom_apply]
  apply Additive.toMul.injective
  apply Units.ext
  rw [toMul_sub,Units.val_div_eq_div_val,toMul_kummerCoeffIncl,toMul_mu2NegOne]
  apply (div_eq_iff (Units.ne_zero _)).mpr
  rw [Units.val_neg,Units.val_one,neg_one_mul]
  exact skew x y hx hy e a b
end XWeight

end
end CasselsRelations.Arith
