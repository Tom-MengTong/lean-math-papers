module

public import CasselsArithmetic.QuartaBuild
public import CasselsArithmetic.QuartaCup
public import CasselsArithmetic.QuarticCommute
public import CasselsArithmetic.XWeil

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

theorem compatible (a : W.a₁ = 0) (b : W.a₃ = 0) : (build a b).Compatible := by
  intro x y z h
  have e : rP z.val + rP z.val = rP y.val := by
    rw [← map_add,← two_nsmul,← AddSubgroup.coe_nsmul,h];rfl
  have k := Quartic.commutator (by change algebraMap K C W.a₁ = 0;rw [a,map_zero])
    (by change algebraMap K C W.a₃ = 0;rw [b,map_zero]) _ _ (XWeight.killed x) (killed z)
  rw [e] at k
  have l : rP x.val = 0 ∨ rP y.val = 0 ∨ rP x.val = rP y.val ↔
      x = 0 ∨ y = 0 ∨ x = y := by
    rw [map_eq_zero_iff _ (rP).injective,map_eq_zero_iff _ (rP).injective,
      (rP).injective.eq_iff]
    have p (u v : M) : u.val = v.val ↔ u = v := Subtype.val_injective.eq_iff
    exact or_congr (p x 0) (or_congr (p y 0) (p x y))
  by_cases v : x = 0 ∨ y = 0 ∨ x = y
  · rw [ite_eq_left (l.mpr v)] at k
    have z₀ : weil x y = 0 := by
      unfold weil
      rcases v with rfl|rfl|rfl
      · rw [map_zero,AddMonoidHom.zero_apply,map_zero]
      · rw [map_zero,map_zero]
      · rw [torsionCoeffWeilPairing_self,map_zero]
    rw [z₀,sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact k
  rw [ite_eq_right (mt l.mp v)] at k
  have nx : x ≠ 0 := fun p => v (.inl p)
  have ny : y ≠ 0 := fun p => v (.inr (.inl p))
  have ne : x ≠ y := fun p => v (.inr (.inr p))
  rw [weil,W.torsionCoeffWeilPairing_two_eq_mu2NegOne (two_unit K) nx ny ne,
    kummerCoeffInclHom_apply]
  apply Additive.toMul.injective
  apply Units.ext
  rw [toMul_sub,Units.val_div_eq_div_val,toMul_kummerCoeffIncl,toMul_mu2NegOne]
  apply (div_eq_iff (Units.ne_zero _)).mpr
  rw [Units.val_neg,Units.val_one,neg_one_mul]
  exact k

end Quarta
end
end CasselsRelations.Arith
