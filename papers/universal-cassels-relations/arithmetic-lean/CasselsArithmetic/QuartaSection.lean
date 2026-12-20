module

public import CasselsArithmetic.QuartaBuild
public import CasselsArithmetic.QuartaCup
public import CasselsArithmetic.QuarticSplit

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

def sectionVal (x : M) := Quartic.splitTwo E (rP x.val)

omit [W.IsElliptic] in
theorem section_gal (g : G) (x : M) : sectionVal (g • x) = g (sectionVal x) := by
  have nz (u : M) : rP u.val = 0 ↔ u = 0 :=
    (map_eq_zero_iff _ (rP).injective).trans (show u.val = (0:M).val ↔ u = 0 from
      Subtype.val_injective.eq_iff)
  unfold sectionVal Quartic.splitTwo
  by_cases e : x=0
  · rw [ite_eq_left ((nz _).mpr ((smul_eq_zero_iff_eq g).mpr e)),ite_eq_left ((nz _).mpr e),map_one]
  · rw [ite_eq_right (mt ((nz _).trans (smul_eq_zero_iff_eq g)).mp e),
      ite_eq_right (mt (nz _).mp e),map_neg,coe_smul_torsionCoeff]
    exact congrArg Neg.neg (XWeight.lift_gal g x.val x.val)

theorem section_exists (a : W.a₁ = 0) (b : W.a₃ = 0) : ∃ l, (build a b).Section l := by
  have a₀ : (E).a₁ = 0 := by change algebraMap K C W.a₁ = 0;rw [a,map_zero]
  have b₀ : (E).a₃ = 0 := by change algebraMap K C W.a₃ = 0;rw [b,map_zero]
  let l (x : M) : U := Additive.ofMul (Units.mk0 (sectionVal x)
    (Quartic.split_nz a₀ b₀ (XWeight.killed x)))
  refine ⟨l,fun g x => ?_,fun x y => ?_⟩
  · apply Additive.toMul.injective
    apply Units.ext
    simp only [l,Additive.toMul_smul,AlgEquiv.smul_units_def,Units.coe_map,
      toMul_ofMul]
    exact section_gal g x
  · rw [eq_sub_iff_add_eq]
    apply Additive.toMul.injective
    apply Units.ext
    rw [toMul_add,toMul_add,Units.val_mul,Units.val_mul]
    change liftVal x.val y.val * sectionVal (x+y) = sectionVal x * sectionVal y
    unfold sectionVal liftVal
    rw [AddSubgroup.coe_add,map_add]
    exact Quartic.split_eq a₀ b₀ (XWeight.killed x) (XWeight.killed y)

end Quarta
end
end CasselsRelations.Arith
