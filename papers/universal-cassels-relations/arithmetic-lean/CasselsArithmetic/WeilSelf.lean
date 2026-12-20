module

public import CasselsArithmetic.ThetaClass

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

omit [CharZero K] in
theorem sign_coboundary (u : IsUnit ((2:ℕ) : K)) (x y : M) :
    let s := fun t : M => if t = 0 then (0 : KummerCoeff K 2) else mu2NegOne
    s y - s (x+y) + s x = W.torsionCoeffWeilPairing 2 u x y := by
  dsimp only
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have e : x+x = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add,← two_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp x.property]
    rfl
  by_cases f : x = y
  · subst y
    rw [e,torsionCoeffWeilPairing_self]
    simp [hx,twice_zero (natCard_kummerCoeff u)]
  have n : x+y ≠ 0 := fun k => f (add_left_cancel (e.trans k.symm))
  rw [W.torsionCoeffWeilPairing_two_eq_mu2NegOne u hx hy f]
  simp [hx,hy,n]

omit [CharZero K] in
theorem weil_self_zero (u : IsUnit ((2:ℕ) : K)) (z : H1 G M) :
    W.torsionWeilBrauerPairing 2 u z z = 0 := by
  induction z using QuotientAddGroup.induction_on with
  | _ f =>
    rw [torsionWeilBrauerPairing_apply,torsionH1WeilPairing_eq_explicitCup11,explicitCup11_mk]
    suffices W.torsionH1WeilPairing 2 u (H1pi G M f) (H1pi G M f) = 0 by
      rw [torsionH1WeilPairing_eq_explicitCup11,QuotientAddGroup.mk'_apply,explicitCup11_mk] at this
      rw [this,map_zero,map_zero]
    rw [torsionH1WeilPairing_eq_explicitCup11,QuotientAddGroup.mk'_apply,explicitCup11_mk,
        H2pi_eq_zero_iff,mem_B2_iff']
    let s := fun t : M => if t = 0 then (0 : KummerCoeff K 2) else mu2NegOne
    refine ⟨s ∘ f.val,continuous_of_discreteTopology.comp (mem_Z1_iff.mp f.property).1,
      fun g h => ?_⟩
    have eg : g • s (f.val h) = s (g • f.val h) :=
      two_ext (natCard_kummerCoeff u) (by simp [s,smul_eq_zero_iff_eq])
    simp only [Function.comp_apply,eg]
    rw [(mem_Z1_iff.mp f.property).2 g h,add_comm (g • f.val h)]
    exact sign_coboundary u _ _

end XWeight

end
end CasselsRelations.Arith
