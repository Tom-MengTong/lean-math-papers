module

public import CasselsArithmetic.QuarticCenter
public import CasselsArithmetic.QuarticSlope

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quartic
variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {E : WeierstrassCurve F}
  (a : E.a₁ = 0) (b : E.a₃ = 0)
local notation "Pt" => E.toAffine.Point
local notation "NS" => E.toAffine.Nonsingular
set_option maxHeartbeats 1500000

include a b in
theorem nonzero (U P : Pt) (hU : (4:ℕ) • U=0) : weight E U P ≠ 0 := by
  by_cases r : U+U = 0
  · rw [twice a b r]
    exact pow_ne_zero _ (XWeight.nonzero a b _ _ r)
  rcases U with _|⟨u,v,h⟩
  · exact (r (zero_add (0:Pt))).elim
  have hv : v ≠ 0 := by
    intro e
    apply r
    rw [add_eq_zero_iff_eq_neg,Point.neg_some,Point.some.injEq]
    simp [negY,a,b,e]
  obtain ⟨t,ht,k,ne,w,hc⟩ := four_params a b h hv (fourth hU)
  rcases P with _|⟨x,y,p⟩
  · exact one_ne_zero
  rw [weight,ite_eq_right hv,k,abscissa]
  by_cases ex : x = u
  · subst x
    have yy : y^2 = v^2 := by
      rw [curve a b ht w hc p,curve a b ht w hc h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp yy with e₁|e₁ <;> subst y
    · have m : ¬(u = u ∧ v = -v) := by
        intro b
        apply hv
        linear_combination b.2/2
      rw [ite_eq_right m,plus,sub_self,div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]
      have g : v+v ≠ 0 := by rw [← two_mul];exact mul_ne_zero (by norm_num) hv
      simp only [zero_pow (by decide : 2 ≠ 0),zero_add]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hv (sub_ne_zero.mpr ne))) g
    · rw [ite_eq_left ⟨rfl,rfl⟩]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne)) (pow_ne_zero _ hv)
  rw [ite_eq_right (fun hh => ex hh.1)]
  have l := norm (curve a b ht w hc p)
  intro e
  rw [e,zero_mul] at l
  exact pow_ne_zero 4 (sub_ne_zero.mpr (show x-t ≠ u-t from mt sub_left_inj.mp ex)) l.symm

end Quartic
end
end CasselsRelations.Arith
