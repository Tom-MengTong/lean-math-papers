module

public import CasselsArithmetic.QuarticMove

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
theorem order_four {r s : F} (h : NS r s) (hs : s ≠ 0)
    (e : Point.some r s h + Point.some r s h +
      (Point.some r s h + Point.some r s h) = 0) :
    Preserves (.some r s h) (weight E (.some r s h)) := by
  obtain ⟨t,ht,k,ne,v,hc⟩ := four_params a b h hs e
  let d := r-t
  let c := s/d
  have es : s = d*c := (mul_div_cancel₀ _ (sub_ne_zero.mpr ne)).symm
  intro f hf
  obtain ⟨R,S,V,Q,rfl⟩ := at_center t hf
  have z : (fun P => weight E (.some r s h) P *
      shape E t R S V Q (.some r s h + P)) = action E t d c R S V Q := by
    funext P
    rcases P with _|⟨x,y,p⟩
    · rw [← Point.zero_def,origin,add_zero]
      change 1*(R+S*d+V*s+Q*d^2) = R+S*d+Q*d^2+V*d*c
      rw [es]
      ring
    rw [action_some,weight,ite_eq_right hs,k,abscissa]
    by_cases ex : x = r
    · subst x
      have yy : y^2 = s^2 := by
        rw [curve a b ht v hc p,curve a b ht v hc h]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp yy with e₁|e₁ <;> subst y
      · have m : ¬(r = r ∧ s = -s) := by
          intro b
          apply hs
          linear_combination b.2/2
        rw [ite_eq_right m,k,shape]
        change plus d c d s * (R+S*(t-t)+V*0+Q*(t-t)^2) =
          R*plus d c d s+S*(d*(d-d)^2)+V*(d*c*(d^2-d^2))+Q*(d^2*plus d c d (-s))
        rw [es]; unfold plus; ring
      · have neg : Point.some r (-s) p = -Point.some r s h := by
          rw [Point.neg_some,Point.some.injEq]
          simp [negY,a,b]
        rw [ite_eq_left ⟨rfl,rfl⟩,neg,add_neg_cancel]
        change 4*d*s^2 * Q =
          R*plus d c d (-s)+S*(d*(d-d)^2)+V*(d*c*(d^2-d^2))+Q*(d^2*plus d c d (- -s))
        rw [es]; unfold plus; ring
    rw [ite_eq_right (fun hh => ex hh.1),Point.add_of_X_ne (Ne.symm ex),shape]
    obtain ⟨j₁,j₂,j₃⟩ := affine a b ht p hc v (r:=r) rfl es ex
    rw [← j₁,← j₂,← j₃]
    ring
  rw [z]
  exact of_shape _ _ _ _ _

end Quartic
end
end CasselsRelations.Arith
