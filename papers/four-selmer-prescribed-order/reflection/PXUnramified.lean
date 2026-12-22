import PXPoints
import PXUnits
import CasselsArithmetic.Valuation

/-! The first Kummer coordinate at a place of good reduction has a
unit representative. This also covers points reducing to infinity. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith TauCeti Classical
namespace FourSelmer.Signed
open Patch
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℚ_[p]

lemma pad_diff {x y : K} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ :=
  Padic.norm_eq_of_norm_sub_lt_right (by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact h)

lemma unram_class {a b x y : K} (i : ‖a‖ = 1) (j : ‖b‖ = 1)
    (h : y^2 = x*(x-a)*(x-b)) (u : Kˣ) (f : (u:K) = x) :
    ∃ w : Kˣ, ‖(w:K)‖ = 1 ∧ value u = value w := by
  have g : ∀ v : K, ‖v‖ = 1 → IsSquare (x*v) →
      ∃ w : Kˣ, ‖(w:K)‖ = 1 ∧ value u = value w := by
    intro v w s
    have n : v ≠ 0 := norm_ne_zero_iff.mp (w.trans_ne one_ne_zero)
    exact ⟨Units.mk0 v n,w,(value_eq_square _ _).mpr (by rw [f];exact s)⟩
  rcases lt_trichotomy ‖x‖ 1 with a'|a'|a'
  · refine g ((x-a)*(x-b)) ?_ ⟨y,by rw [← mul_assoc,← h,pow_two]⟩
    rw [norm_mul,norm_sub_rev x a,norm_sub_rev x b,
      pad_diff (a'.trans_eq i.symm),pad_diff (a'.trans_eq j.symm),i,j,one_mul]
  · exact ⟨u,by rw [f];exact a',rfl⟩
  have n : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans a')
  refine g ((x-a)*(x-b)/x^2) ?_ ⟨y/x,?_⟩
  · rw [norm_div,norm_mul,norm_pow,pad_diff (i.trans_lt a'),pad_diff (j.trans_lt a'),
      pow_two,div_self (mul_ne_zero (norm_ne_zero_iff.mpr n) (norm_ne_zero_iff.mpr n))]
  field_simp
  linear_combination -h

theorem Roots.unit {X : WeierstrassCurve K} [X.IsElliptic] {e a b : K}
    (r : Roots X e a b) (i : ‖a‖ = 1) (j : ‖b‖ = 1) (P : X.toAffine.Point) :
    ∃ w : Kˣ, ‖(w:K)‖ = 1 ∧ value (r.coord P) = value w := by
  rcases P with _|⟨x,y,h⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def,r.coord_zero]
    exact ⟨1,by simp,rfl⟩
  by_cases t : x=e
  · subst x
    exact ⟨_,by rw [r.coord_at,ite_eq_left rfl,norm_mul,i,j,one_mul],rfl⟩
  exact unram_class i j ((r.eqn x y).mp h.1) _ (by rw [r.coord_at,ite_eq_right t])

#print axioms Roots.unit
end FourSelmer.Signed
