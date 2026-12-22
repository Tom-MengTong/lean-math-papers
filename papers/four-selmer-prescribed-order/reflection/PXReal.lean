import PXPoints
import PXProjection
import ZTSizes

/-! The projection onto the first coordinate detects the reversal
of the least and greatest real roots. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical TauCeti Module
open FourSelmer.Flip
namespace FourSelmer.Signed
open Patch
variable {X : WeierstrassCurve ℝ} [X.IsElliptic] {e a b : ℝ} {r : Roots X e a b}
    {D : Flat X}
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 600000

lemma real_positive (k : Aligned D r) (i : 0 < a) (j : 0 < b) :
    finrank F (image (U:=ScalarH ℝ) (localImage D)) = 0 := by
  let _ : Finite (ScalarH ℝ) := Nat.finite_of_card_ne_zero (real_count.trans_ne (by decide))
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  intro x h
  obtain ⟨P,rfl⟩ := k.fst.mp h
  change value (r.coord P) = 0
  rcases P with _|⟨x,y,t⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def,r.coord_zero,v_one]
  have g := (r.eqn x y).mp t.1
  have u : 0 ≤ x-e := by
    by_contra! m
    have w := mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg m (sub_neg.mpr (m.trans i))) (sub_neg.mpr (m.trans j))
    exact w.not_ge (g ▸ sq_nonneg y)
  apply (scalar_zero _).mpr
  rw [r.coord_at]
  split
  · exact ⟨_,(Real.mul_self_sqrt (mul_pos i j).le).symm⟩
  exact ⟨_,(Real.mul_self_sqrt u).symm⟩

lemma real_negative (k : Aligned D r) (i : a < 0) :
    finrank F (image (U:=ScalarH ℝ) (localImage D)) = 1 := by
  let _ : Finite (ScalarH ℝ) := Nat.finite_of_card_ne_zero (real_count.trans_ne (by decide))
  have h := (k.fst (x:=value (r.coord (.some (e+a) 0 r.swap.point)))).mpr ⟨.some (e+a) 0 r.swap.point,rfl⟩
  have n : value (r.coord (.some (e+a) 0 r.swap.point)) ≠ 0 := by
    intro t
    have u := ((scalar_zero _).mp t).nonneg
    rw [r.second] at u
    exact i.not_ge u
  have b := pos_rank h n
  have v := Submodule.finrank_le (image (U:=ScalarH ℝ) (localImage D))
  have w : finrank F (ScalarH ℝ) = 1 := GroupType.degree real_count
  exact Nat.le_antisymm (v.trans_eq w) b

#print axioms real_positive
#print axioms real_negative
end FourSelmer.Signed
