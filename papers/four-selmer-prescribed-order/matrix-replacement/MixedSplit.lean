import MixedSite
/-! The entire constant at odd split places is one norm-point product.
This makes it a character of the target even for formal columns. -/
open FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {a p B : ℕ} {R : ℚ} (e : Point a)

def twiceRoot (ha : a ≠ 0) : Point a := ⟨0,2,by
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr ha) (by norm_num))⟩

lemma twiceRoot_eval [Fact p.Prime] (ha : a ≠ 0) (r : ℚ_[p]) :
    (twiceRoot ha).val r = r*2 := by simp [Point.val,twiceRoot]

theorem MSite.split_place [Fact p.Prime] (ha : a ≠ 0) (b : Choices) (hs : SplitAt a p) :
    ∃ s : MSite e R p, s.symbol B = (e.mul (twiceRoot ha)).symbol b B p := by
  let r : ℚ_[p] := root b hs
  have hr : r^2 = a := root_field b hs
  have hn : r ≠ 0 := lift_nz (by rw [root_res]; exact b.ne hs.1 hs.sign)
  have ht : e.tangent r (-1) 0 = e.val r * r := by
    unfold Point.tangent Point.val; rw [←hr]; ring
  refine ⟨⟨1,r,-1,0,by simp [hr],by simp,by rw [ht]; exact mul_ne_zero (e.val_ne hr) hn,
    by norm_num⟩,?_⟩
  change H p (e.tangent r (-1) 0) B * H p ((1:ℚ_[p])- -1) B = _
  rw [ht,show (1:ℚ_[p])- -1 = 2 by norm_num,←H_mul,Point.symbol,dite_eq_left hs,
    e.val_mul _ hr,twiceRoot_eval,mul_assoc]

#print axioms MSite.split_place
end
end FourSelmer.Place
