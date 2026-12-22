import ULInternal
import MixedSplit

/-! Compare the norms y² − a z² and a(x² − z²) by using
the common centre r z. This accounts for the two in twiceRoot. -/
noncomputable section
open FourSelmer.NormGrid
namespace FourSelmer.Place.Constancy
variable {p A B : ℕ} [Fact p.Prime] {r b : ℚ_[p]} {a : Point A} {R : ℚ}

lemma diagonal (s : MSite a R p) (hr : r^2 = A) (hn : r ≠ 0)
    (hb : b ≠ 0) (hR : H p R b = 1) (sm : H p (-1) b = 1) :
    ∃ c, Leader (2*(r*s.z)) (-(R:ℚ_[p])) s.t b c ∧ H p (s.x-s.z) b = H p r b * c := by
  have eq : (r*(s.z+s.x))*(r*(s.z-s.x)) = -(R:ℚ_[p])*s.t^2 := by
    rw [neg_mul,←s.second,←hr]
    ring
  have h := mul_ne_zero hn (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp s.sep)))
  have sign : H p (s.x-s.z) b = H p r b * H p (r*(s.z-s.x)) b := by
    rw [H_mul,←mul_assoc,H_self hn hb,one_mul,←neg_sub,negate sm]
  refine extract (.inr h) (by ring) eq ?_ (fun _ => sign)
  intro hx
  have ht : s.t ≠ 0 := by
    intro h0
    exact mul_ne_zero hx h (by rw [eq,h0]; simp)
  have e : H p (r*(s.z-s.x)) b = H p (r*(s.z+s.x)) b := by
    apply equal_of_product hb hx
    rw [mul_comm,←H_mul,eq,H_mul,negate sm,hR,H_square_left
      (pow_ne_zero _ ht) hb ⟨_,sq _⟩,one_mul]
  exact sign.trans (congrArg _ e)

theorem mixed_split (s : MSite a R p) (hs : SplitAt A p) (ha : A ≠ 0)
    (hb : (B:ℚ_[p]) ≠ 0) (nd : H p a.N B = 1) (ne : H p R B = 1)
    (sm : H p (-1) B = 1) (lev : Level (a.N:ℚ_[p]) R B) (j : Choices) :
    s.symbol B = (a.mul (twiceRoot ha)).symbol j B p := by
  have hr := root_field j hs
  have hn : (root j hs:ℚ_[p]) ≠ 0 := lift_nz (by rw [root_res]; exact j.ne hs.1 hs.sign)
  rw [MSite.symbol,Point.symbol,dite_eq_left hs,a.val_mul _ hr,twiceRoot_eval,
    cancel hs.2.1 hb lev.minus (twisted hr s.first s.nz hb nd sm) (diagonal s hr hn hb ne sm),
    ←H_mul]
  congr 1
  ring

#print axioms diagonal
#print axioms mixed_split
end FourSelmer.Place.Constancy
