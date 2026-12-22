import PointUnit
import MovingSigns

/-! The odd split product for any rational norm point. Finiteness and
multiplicativity are proved even for a ramified or composite target. -/
open Finset FourSelmer.NormGrid FourSelmer.Short
namespace FourSelmer.Place
noncomputable section
open scoped Classical
variable {p A U q : ℕ} {d : Short.Local A U}

lemma root_field (b : Choices) (e : SplitAt A p) :
    letI : Fact p.Prime := ⟨e.1⟩
    (root b e : ℚ_[p])^2 = A := by
  let : Fact p.Prime := ⟨e.1⟩
  rw [← PadicInt.coe_pow, root_sq,PadicInt.coe_natCast]

namespace Point
variable (a c : Point A) (b : Choices)

def symbol (q p : ℕ) : ℂ :=
  if h : SplitAt A p then
    letI : Fact p.Prime := ⟨h.1⟩
    H p (a.val (root b h:ℚ_[p])) q
  else 1

def product (q : ℕ) := ∏ᶠ p : ℕ, a.symbol b q p

lemma finite (hq : q ≠ 0) : (a.symbol b q).HasFiniteMulSupport := by
  refine (Set.finite_Iic (a.bound + q)).subset ?_
  intro p h
  by_contra he
  have hi := lt_of_not_ge (show ¬ p ≤ a.bound + q from he)
  apply h
  unfold symbol
  split
  · next hs =>
    let : Fact p.Prime := ⟨hs.1⟩
    exact atm_units hs.2.1
      (val_unit a (by omega) (root b hs).property (root_field b hs)) (large_unit hq (by omega))
  · rfl

lemma product_mul (hq : q ≠ 0) :
    (a.mul c).product b q = a.product b q * c.product b q := by
  unfold product
  rw [← finprod_mul_distrib (finite a b hq) (finite c b hq)]
  apply finprod_congr
  intro p
  by_cases e : SplitAt A p
  · let : Fact p.Prime := ⟨e.1⟩
    simp only [symbol,dite_eq_left e,val_mul a c (root_field b e),H_mul]
  · simp [symbol,e]

lemma product_target {r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    a.product b (q*r) = a.product b q * a.product b r := by
  unfold product
  rw [← finprod_mul_distrib (finite a b hq) (finite a b hr)]
  apply finprod_congr
  intro p
  by_cases e : SplitAt A p
  · let : Fact p.Prime := ⟨e.1⟩
    simp only [symbol,dite_eq_left e,Nat.cast_mul,H_mul_right]
  · simp [symbol,e]

lemma product_square (hq : q ≠ 0) :
    a.product b q * a.product b q = 1 := by
  unfold product
  rw [← finprod_mul_distrib (finite a b hq) (finite a b hq)]
  refine finprod_eq_one_of_forall_eq_one fun p => ?_
  by_cases e : SplitAt A p
  · let : Fact p.Prime := ⟨e.1⟩
    simp only [symbol,dite_eq_left e]
    exact H_self (a.val_ne (root_field b e)) (Nat.cast_ne_zero.mpr hq)
  · simp [symbol,e]

lemma product_one : a.product b 1 = 1 := by
  simpa using (product_target a b (q:=1) (r:=1) one_ne_zero one_ne_zero).trans
    (product_square a b one_ne_zero)

lemma product_all {J : Finset ℕ} (hj : ∀ q ∈ J, q ≠ 0) :
    a.product b (modulus J) = ∏ q ∈ J, a.product b q := by
  induction J using Finset.induction_on with
  | empty => simp [modulus,product_one]
  | @insert q J e ih =>
    have hJ : ∀ r ∈ J, r ≠ 0 := fun r hr => hj _ (mem_insert_of_mem hr)
    have h : modulus (insert q J) = q * modulus J := prod_insert e
    rw [h,product_target (r:=modulus J) a b (hj _ (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hJ),ih hJ,prod_insert e]

#print axioms product_all
#print axioms product_mul
#print axioms product_square
end Point
end
end FourSelmer.Place
