import RMDecay
import WindowCost
/-! Absorption after enlarging the prime sample to an interval. -/
open Real Finset FourSelmer.Replace
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag

def rankBudget (κ A r : ℝ) := logCost (14*(A+3)*A) (4/κ*6144^2) ⌈r⌉₊

lemma rankBudget_pos {κ A : ℝ} (hk : 0 < κ) (ha : 1 ≤ A) (r : ℝ) :
    0 < rankBudget κ A r := by
  have hA : 0 < A := zero_lt_one.trans_le ha
  unfold rankBudget logCost
  positivity

lemma absorb {κ A X : ℝ} (hk : 0 < κ) (ha : 1 ≤ A) (hx : exp 1 ≤ X)
    (hh : 65536 ≤ height κ X) (r : ℝ) :
    14*(A+3)*A*log X*exp (-(height κ X:ℝ)/1024) ≤ rankBudget κ A r / (log X)^r := by
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hx' : 1 ≤ X := by linarith [add_one_le_exp (1:ℝ)]
  have hL := log_le_log (exp_pos 1) hx
  rw [log_exp] at hL
  have hl : 0 < log X := zero_lt_one.trans_le hL
  have hpow : (log X)^r ≤ (log X)^⌈r⌉₊ := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hL (Nat.le_ceil r)
  have h2 : log X ≤ (4/κ*6144^2)*((height κ X:ℝ)/6144)^2 := by
    refine (height_bounds hk hx' (by omega)).2.trans_eq ?_
    ring
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (log_absorb (by positivity) hl.le h2
    (show 0 ≤ 14*(A+3)*A by positivity) (by positivity) ⌈r⌉₊)
  rw [show -6*((height κ X:ℝ)/6144) = -(height κ X:ℝ)/1024 by ring]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem truncate {B P : Finset ℕ} {l k : ℤ} {κ A X : ℝ} {d : ℕ}
    (hk : 0 < κ) (hA : 1 ≤ A) (hx : exp 1 ≤ X) (hh : 65536 ≤ height κ X)
    (ha : AffineSample B P l k A X) (hd : (d:ℝ) ≤ X) (r : ℝ) :
    let h := height κ X
    rate h (2*h) (h/256) * (↑(⌈A*X⌉₊+1:ℕ) + (d:ℝ)) ≤
      rankBudget κ A r / (log X)^r * P.card := by
  intro h
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hx' : 1 ≤ X := by linarith [add_one_le_exp (1:ℝ)]
  have hX := zero_lt_one.trans_le hx'
  have e : (↑(⌈A*X⌉₊+1:ℕ):ℝ) + d ≤ (A+3)*X := by
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ A*X by positivity)]
  calc
    _ ≤ (14*exp (-(h:ℝ)/1024))*((A+3)*X) :=
      mul_le_mul (decay hh) e (by positivity) (by positivity)
    _ ≤ (14*exp (-(h:ℝ)/1024))*((A+3)*(A*log X*P.card)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha.size (by positivity)) (by positivity)
    _ = 14*(A+3)*A*log X*exp (-(h:ℝ)/1024)*P.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (absorb hk hA hx hh r) (Nat.cast_nonneg _)

#print axioms truncate
end FourSelmer.Diag
