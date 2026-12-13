import PrimeGaps07998.FreeRange

/-! One price for an arbitrary outer product r. The two summands can be
added over a three-dimensional rectangle by cardinality and harmonic mass. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real Fejer
variable {L x y z r : ℝ} {N : ℕ}

def freeCost (L r : ℝ) := exp (0.56*L)+4*exp (0.96*L)/r

theorem freeCost_one (hl : 0 ≤ L) (hr : 0 < r) : 1 ≤ freeCost L r :=
  (one_le_exp_iff.mpr (by positivity : 0 ≤ 0.56*L)).trans
    (le_add_of_nonneg_right (by positivity))

theorem freeCost_high (hl : 0 ≤ L) (hr : 0 < r) (hu : x ≤ 2*exp L^2) :
    x/r ≤ freeCost L r ^ 3 := by
  have hl' := le_add_of_nonneg_right (by positivity : 0 ≤ 4*exp (0.96*L)/r)
    (a:=exp (0.56*L))
  have hs := le_add_of_nonneg_left (by positivity : 0 ≤ exp (0.56*L))
    (a:=4*exp (0.96*L)/r)
  calc
    _ ≤ (exp (0.56*L))^2 * (4*exp (0.96*L)/r) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right (hu.trans ?_) hr.le
      rw [show exp (0.56*L)^2*(4*exp (0.96*L)) = 4*(exp (0.56*L)^2*exp (0.96*L)) by ring]
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
      push_cast
      exact mul_le_mul (by norm_num) (exp_le_exp.mpr (by linarith)) (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [pow_succ (freeCost L r) 2]
      exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le hl' 2) hs (by positivity) (sq_nonneg _)

theorem freeCost_low (hl : 0 ≤ L) (hr : 0 < r) (hn : (N:ℝ)*r ≤ 2*exp (1.21*L))
    (hv : exp L^2 / 2 ≤ x) :
    (N:ℝ)^3 ≤ freeCost L r ^ 2*(x/r) := by
  have hs : 4*exp (0.96*L)/r ≤ freeCost L r := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ (2*exp (1.21*L)/r)^3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_div_iff₀ hr).mpr hn) 3
    _ ≤ (4*exp (0.96*L)/r)^2*(exp L^2/2/r) := by
      have he : exp (1.21*L)^3 ≤ exp (0.96*L)^2*exp L^2 := by
        rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
        push_cast
        linarith
      field_simp
      ring_nf at he ⊢
      linarith only [he]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2)
      (div_le_div_of_nonneg_right hv hr.le) (by positivity) (sq_nonneg _)

theorem free_length (hl : 4 ≤ L) (hr : 1 ≤ r) (hn : (N:ℝ)*r ≤ 2*exp (1.21*L)) :
    (N:ℝ) ≤ exp (2*L) := by
  refine (le_mul_of_one_le_right (Nat.cast_nonneg _) hr).trans (hn.trans ?_)
  calc
    _ ≤ exp (0.79*L)*exp (1.21*L) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (0.79*L)]) (by positivity)
    _ = _ := by rw [← exp_add];ring_nf

theorem free_one (hl : 4 ≤ L) (hx : exp L^2/2 ≤ x) (hx' : x ≤ 2*exp L^2)
    (hr : 1 ≤ r) (hn : (N:ℝ)*r ≤ 2*exp (1.21*L)) (l : ℕ) :
    |∑ m ∈ Ioc l N, psi (x/r/m)| ≤ 50000000*L^2*freeCost L r := by
  have hl' : 0 ≤ L := by linarith
  have hr' := zero_lt_one.trans_le hr
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  exact psi_range (by linarith) (by positivity) (freeCost_one hl' hr')
    (free_length hl hr hn) (freeCost_high hl' hr' hx') (freeCost_low hl' hr' hn hx) l

def inner (y z r : ℝ) (m : ℕ) := saw (y/r/m) (z/r/m)

theorem free_inner (h : Ends L y z) (hr : 1 ≤ r) (hn : (N:ℝ)*r ≤ 2*exp (1.21*L))
    (l : ℕ) :
    |∑ m ∈ Ioc l N, inner y z r m| ≤ 100000000*L^2*freeCost L r := by
  have e (m : ℕ) : inner y z r m = psi (y/r/m) - psi (z/r/m) := by
    unfold inner saw hits psi
    ring
  simp_rw [e]
  rw [sum_sub_distrib]
  exact (abs_sub _ _).trans ((add_le_add
    (free_one h.large h.low (h.order.trans h.high) hr hn l)
    (free_one h.large (h.low.trans h.order) h.high hr hn l)).trans_eq (by ring))

end PrimeGaps.Sharp
