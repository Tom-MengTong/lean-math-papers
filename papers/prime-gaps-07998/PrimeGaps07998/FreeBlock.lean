import PrimeGaps07998.TailReduction

/-! A single unweighted quotient variable. Both endpoints are real, including
integer jumps. The upper length of the interval can depend on all other slots. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Osc Real

variable {P X W : ℝ} {a b : ℤ} {J k : ℕ}

def psi (t : ℝ) := t-⌊t⌋₊-1/2

theorem cut_sides (hx : 0 < X) (hw : 0 < W) (hp : 0 < P)
    (hj : (J:ℝ) ≤ P/W) (h₂ : X ≤ W^3) (h₃ : P^3 ≤ W^2*X) :
    √(J:ℝ)*√(|X|/P) ≤ W ∧ P/√(|X|/P) ≤ W := by
  rw [abs_of_pos hx]
  constructor
  · rw [← sqrt_mul (by positivity),sqrt_le_left hw.le]
    refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ X/P)).trans ?_
    rw [show P/W*(X/P) = X/W by field_simp,div_le_iff₀ hw]
    linarith only [h₂]
  · rw [div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀ hp]
    linarith only [h₃]

theorem im_sum_bound (hx : 0 < X) (hp : 0 < P) (hl : P ≤ a)
    (hu : (b:ℝ)+1 ≤ 4*P) (hab : a ≤ b) (hk : k ∈ Icc 1 J)
    (h₁ : √(J:ℝ)*√(|X|/P) ≤ W) (h₂ : P/√(|X|/P) ≤ W) :
    |∑ n ∈ Icc a b, (e (k * (X/n))).im| ≤ 600*W := by
  have hkm : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  have hp' : (0:ℝ) < k := zero_lt_one.trans_le hkm
  have h := reciprocal_second (mul_ne_zero hp'.ne' hx.ne') hp hl hu hab
  rw [abs_mul,abs_of_pos hp',mul_div_assoc,sqrt_mul hp'.le] at h
  simp only [Osc.segment,Osc.sample,reciprocal,mul_div_assoc] at h
  rw [← Complex.im_sum]
  refine (Complex.abs_im_le_norm _).trans (h.trans ?_)
  have h₀ := (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr (mem_Icc.mp hk).2))
    (sqrt_nonneg (|X|/P))).trans h₁
  have ht : 120*P/(√(k:ℝ)*√(|X|/P)) ≤ 120*(P/√(|X|/P)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) (one_le_sqrt.mpr hkm))
  rw [mul_div_assoc] at ht
  linarith only [ht,h₀,h₂]

theorem free_poly (hx : 0 < X) (hp : 0 < P) (hl : P ≤ a)
    (hu : (b:ℝ)+1 ≤ 4*P) (hab : a ≤ b) (hw : 0 < W)
    (h₁ : √(J:ℝ)*√(|X|/P) ≤ W) (h₂ : P/√(|X|/P) ≤ W) :
    |∑ n ∈ Icc a b, poly J (X/n)| ≤ 600*(1+log J)*W := by
  unfold poly
  rw [sum_comm,show 600*(1+log J)*W = (1+log J)*(600*W) by ring]
  have hh := harmonic_le_one_add_log J
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hh (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sum,abs_mul,Rat.cast_inv,Rat.cast_natCast,← one_div]
  exact mul_le_mul (coeff_bound hk) (im_sum_bound hx hp hl hu hab hk h₁ h₂)
    (abs_nonneg _) (by positivity)

theorem free_psi (hx : 0 < X) (hp₁ : 1 ≤ P) (hl : P ≤ a)
    (hu : (b:ℝ)+1 ≤ 4*P) (hab : a ≤ b) (hw : 1 ≤ W)
    (h₂ : X ≤ W^3) (h₃ : P^3 ≤ W^2*X) :
    |∑ n ∈ Icc a b, psi (X/n)| ≤ 1600600 * (1+log P) * W := by
  have hp := zero_lt_one.trans_le hp₁
  have hw' := zero_lt_one.trans_le hw
  rcases le_total P W with hs|hs
  · have hlp := log_nonneg hp₁
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hm : (∑ n ∈ Icc a b, |psi (X/n)|) ≤ ∑ _n ∈ Icc a b, (1:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      have hn' : (0:ℝ) < n := hp.trans_le (hl.trans (Int.cast_le.mpr (mem_Icc.mp hn).1))
      unfold psi
      rw [abs_le]
      constructor <;> linarith [Nat.floor_le (by positivity : 0 ≤ X/n),Nat.lt_floor_add_one (X/n)]
    rw [sum_const,nsmul_eq_mul,mul_one] at hm
    nlinarith only [hm,icc_le hp hl hu hab,hs,hw',mul_nonneg hlp hw'.le]
  obtain ⟨hj,h₁,hj'⟩ := cut_bounds hw' hs
  obtain ⟨h₄,h₅⟩ := cut_sides hx hw' hp hj' h₂ h₃
  have hh := free_poly hx hp hl hu hab hw' h₄ h₅
  have hc := (sum_charge hx.ne' hp hl hu hab ⌊P/W⌋₊).trans
    (cost_envelope hp hj hw'.le h₁ (by linarith) (by linarith))
  have herr : |(∑ n ∈ Icc a b, poly ⌊P/W⌋₊ (X/n)) -
        ∑ n ∈ Icc a b, psi (X/n)| ≤ 1600000*(1+log ⌊P/W⌋₊)*W := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hc)
    intro n hn
    have hn' : (0:ℝ) < n := hp.trans_le (hl.trans (Int.cast_le.mpr (mem_Icc.mp hn).1))
    exact positive_error hj (by positivity)
  have hlog := log_le_log (by exact_mod_cast hj : (0:ℝ) < ⌊P/W⌋₊)
    (hj'.trans (div_le_self hp.le hw))
  have hfin := abs_sub (∑ n ∈ Icc a b, poly ⌊P/W⌋₊ (X/n))
    ((∑ n ∈ Icc a b, poly ⌊P/W⌋₊ (X/n)) - ∑ n ∈ Icc a b, psi (X/n))
  rw [sub_sub_cancel] at hfin
  linarith only [hfin,herr,hh,mul_le_mul_of_nonneg_right hlog hw'.le]

end PrimeGaps.Fejer
