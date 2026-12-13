import PrimeGaps07998.Primitive

/-! A cell whose variation does not exceed its central magnitude has
fixed weak sign. Equality is allowed, so roots on cuts are harmless. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier.Cert
open MeasureTheory Set

theorem exact_bound (b : ℕ → ℤ) (x : ℤ) (d : ℕ) (hx : |(x:ℝ)| + d ≤ D)
    (hh : d*slope b ≤ (val b x).natAbs) : charge b x d ≤ (exactCost b x d:ℝ) := by
  have hr := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs] at hr
  have ha := anti_eq b (x-d) (x+d)
  rw [Int.cast_sub,Int.cast_add,Int.cast_natCast] at ha
  rw [charge,exactCost,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,← ha,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg L)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
  have hab : (x:ℝ)-d ≤ x+d := by linarith [Nat.cast_nonneg (α := ℝ) d]
  rcases le_total 0 (val b x:ℝ) with hs | hs
  · rw [abs_of_nonneg hs] at hr
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro y hy
    exact abs_of_nonneg (by linarith only [(abs_le.mp (cell_deviation b x d hx hy)).1,hr])
  · rw [abs_of_nonpos hs] at hr
    refine le_trans (le_of_eq ?_) (neg_le_abs _)
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro y hy
    exact abs_of_nonpos (by linarith only [(abs_le.mp (cell_deviation b x d hx hy)).2,hr])

theorem split_charge (b : ℕ → ℤ) (x : ℤ) (d : ℕ) :
    charge b x (d*2) = charge b (x-d) d + charge b (x+d) d := by
  have hi := fun a c => (pval_cont b).abs.intervalIntegrable (μ := volume) a c
  unfold charge
  push_cast
  rw [← mul_add,sub_add_cancel,add_sub_cancel_right,sub_sub,
    show (d:ℝ)+d = (d:ℝ)*2 by ring, add_assoc (x:ℝ) (d:ℝ) (d:ℝ),
    show (d:ℝ)+d = (d:ℝ)*2 by ring,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem certify_bound (b : ℕ → ℤ) (x : ℤ) (r : ℕ)
    (hx : |(x:ℝ)| + ↑(2^r:ℕ) ≤ D) : charge b x (2^r) ≤ (certify b x r:ℝ) := by
  induction r generalizing x with
  | zero =>
    rw [certify,pow_zero]
    exact coarse_bound _ _ _ hx
  | succ r ih =>
    rw [certify]
    split
    next h => exact exact_bound b x _ hx h
    next =>
      split
      · exact coarse_bound b x _ hx
      · rw [pow_succ,split_charge,Nat.cast_add]
        rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat] at hx
        apply add_le_add
        · apply ih
          rw [Int.cast_sub,Int.cast_natCast]
          have h := abs_sub (x:ℝ) (↑(2^r:ℕ) : ℝ)
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2^r))] at h
          linarith
        · apply ih
          rw [Int.cast_add,Int.cast_natCast]
          have h := abs_add_le (x:ℝ) (↑(2^r:ℕ) : ℝ)
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2^r))] at h
          linarith

theorem full_charge (i : ℕ) : charge (coeff i) 0 D ≤ (checkCell i : ℝ) :=
  certify_bound (coeff i) 0 12 (by norm_num [D])

end PrimeGaps.Fourier.Cert
