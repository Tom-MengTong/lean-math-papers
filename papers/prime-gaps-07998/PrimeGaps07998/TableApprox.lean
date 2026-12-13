import PrimeGaps07998.RayScale

/-!
# The certified digits bound the exact rotational cosines

The nearest-integer check only supplies error 1/T. The Taylor
remainder and the replacement of π by R/Q are added separately.
-/
noncomputable section
namespace PrimeGaps.Fourier.Cert
open scoped Real Nat

theorem digit_estimate {k : ℕ} (hc : matchPhase k = true) :
    |(cosInt k : ℝ)/T - localPoly 0 (((R*k:ℕ):ℝ)/W) 48| ≤ 1 / T := by
  have ht := posT
  have hr := posRay
  unfold matchPhase at hc
  have he := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true hc)
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_mul,Int.cast_natCast] at he
  rw [← ray_sum_eq,div_sub_div _ _ ht.ne' hr.ne',abs_div,abs_of_pos (mul_pos ht hr)]
  rw [div_le_div_iff₀ (mul_pos ht hr) ht]
  rw [mul_comm (↑(isum (rayTerm k) 48):ℝ) (↑T:ℝ)] at he
  linarith only [mul_le_mul_of_nonneg_right he ht.le]

theorem rational_angle {k : ℕ} (hk : k < 512) :
    |((R*k:ℕ):ℝ) / (W:ℝ)| ≤ 7 ∧
    |π * (k:ℝ) / N - ((R*k:ℕ):ℝ)/W| ≤ 2 / 10^18 := by
  have hb : (k:ℝ) ≤ 512 := by exact_mod_cast hk.le
  have h0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  constructor
  · rw [abs_of_nonneg (by positivity)]
    norm_num [R,W,N,Q]
    linarith
  · rw [show π * (k:ℝ) / N - ((R*k:ℕ):ℝ)/W =
        (π - R/Q) * (k:ℝ) / 256 by norm_num [N,W,Q]; ring,
      abs_div,abs_mul,abs_of_nonneg h0,abs_of_pos (by norm_num : (0:ℝ)<256)]
    nlinarith only [mul_le_mul_of_nonneg_right ratio_pi h0,hb]

theorem cosine_table (h : PhaseBatch 0 512) (k : ℕ) (hk : k < 512) :
    |(cosInt k:ℝ)/T - Real.cos (π * (k:ℝ)/N)| ≤ 1 / 10^15 := by
  have hc : matchPhase k = true := by simpa using (allBelow_eq _ _).mp h k hk
  let x := ((R*k:ℕ):ℝ)/W
  have ha := digit_estimate hc
  have hb := local_error 0 x 47
  rw [zero_add] at hb
  have he : |x|^48 / (48! : ℝ) ≤ 1 / 10^18 := by
    have ht : (0:ℝ) < 48! := by exact_mod_cast Nat.factorial_pos 48
    refine (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg x) (rational_angle hk).1 48) ht.le).trans ?_
    norm_num [Nat.factorial]
  have hc' := (Real.abs_cos_sub_cos_le (π * (k:ℝ)/N) x).trans (rational_angle hk).2
  have hd : |Real.cos x - localPoly 0 x 48| ≤ 1 / 10^18 := hb.trans he
  change |(cosInt k:ℝ)/T - localPoly 0 x 48| ≤ _ at ha
  rw [show (T:ℝ) = 10^16 by norm_num [T]] at ha ⊢
  rw [abs_le] at ha hc' hd ⊢
  constructor <;> linarith only [ha,hc',hd]

end PrimeGaps.Fourier.Cert
