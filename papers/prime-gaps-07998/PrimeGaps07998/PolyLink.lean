import PrimeGaps07998.TaylorCell
import PrimeGaps07998.Modes

/-! The integer signal uses exactly the same weights as the cosine sum,
including the single copy at frequency zero. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier.Cert
open Finset
open scoped Real

theorem coefficient_link (i n : ℕ) (y : ℝ) (hn : n < 12) :
    (coeff i n:ℝ) * y^n / base =
      blend (fun j => (cosInt (phase i j n):ℝ)/T * (step j*y)^n / (Nat.factorial n:ℝ))
        0 nodes := by
  have ht := exact_ratio R E 11 12 n posE (by omega) hn.le
  change ((↑(R^n * E^(11-n) * (L / Nat.factorial n) : ℕ) : ℝ) / (E^11 * (L:ℝ))) =
    ((R:ℝ)/E)^n / (Nat.factorial n:ℝ) at ht
  let z := (↑(R^n * E^(11-n) * (L / Nat.factorial n) : ℕ) : ℝ)
  calc
    _ = (moment i n 0 nodes:ℝ) * (z / (E^11 * (L:ℝ)) * y^n / T) := by
      have hb : (base:ℝ) = E^11 * (L:ℝ) * T := by
        rw [base,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
      rw [coeff,Int.cast_mul,Int.cast_natCast,hb]
      change (moment i n 0 nodes:ℝ) * z * y^n / (E^11 * (L:ℝ) * T) = _
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by
      unfold z
      rw [ht,moment_eq,← blend_mul]
      congr 1
      ext j
      simp only [step, mul_pow, div_eq_mul_inv]
      ring

theorem polynomial_link (i : ℕ) (y : ℝ) :
    pval (coeff i) y / base = blend (fun j => approxCos i j y) 0 nodes := by
  unfold approxCos
  rw [pval,sum_div,blend_sum nodes 0
    (fun n j => (cosInt (phase i j n):ℝ)/T * (step j*y)^n / (Nat.factorial n:ℝ))]
  exact sum_congr rfl fun n hn => coefficient_link i n y (mem_range.mp hn)

theorem combine_gain (f g : ℕ → ℝ) (l : List ℤ) (j : ℕ) (hj : j+l.length ≤ 325)
    (h : ∀ k ≤ 324, |f k - g k| ≤ (k:ℝ)^12 / (80^12*L) + 1/10^12) :
    |blend f j l - blend g j l| ≤
      (gain 12 j l:ℝ) / (80^12*L) + (gain 0 j l:ℝ)/10^12 := by
  induction l generalizing j with
  | nil => simp [blend,gain]
  | cons a l ih =>
    rw [List.length_cons] at hj
    rw [blend,blend,add_sub_add_comm,← mul_sub,gain,gain]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h j (by omega)) (abs_nonneg _))
      (ih (j+1) (by omega))).trans ?_
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,
      Nat.cast_pow,pow_zero,Nat.cast_one]
    apply le_of_eq
    ring

theorem cell_error (h : PhaseBatch 0 512) (i : ℕ) {y : ℝ} (hy : |y| ≤ D) :
    |poly nodes (arg i y) - pval (coeff i) y / base| ≤ 20000 := by
  rw [polynomial_link,← blend_poly]
  refine (combine_gain _ _ nodes 0 (by rw [size_nodes]; norm_num [mesh])
    (fun j hj => approx_error h i j hj hy)).trans ?_
  refine (add_le_add
    (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr gain_twelve) (by positivity))
    (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr gain_zero) (by positivity))).trans ?_
  norm_num [L,Nat.factorial]

end PrimeGaps.Fourier.Cert
