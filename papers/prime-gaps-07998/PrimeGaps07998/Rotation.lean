import PrimeGaps07998.TableApprox

/-! Each phase includes its original frequency and the derivative rotation.
Only the angular increment in the Taylor polynomial uses R/Q. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier.Cert
open Finset
open scoped Real

def angle (i j : ℕ) : ℝ := π*((2*i+1:ℝ)*j)/N
def step (j : ℕ) : ℝ := (R:ℝ)*j/E
def arg (i : ℕ) (y : ℝ) := (2*i+1+y/D)/(2*(N:ℝ))

theorem rotation_cos (i j n : ℕ) :
    Real.cos (π * (phase i j n:ℝ) / N) = Real.cos (angle i j + n*(π/2)) := by
  let q := ((2*i+1)*j+128*n) / 512
  have he : (phase i j n : ℝ) + 512 * q = (2*i+1:ℝ)*j + 128*n := by
    exact_mod_cast Nat.mod_add_div ((2*i+1)*j+128*n) 512
  have hm : angle i j + n*(π/2) =
      π * (phase i j n:ℝ) / N + q * (2*π) := by
    unfold angle N
    push_cast
    linarith only [congrArg (fun v : ℝ => v*π) he]
  rw [hm,Real.cos_add_nat_mul_two_pi]

theorem rotation_bound (h : PhaseBatch 0 512) (i j n : ℕ) :
    |(cosInt (phase i j n):ℝ)/T - Real.cos (angle i j + n*(π/2))| ≤ 1 / 10^15 := by
  rw [← rotation_cos]
  exact cosine_table h _ (Nat.mod_lt _ (by norm_num : 0 < 512))

theorem step_bound {y : ℝ} (hy : |y| ≤ D) (j : ℕ) :
    |step j * y| ≤ (j:ℝ)/80 := by
  have hs : 0 ≤ step j := by unfold step; positivity
  rw [abs_mul,abs_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left hy hs).trans ?_
  norm_num [step,E,W,Q,D,N,R]
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem shift_error {y : ℝ} (hy : |y| ≤ D) (i j : ℕ) (hj : j ≤ 324) :
    |Real.cos (2*π*arg i y*j) - Real.cos (angle i j + step j*y)| ≤ 2/10^18 := by
  have hj' : (j:ℝ) ≤ 324 := by exact_mod_cast hj
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [show 2*π*arg i y*j - (angle i j + step j*y) =
    (π-(R:ℝ)/Q)*j*y/(N*D:ℝ) by norm_num [arg,angle,step,E,W,Q,N,D]; ring]
  rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
    abs_of_pos (by norm_num [N,D] : (0:ℝ)<N*D)]
  have hh := mul_le_mul (mul_le_mul ratio_pi hj' (Nat.cast_nonneg (α := ℝ) j) (by positivity))
    hy (abs_nonneg _) (by positivity)
  rw [div_le_iff₀ (by norm_num [N,D] : (0:ℝ)<N*D)]
  exact hh.trans (by norm_num [N,D])

theorem bounded_coeff {x : ℝ} (hx : |x| ≤ 5) :
    (∑ k ∈ range 12, |x|^k / Nat.factorial k) ≤ 150 := by
  refine (sum_le_sum (s := range 12) (fun k _ =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx k)
      (Nat.cast_nonneg (α := ℝ) (Nat.factorial k)))).trans ?_
  norm_num [sum_range_succ,Nat.factorial]

end PrimeGaps.Fourier.Cert
