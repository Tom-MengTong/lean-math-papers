import PrimeGaps07998.Mertens
import PrimeGaps07998.Intervals
import Mathlib.Analysis.Real.Sqrt

/-!
# The residual term (1a) with the exact γ normalization

The harmonic norm is displayed explicitly. The remaining analytic input
for this part is a bounded norm of the second genuine prefix.
-/
noncomputable section
namespace PrimeGaps
open Finset Filter

theorem weighted_sum_le (N : ℕ) (ν : Column) :
    (∑ n ∈ Icc 1 N, |ν n| / n) ≤
      Real.sqrt (harm N ν ν) * Real.sqrt (harmonic N) := by
  let f := fun n : ℕ => ν n * ν n / n
  let g := fun n : ℕ => (n : ℝ)⁻¹
  have hf (n) : 0 ≤ f n := div_nonneg (mul_self_nonneg _) (by positivity)
  have hg (n) : 0 ≤ g n := by unfold g; positivity
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le (Icc 1 N) hf hg)
  apply le_of_eq
  refine sum_congr rfl fun n _ => ?_
  rw [div_eq_mul_inv (ν n * ν n), ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, mul_assoc, Real.mul_self_sqrt (by positivity),div_eq_mul_inv]

def residual (K D : Finset ℕ) (N : ℕ) (L h : ℝ) (f ν y : Column) : ℝ :=
  -h * ∑ n ∈ Icc 1 N, ∑ q ∈ D, (ν n / n * delta (y n)) * (coeff K L f q / q)

theorem residual_zero {K D : Finset ℕ} (hc : Covers K D) (hu : 1 ∈ K)
    (N : ℕ) (L h : ℝ) (f ν y : Column) (hf : f 1 = 0) :
    residual K D N L h f ν y = 0 := by
  have he := harmonic_residual hc hu L h f ν (delta ∘ y) (Icc 1 N)
  simp only [Function.comp_apply,hf,mul_zero,zero_div,neg_zero,zero_mul] at he
  exact he

theorem residual_bound {K D : Finset ℕ} (hc : Covers K D) (hu : 1 ∈ K)
    {N : ℕ} {L h : ℝ} {f ν y : Column} (hl : 1 ≤ L) (hN : Real.log N ≤ L)
    (hy : ∀ n ∈ Icc 1 N, 1 ≤ y n) :
    |residual K D N L h f ν y| ≤
      7 * |h * f 1| * Real.sqrt (harm N ν ν) * Real.sqrt 2 / Real.sqrt L := by
  have hp : 0 < L := zero_lt_one.trans_le hl
  have ht : |∑ n ∈ Icc 1 N, ν n / n * delta (y n)| ≤
      7 * (Real.sqrt (harm N ν ν) * (Real.sqrt 2 * Real.sqrt L)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ Icc 1 N, 7 * (|ν n| / n) := by
        refine sum_le_sum fun n hn => ?_
        rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),mul_comm]
        exact mul_le_mul_of_nonneg_right (delta_abs (hy _ hn)) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum,← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (weighted_sum_le N ν).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
        linarith [harmonic_le_one_add_log N]
  have he : residual K D N L h f ν y =
      -(h * f 1 / L) * ∑ n ∈ Icc 1 N, ν n / n * delta (y n) :=
    harmonic_residual hc hu L h f ν (delta ∘ y) _
  rw [he,abs_mul,abs_neg,abs_div,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ |h*f 1| / L)).trans_eq ?_
  have hq := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

theorem residual_eventual {A B : ℝ} (ha : 0 ≤ A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (K D : Finset ℕ) (N : ℕ) (h : ℝ) (f ν y : Column),
      Covers K D → 1 ∈ K → Real.log N ≤ L → (∀ n ∈ Icc 1 N, 1 ≤ y n) →
      |h * f 1| ≤ A * Real.exp L → harm N ν ν ≤ B →
      |residual K D N L h f ν y| ≤ ε * Real.exp L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (7 * A * Real.sqrt B * Real.sqrt 2 / ε))] with L hL hl
  intro K D N h f ν y hc hu hN hy hh hb
  have hp : 0 < Real.sqrt L := Real.sqrt_pos.mpr (zero_lt_one.trans_le hL)
  apply (residual_bound (h := h) (ν := ν) (f := f) hc hu hL hN hy).trans
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ 7 * (A * Real.exp L) * Real.sqrt B * Real.sqrt 2 := by gcongr
    _ = (7 * A * Real.sqrt B * Real.sqrt 2) * Real.exp L := by ring
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hl) (Real.exp_pos L).le
      linarith only [h']

end PrimeGaps
