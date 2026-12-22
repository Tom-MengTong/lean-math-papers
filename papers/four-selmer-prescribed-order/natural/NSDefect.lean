import NSBounds

/-! Uniform control of the finite Pochhammer factors, including the
boundary k = m. -/
open Real Finset Filter Topology FourSelmer.Flip
noncomputable section
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

lemma d_step (n : ℕ) : (D (n+1):ℝ) = (D n:ℝ)*(1-q^(n+1)) := by
  simp [D,prod_range_succ]

lemma d_error_finite {m n : ℕ} (h : m ≤ n) :
    0 ≤ (D m:ℝ)-(D n:ℝ) ∧ (D m:ℝ)-(D n:ℝ) ≤ q^m-q^n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [d_step, pow_succ]
    have a : 0 ≤ (D n:ℝ) * q^n := by have : 0 < (D n:ℝ) := by linarith [D_bounds.1 n]
                                     positivity
    have b := mul_le_mul_of_nonneg_right (d_upper n) (show 0 ≤ q^n by positivity)
    constructor <;> linarith

lemma d_error (m : ℕ) :
    0 ≤ (D m:ℝ)-prodLimit D ∧ (D m:ℝ)-prodLimit D ≤ q^m := by
  have t := tendsto_const_nhds (x := (D m:ℝ)) |>.sub D_bounds.2.2
  constructor
  · exact ge_of_tendsto t (eventually_atTop.2 ⟨m,fun _ h => (d_error_finite h).1⟩)
  · refine le_of_tendsto t (eventually_atTop.2 ⟨m,fun n h => (d_error_finite h).2.trans ?_⟩)
    exact sub_le_self _ (by positivity)

def profile (k : ℕ) := q^(k^2)/(E k:ℝ)
def padded (m k : ℕ) := if k ≤ m then prodLimit D * weight m k else 0

lemma profile_bounds (k : ℕ) : 0 ≤ profile k ∧ profile k ≤ 4*q^(k^2) := by
  have e : 0 < (E k:ℝ) := by linarith [E_bounds.1 k]
  rw [profile]
  refine ⟨by positivity, (div_le_iff₀ e).2 ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (E_bounds.1 k) (show 0 ≤ q^(k^2) by positivity)]

lemma exp_bound (m k : ℕ) : q^(k^2)*q^(m-k) ≤ 2*q^m*q^k := by
  have a : 2*k ≤ k^2+1 := by nlinarith [sq_nonneg ((k:ℤ)-1)]
  have b : m+k ≤ (k^2+(m-k))+1 := by omega
  have e := pow_le_pow_of_le_one (by norm_num : 0 ≤ q) (by norm_num) b
  rw [pow_succ,pow_add,pow_add] at e
  linarith

lemma defect (m k : ℕ) : 0 ≤ profile k - padded m k ∧
    profile k - padded m k ≤ 32*q^m*q^k := by
  have a := exp_bound m k
  by_cases h : k ≤ m
  · have u : profile k - padded m k = weight m k * ((D (m-k):ℝ)-prodLimit D) := by
      have p : 0 < (D (m-k):ℝ) := by linarith [D_bounds.1 (m-k)]
      have t : 0 < (E k:ℝ) := by linarith [E_bounds.1 k]
      rw [padded, ite_eq_left h, profile,weight]
      field_simp
    rw [u]
    have e := d_error (m-k)
    refine ⟨mul_nonneg (w_pos _ _).le e.1,?_⟩
    refine (mul_le_mul (w_bounds _ _).2 e.2 e.1 (by positivity)).trans ?_
    linarith only [a]
  · rw [padded, ite_eq_right h,sub_zero]
    rw [Nat.sub_eq_zero_of_le (by omega : m ≤ k),pow_zero,mul_one] at a
    exact ⟨(profile_bounds k).1,by linarith [(profile_bounds k).2,(profile_bounds k).1]⟩

#print axioms d_error
#print axioms defect
end FourSelmer.Natural
