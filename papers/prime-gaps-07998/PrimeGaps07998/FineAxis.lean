import PrimeGaps07998.PowerScales

/-! A monotone index on the integers with mesh (log 2)/32. All products of at most sixteen factors have relative width at most 3/2. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free

def batch (n : ℕ) := ⌊32 * log (max (n:ℝ) 1) / log 2⌋₊
def level (L : ℝ) (j : ℕ) := j * log 2 / (32*L)
def mesh := exp (log 2 / 32)

theorem log_two : 0 < log 2 := log_pos (by norm_num)
theorem batch_mono : Monotone batch := by
  intro a b h
  refine Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) log_two.le)
  exact log_le_log (by positivity) (max_le_max (Nat.cast_le.mpr h) le_rfl)

theorem level_nonneg {L : ℝ} (h : 0 < L) (j : ℕ) : 0 ≤ level L j :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) log_two.le) (by positivity)

theorem mesh_bound {n : ℕ} (hn : n ≤ 16) : mesh ^ n ≤ 3/2 := by
  have hp : 1 ≤ mesh := one_le_exp_iff.mpr (by linarith [log_two])
  refine (pow_le_pow_right₀ hp hn).trans ?_
  have h : (mesh ^ 16)^2 = 2 := by
    rw [← pow_mul,mesh,← exp_nat_mul,show ((16*2 : ℕ):ℝ)*(log 2/32) = log 2 by
      push_cast;ring,exp_log (by norm_num)]
  nlinarith

theorem level_interval {L : ℝ} (hl : 0 < L) {n j : ℕ} (hn : 0 < n) (he : batch n = j) :
    p L (level L j) ≤ n ∧ (n:ℝ) ≤ p L (level L j)*mesh := by
  have h₁ := log_two
  have h₂ : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold batch at he
  rw [max_eq_left (by exact_mod_cast hn : (1:ℝ) ≤ n)] at he
  have hx : (j:ℝ) * log 2 ≤ 32 * log n := by
    apply (le_div_iff₀ h₁).mp
    rw [← he]
    exact Nat.floor_le (div_nonneg (mul_nonneg (by norm_num)
      (log_nonneg (by exact_mod_cast hn))) h₁.le)
  have hy : 32 * log n < ((j:ℝ)+1) * log 2 := by
    rw [← div_lt_iff₀ h₁,← he]
    exact Nat.lt_floor_add_one _
  have hz : level L j * L = j * log 2 / 32 := by unfold level;field_simp
  rw [p,hz,mesh,← exp_add,← log_le_log_iff (exp_pos _) h₂,log_exp,
    ← log_le_log_iff h₂ (exp_pos _),log_exp]
  constructor <;> linarith

theorem batch_le {L : ℝ} (hl : 0 < L) {n : ℕ} (hn : (n:ℝ) ≤ p L 2) :
    batch n ≤ ⌊128 * L⌋₊ := by
  apply Nat.floor_mono
  have hlog : 1/2 ≤ log 2 := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have hh := log_le_log (by positivity) (max_le hn (pone hl.le (by norm_num)))
  rw [plog] at hh
  rw [div_le_iff₀ log_two]
  nlinarith

end PrimeGaps.HB
