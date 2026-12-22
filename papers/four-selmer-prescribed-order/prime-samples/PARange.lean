import PAInterval

/-! Fit all prime-square moduli into both ends of the interval BV
estimate. A logarithmic cutoff is sufficient. -/
open Finset Real Filter Topology
namespace FourSelmer.PrimeSample
noncomputable section

def trim (x : ℝ) := ⌊(log (x/2))^2⌋₊ + 1

theorem trim_pos (x : ℝ) : 0 < trim x := Nat.succ_pos _

theorem trim_lower (x : ℝ) : (log (x/2))^2 ≤ (trim x:ℝ) := by
  unfold trim
  push_cast
  exact (Nat.lt_floor_add_one _).le

lemma tendsto_half : Tendsto (fun x : ℝ => x/2) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num)

lemma trim_fits (M : ℕ) [NeZero M] :
    ∀ᶠ x : ℝ in atTop, (trim x:ℝ) ≤ x/2 ∧
      M * (trim x * trim x) ≤ ⌊(x/2)^(1/4:ℝ)⌋₊ := by
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have b := (isLittleO_log_rpow_rpow_atTop (s:=1/4) (4:ℕ) (by norm_num)).bound
    (show (0:ℝ) < 1 / (4*M) by positivity)
  filter_upwards [tendsto_half.eventually b,tendsto_half.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp tendsto_half).eventually (eventually_ge_atTop 1)] with x hx hy hl
  change 1 ≤ log (x/2) at hl
  have hy0 : 0 < x/2 := by linarith
  simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ (x/2)^(1/4:ℝ)),abs_of_nonneg (by positivity : (0:ℝ) ≤ log (x/2)^4)] at hx
  have u : (trim x:ℝ) ≤ 2 * log (x/2)^2 := by
    unfold trim
    push_cast
    linarith [Nat.floor_le (sq_nonneg (log (x/2))),one_le_pow₀ hl (n:=2)]
  have g : ((M * (trim x * trim x):ℕ):ℝ) ≤ (x/2)^(1/4:ℝ) := by
    push_cast
    calc
      _ ≤ M * (2*log (x/2)^2*(2*log (x/2)^2)) := by gcongr
      _ = 4*M*log (x/2)^4 := by ring
      _ ≤ _ := by
        rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hx
        rwa [mul_comm]
  refine ⟨?_,Nat.le_floor g⟩
  have e : trim x ≤ M * (trim x * trim x) := by
    exact (Nat.le_mul_of_pos_right _ (trim_pos x)).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  have ht := Real.rpow_le_rpow_of_exponent_le hy (show (1/4:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at ht
  exact (Nat.cast_le.mpr e).trans (g.trans ht)

#print axioms trim_fits
end
end FourSelmer.PrimeSample
