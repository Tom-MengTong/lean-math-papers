import PrimeGaps07998.RosserLift

/-!
# The outer short-interval estimate, with no sieve hypothesis

Combine the Rosser departure from the main term, the exact comparison
formula, and the reciprocal rectangle bound, in that order.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Real Fejer Masks Filter
variable {L : ℝ}

theorem base_bound (hl : 4 ≤ L) (hv : 1000*overhead ≤ L) :
    Bound (rows L) (cols L) (delta L) (rectanglePrice L 0.0005) := by
  intro u w hu hw
  rw [← Real.norm_eq_abs,← Complex.norm_real,
    lift_exact (by linarith) (by linarith)]
  have hs : Ends L (exp L^2) (exp L^2 + exp L) := by
    have h₁ := exp_pos L
    have h₂ : exp L ≤ exp L^2 := le_self_pow₀ (one_le_exp_iff.mpr (by linarith)) (by decide)
    exact ⟨hl,by linarith,by linarith,by linarith,by linarith⟩
  have hh := logarithmic_size (L:=L) (x:=0.994) (y:=0.251) (u:=0.0005)
    (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hp : 0 ≤ L := by linarith
  have hn : (length L 0.994:ℝ) ≤ exp (0.994*L) := Nat.floor_le (exp_pos _).le
  have hq : (length L 0.251:ℝ) ≤ exp (0.251*L) := Nat.floor_le (exp_pos _).le
  have h := uniform_rectangle (V:=lift L 0.250 w) (W:=lift L 0.993 u)
    (B:=1) (D:=1) hs (by norm_num : (0.0005:ℝ) ≤ 1/400) hh hn hq
    (one_le_exp_iff.mpr (by positivity)) (one_le_exp_iff.mpr (by positivity))
    zero_le_one zero_le_one (fun r _ => lift_bound _ _ hw r) (fun n _ => lift_bound _ _ hu n)
  simpa only [one_mul] using h

theorem error_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, |error L| ≤ ε * exp L/L := by
  obtain ⟨d,hd⟩ := transfer_price
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (1000*overhead),
    power_absorb_log (d+4) (by norm_num : (0.999:ℝ) < 1) he
      (7^d * (25*boundConstant))] with L hl hv h
  let k := Nat.log 2 (rows L).card + 1
  have hh : ((rows L).card:ℝ) ≤ exp (2*L) :=
    side_size (t:=0.993) (by linarith)
  have hk : (k:ℝ) + 2 ≤ 7 * L := by
    simp only [k,Nat.cast_add,Nat.cast_one]
    linarith only [hl,log_cap (by linarith : 1 ≤ L) hh]
  have hx := hd L _ k (by linarith) (rectanglePrice_nn _ _)
    (Nat.lt_pow_succ_log_self (by decide) _) (base_bound hl hv)
  refine hx.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk d)
    (rectanglePrice_nn _ _)).trans ?_)
  refine le_trans (le_of_eq ?_) h
  rw [rectanglePrice,uniform,mul_pow,pow_add]
  norm_num
  ring

theorem on_square {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ((Wings.slice (exp L^2)).card:ℝ) ≤
      (18/11+ε)*exp L/L := by
  filter_upwards [eventually_ge_atTop threshold,error_small he] with L hl h
  refine (window hl).trans ((add_le_add_right ((le_abs_self _).trans h) _).trans_eq ?_)
  ring

/-- Unconditional, with arbitrary real left endpoint and both floors. -/
theorem short : Wings.ShortPrimes := by
  intro δ hd
  have hev := ((tendsto_log_atTop.comp tendsto_sqrt_atTop).eventually
    (on_square (half_pos hd)))
  filter_upwards [hev,eventually_gt_atTop (0:ℝ)] with y h hy
  change ((Wings.slice (exp (log (√y))^2)).card:ℝ) ≤
    (18/11+δ/2)*exp (log (√y))/log (√y) at h
  rw [exp_log (sqrt_pos.mpr hy),sq_sqrt hy.le,log_sqrt hy.le,Wings.slice_card] at h
  exact h.trans_eq (by ring)

end PrimeGaps.Rosser
