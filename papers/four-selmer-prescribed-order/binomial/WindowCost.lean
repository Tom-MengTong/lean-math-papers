import PeriodManuscript
open Real Filter Finset
noncomputable section
namespace FourSelmer.Signs

theorem coefficient {l : ℤ} (hl : l ≠ 0) {q : ℕ} (h : (l.natAbs : ℝ) < q) :
    (l:ZMod q) ≠ 0 := by
  intro he
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd l q).mp he
  have hc : q ∣ l.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (not_le_of_gt (show l.natAbs < q by exact_mod_cast h))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hl) hc)

theorem large_factor (n : ℕ) : ∀ᶠ h : ℕ in atTop, (n:ℝ) ≤ cutoff h / 2 := by
  filter_upwards [eventually_ge_atTop n] with h hn
  unfold cutoff
  have h' : (n:ℝ) ≤ h := by exact_mod_cast hn
  linarith [add_one_le_exp (80*(h:ℝ)),Nat.cast_nonneg (α:=ℝ) n]

theorem crt_cost {κ X : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hx : exp 1 ≤ X) (r : ℝ) (hh : 1 ≤ height κ X) :
    let h := height κ X
    5*(2*h:ℕ)/(cutoff h/2) ≤ Replace.logCost 20 (4/κ) ⌈r⌉₊ / (log X)^r := by
  intro h
  have hx' : 1 ≤ X := by linarith [add_one_le_exp (1:ℝ)]
  have hL := log_le_log (exp_pos 1) hx
  rw [log_exp] at hL
  have hl : 0 < log X := by linarith
  have ha := height_bounds hk hx' hh
  have hu' : κ ≤ 1 := by norm_num at hu ⊢; linarith
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hh'' : (h:ℝ) ≤ log X := by
    have : (h:ℝ)^2 ≤ κ*log X := ha.1
    nlinarith
  have hpow : (log X)^r ≤ (log X)^⌈r⌉₊ := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hL (Nat.le_ceil r)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (Replace.log_absorb (Nat.cast_nonneg _) hl.le ha.2
    (by norm_num : (0:ℝ) ≤ 20) (by positivity) ⌈r⌉₊)
  rw [show 5*(↑(2*h:ℕ):ℝ)/(cutoff h/2) = 20*h*exp (-(80*(h:ℝ))) by
    unfold cutoff; rw [exp_neg]; push_cast; ring]
  have he : exp (-(80*(h:ℝ))) ≤ exp (-6*(h:ℝ)) := exp_le_exp.mpr (by linarith)
  change _ ≤ 20*log X*exp (-6*(h:ℝ))*(log X)^⌈r⌉₊
  gcongr
#print axioms crt_cost
end FourSelmer.Signs
