import PrimeGaps07998.WindowBox

/-! The open lower end of a prime-free interval is kept on the left wing.
Only the open core |v| < 1 is excluded. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Wings
open Filter
open scoped Topology

theorem exp_core {r a t : ℝ} (hr : 0 < r) (ha : 0 < a) (ht : a < t)
    (hb : r ≤ 1 - a/t) : Real.exp r ≤ 1 + (t/a)*r := by
  have ht' := ha.trans ht
  have h1 : 0 < 1-r := by linarith [div_pos ha ht']
  have he := Real.add_one_le_exp (-r)
  rw [Real.exp_neg] at he
  have h2 : Real.exp r ≤ 1/(1-r) := by
    rw [le_div_iff₀ h1,← le_div_iff₀' (Real.exp_pos _),one_div]
    linarith
  have h3 : 1/(1-r) ≤ t/a := by
    rw [div_le_div_iff₀ h1 ha]
    linarith [(div_le_iff₀ ht').mp (show a/t ≤ 1-r by linarith)]
  calc
    _ ≤ 1/(1-r) := h2
    _ = 1 + 1/(1-r) * r := by field_simp; ring
    _ ≤ _ := by gcongr

theorem length_eq {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (t : ℝ) :
    x * ((t/a)*(2/bandwidth a x)) = t * gapScale x := by
  have hs := Real.sqrt_pos.mpr hx
  rw [bandwidth,gapScale,logM,Real.log_sqrt hx.le,div_div_eq_mul_div]
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring

theorem empty_core {a t : ℝ} (ha : 0 < a) (ht : a < t) :
    ∀ᶠ x : ℝ in atTop, ¬ hit x t → ∀ n : ℕ, n.Prime → 1 ≤ |coord a x n| := by
  have hp : 0 < 1-a/t := sub_pos.mpr ((div_lt_one (ha.trans ht)).mpr ht)
  filter_upwards [eventually_gt_atTop 0,logM_atTop.eventually (eventually_gt_atTop 0),
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (bandwidth_grows ha)).eventually_le_const hp]
    with x hx hl hb hmiss n hn
  have hT := bandwidth_pos ha hx hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn.pos
  by_contra! h
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  unfold coord at h1 h2
  have hc : Real.log x < Real.log n := by
    by_contra! ho
    linarith [mul_nonpos_of_nonneg_of_nonpos hT.le (sub_nonpos.mpr ho)]
  have he : Real.log n - Real.log x ≤ 2/bandwidth a x :=
    (le_div_iff₀ hT).mpr (by linarith)
  apply hmiss
  refine ⟨n,hn,(Real.log_lt_log_iff hx hn').mp hc,?_⟩
  have hv := (Real.exp_le_exp.mpr he).trans (exp_core (by positivity) ha ht hb)
  rw [Real.exp_sub, Real.exp_log hn', Real.exp_log hx,div_le_iff₀ hx] at hv
  rw [← length_eq hx ha t]
  linarith only [hv]

end PrimeGaps.Wings
