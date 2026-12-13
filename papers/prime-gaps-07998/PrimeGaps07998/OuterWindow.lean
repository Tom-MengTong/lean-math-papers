import PrimeGaps07998.WindowAtoms
import PrimeGaps07998.Sliding
import PrimeGaps07998.EmptyCore

/-! The sharp short-interval input is used for actual primes only.
All higher powers, including those in the core, are charged separately. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Wings
open Finset Filter PositiveSide
open scoped Topology

theorem box_local (hB : PrimeBoxes) {w : ℝ → ℝ} (hw : RegularTest w)
    {a t δ : ℝ} (ha : 0 < a) (ht : a < t) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ¬ hit x t → ∀ u : ℝ, |u| ≤ 7 → ∀ S : Finset ℕ,
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, u ∈ Set.Ico (coord a x n - step a δ x) (coord a x n)) →
      ∑ n ∈ S, wt n * w (coord a x n) ≤ envelope w δ u := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1 ((primes_weighted hB hd).and (high_small hd))
  obtain ⟨ρ,hρ,hmod⟩ := Metric.uniformContinuous_iff.mp
    (hw.compact.uniformContinuous_of_continuous hw.smooth.continuous) δ hd
  filter_upwards [eventually_gt_atTop 0,logM_atTop.eventually (eventually_gt_atTop 0),
    fits_all ha hd Y,empty_core ha ht,(step_zero ha hd).eventually_le_const hd,
    (step_zero ha hd).eventually (gt_mem_nhds hρ)]
    with x hx hl hfit hcore hr hs hmiss u hu S hn hub
  obtain ⟨hy,hf⟩ := hfit u hu
  obtain ⟨hp,hq⟩ := hY _ hy
  have hbox (n) (hn' : n ∈ S) : Box (start a x u) n := by
    obtain ⟨hlo,hhi⟩ := hub n hn'
    exact fits_box ha hd hx hl hf (hn n hn') hhi (by linarith)
  refine envelope_local w hd hr S (coord a x) hub ?_ (fun n _ => hcore hmiss n)
    (hp _ (fun n h => hbox n (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2))
    (hq _ (fun n h => hbox n (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2))
  intro n hn'
  obtain ⟨hlo,hhi⟩ := hub n hn'
  have hdis : dist (coord a x n) u < ρ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hhi)]
    linarith
  have he := hmod hdis
  rw [Real.dist_eq] at he
  linarith [(abs_lt.mp he).2]

theorem sliding_bound (hB : PrimeBoxes) {w : ℝ → ℝ} (hw : RegularTest w)
    {a t δ : ℝ} (ha : 0 < a) (ht : a < t) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ¬ hit x t →
      (primeSum (window w a x)).re ≤ logM x * ((1+δ)*a*reserve w δ) := by
  filter_upwards [eventually_gt_atTop 0,logM_atTop.eventually (eventually_gt_atTop 0),
    box_local hB hw ha ht hd,(step_zero ha hd).eventually_le_const zero_lt_one]
    with x hx hl hloc hr hmiss
  obtain ⟨S,hs,he⟩ := window_atoms hw hx (bandwidth_pos ha hx hl)
  have h := sliding hw hd hd' (pos_step ha hd hl) hr S (coord a x)
    (fun n => wt n * w (coord a x n)) (fun n hn => (hs n hn).2)
    (fun u hu => hloc hmiss u hu _
      (fun n hn => (hs n (mem_filter.mp hn).1).1)
      (fun n hn => (mem_filter.mp hn).2))
  rw [step,one_div,inv_mul_le_iff₀ (by positivity)] at h
  rw [he]
  exact h.trans_eq (by ring)

theorem outer_prime (hB : PrimeBoxes) {w : ℝ → ℝ} (hw : RegularTest w)
    {a t ε : ℝ} (ha : 0 < a) (ht : a < t) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ¬ hit x t →
      (primeSum (window w a x)).re ≤ logM x * (a * B * (data w).wing + ε) := by
  have hh : Tendsto (fun δ => (1+δ)*a*reserve w δ) (𝓝[>] 0) (𝓝 (a*B*(data w).wing)) := by
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero,one_mul,mul_assoc] using (((hid.const_add 1).mul_const a).mul
      (reserve_limit hw))
  have hd : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 :=
    eventually_mem_nhdsWithin.and
      ((show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually_le_const
        zero_lt_one)
  obtain ⟨δ,⟨hd,hd'⟩,hc⟩ := (hd.and (hh.eventually_le_const (lt_add_of_pos_right _ he))).exists
  filter_upwards [logM_atTop.eventually (eventually_ge_atTop 0),sliding_bound hB hw ha ht hd hd']
    with x hl hx hmiss
  exact (hx hmiss).trans (mul_le_mul_of_nonneg_left hc hl)

end PrimeGaps.Wings
