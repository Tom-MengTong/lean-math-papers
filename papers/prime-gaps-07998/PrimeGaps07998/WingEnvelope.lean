import PrimeGaps07998.BoxCount
import PrimeGaps07998.RoundTest

/-! The shoulder includes both boundary points in the finite estimate.
Only in the limiting Lebesgue integral do we discard the two singleton sets. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Wings
open MeasureTheory Filter Set
open scoped Topology

def band7 := Icc (-7:ℝ) 7
def charge (δ u : ℝ) := if 1 ≤ |u|+δ then B+δ else 0
def envelope (w : ℝ → ℝ) (δ u : ℝ) := (max (w u) 0 + δ) * (charge δ u + δ)
def reserve (w : ℝ → ℝ) (δ : ℝ) := ∫ u in band7, envelope w δ u
def ceiling (w : ℝ → ℝ) (u : ℝ) := (|w u| + 1) * (B + 2)

theorem charge_pos {δ : ℝ} (hd : 0 < δ) (u : ℝ) : 0 ≤ charge δ u := by
  unfold charge
  split
  · exact add_nonneg B_pos.le hd.le
  · exact le_rfl

theorem envelope_bound (w : ℝ → ℝ) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (u : ℝ) :
    ‖envelope w δ u‖ ≤ ceiling w u := by
  have hc := charge_pos hd u
  have h1 : max (w u) 0 + δ ≤ |w u|+1 :=
    add_le_add (max_le (le_abs_self _) (abs_nonneg _)) hd'
  have h2 : charge δ u + δ ≤ B + 2 := by
    unfold charge
    split <;> linarith [B_pos]
  rw [Real.norm_eq_abs,envelope,ceiling,abs_of_nonneg (mul_nonneg
    (add_nonneg (le_max_right _ _) hd.le) (add_nonneg hc hd.le))]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem envelope_meas {w : ℝ → ℝ} (hw : RegularTest w) (δ : ℝ) :
    Measurable (envelope w δ) := by
  have hc : Measurable (charge δ) := Measurable.ite
    (measurableSet_le measurable_const ((continuous_abs : Continuous (fun v : ℝ => |v|)).measurable.add_const _)) measurable_const measurable_const
  exact ((hw.smooth.continuous.measurable.max measurable_const).add_const _).mul (hc.add_const _)

theorem ceiling_int {w : ℝ → ℝ} (hw : RegularTest w) : IntegrableOn (ceiling w) band7 :=
  ((hw.smooth.continuous.abs.add continuous_const).mul continuous_const).integrableOn_Icc

theorem envelope_int {w : ℝ → ℝ} (hw : RegularTest w) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    IntegrableOn (envelope w δ) band7 :=
  (ceiling_int hw).mono' (envelope_meas hw _).aestronglyMeasurable
    (Eventually.of_forall (envelope_bound w hd hd'))

def target (w : ℝ → ℝ) (u : ℝ) := B * ({v : ℝ | 1 < |v|}.indicator (fun v => max (w v) 0) u)

theorem envelope_limit (w : ℝ → ℝ) {u : ℝ} (hu : |u| ≠ 1) :
    Tendsto (fun δ => envelope w δ u) (𝓝[>] 0) (𝓝 (target w u)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have hi : Tendsto (fun δ : ℝ => |u| + δ) (𝓝 0) (𝓝 |u|) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).const_add |u|
  rcases hu.lt_or_gt with hu'|hu'
  · have h : Tendsto (fun δ : ℝ => (max (w u) 0 + δ) * (0+δ)) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun δ : ℝ => (max (w u) 0 + δ) * (0+δ)) by
        fun_prop).continuousAt (x := 0) |>.tendsto
    simp only [target,indicator_of_notMem (show u ∉ {v : ℝ | 1 < |v|} from not_lt.mpr hu'.le),mul_zero]
    refine h.congr' ?_
    filter_upwards [hi.eventually (gt_mem_nhds hu')] with δ hδ
    unfold envelope charge
    split <;> first | rfl | linarith
  · have h : Tendsto (fun δ : ℝ => (max (w u) 0 + δ) * (B+δ+δ)) (𝓝 0)
        (𝓝 (B*max (w u) 0)) := by
      simpa [mul_comm] using (show Continuous (fun δ : ℝ => (max (w u) 0 + δ) * (B+δ+δ)) by
        fun_prop).continuousAt (x := 0) |>.tendsto
    simp only [target,indicator_of_mem (show u ∈ {v : ℝ | 1 < |v|} from hu')]
    refine h.congr' ?_
    filter_upwards [hi.eventually (lt_mem_nhds hu')] with δ hδ
    unfold envelope charge
    split <;> first | rfl | rename_i ho; exact (ho (le_of_lt hδ)).elim

theorem target_integral {w : ℝ → ℝ} (hw : RegularTest w) :
    (∫ u in band7, target w u) = B * (data w).wing := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold target
    rw [integral_const_mul,integral_indicator (measurableSet_lt measurable_const (continuous_abs : Continuous (fun v : ℝ => |v|)).measurable)]
    rfl
  · intro u hu
    have h : 6 ≤ |u| := by
      by_contra! hh
      exact hu (abs_le.mp (hh.le.trans (by norm_num : (6:ℝ) ≤ 7)))
    unfold target
    simp [Set.indicator,hw.vanishes _ h]

theorem reserve_limit {w : ℝ → ℝ} (hw : RegularTest w) :
    Tendsto (reserve w) (𝓝[>] 0) (𝓝 (B * (data w).wing)) := by
  rw [← target_integral hw]
  refine tendsto_integral_filter_of_dominated_convergence (F := envelope w) (ceiling w)
    (Eventually.of_forall fun δ => (envelope_meas hw δ).aestronglyMeasurable)
    ?_ (ceiling_int hw) ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with δ hd hd'
    exact Eventually.of_forall (envelope_bound w hd (le_of_lt hd'))
  · have h (a : ℝ) : ∀ᵐ u : ℝ, u ≠ a := by simp [ae_iff]
    apply ae_restrict_of_ae
    filter_upwards [h 1,h (-1)] with u hu hv
    apply envelope_limit
    rcases le_total 0 u with h0|h0
    · rwa [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0]
      exact fun he => hv (by linarith)

end PrimeGaps.Wings
