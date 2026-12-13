import PrimeGaps07998.SaddleFirst

/-! Partition by the nearest integer to the exact first difference. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Finset Osc Real

def label (X : ℝ) (q : ℤ) := ⌊speed X q + 1/2⌋₊
def arc (Q X : ℝ) (l : ℕ) := (support Q).filter fun q => label X q = l
def gapsize (A : ℝ) := 1/(100000*A)
def spectrum (H : ℝ) := Icc 1 ⌊5*H⌋₊

variable {A Q X H : ℝ} {q : ℤ} {l : ℕ}

theorem Scale.qb (h : Scale A Q) : 2 ≤ Q := by linarith [h.big₂,h.sqm]

theorem Scale.gap (h : Scale A Q) : 0 < gapsize A ∧ gapsize A ≤ 1/100000 := by
  have := h.ap
  unfold gapsize
  exact ⟨by positivity,by gcongr;linarith [h.big]⟩

theorem arc_support : arc Q X l ⊆ support Q := filter_subset _ _

theorem arc_test (hq : 2 ≤ Q) (hx : 0 ≤ X) (hn : q ∈ support Q) :
    q ∈ arc Q X l ↔ l - (1:ℝ)/2 ≤ speed X q ∧ speed X q < l + (1:ℝ)/2 := by
  have hb := (denom_bounds hq hn).1
  have hp : 0 ≤ speed X q := div_nonneg hx (by nlinarith)
  rw [arc,mem_filter,and_iff_right hn,label,Nat.floor_eq_iff (by positivity)]
  constructor <;> intro h <;> constructor <;> linarith

theorem arc_interval (hq : 2 ≤ Q) (hx : 0 ≤ X) : interval (arc Q X l) := by
  intro a ha b hb c hc
  have hs := contiguous a (arc_support ha) b (arc_support hb) hc
  have hl := ((arc_test hq hx (arc_support ha)).mp ha).2
  have hu := ((arc_test hq hx (arc_support hb)).mp hb).1
  apply (arc_test hq hx hs).mpr
  exact ⟨hu.trans (speed_mono hx (by linarith [in_support.mp hs]) (mem_Icc.mp hc).2),
    lt_of_le_of_lt (speed_mono hx (by linarith [in_support.mp (arc_support ha)]) (mem_Icc.mp hc).1) hl⟩

theorem split_arcs (hq : 2 ≤ Q) (hH : 1 ≤ H) (hu : X ≤ H*Q^2) :
    full Q X = (∑ q ∈ arc Q X 0, value Q X q) +
      ∑ l ∈ spectrum H, ∑ q ∈ arc Q X l, value Q X q := by
  have hi : 0 < Q := by linarith
  have hm (q : ℤ) (hn : q ∈ support Q) : label X q ∈ insert 0 (spectrum H) := by
    have hd := (denom_bounds hq hn).1
    have ht : speed X q ≤ 4*H := by
      rw [speed,div_le_iff₀ (lt_of_lt_of_le (by positivity) hd)]
      linarith only [hu,mul_le_mul_of_nonneg_left hd (show 0 ≤ H by linarith)]
    have he : label X q ≤ ⌊5*H⌋₊ := Nat.floor_mono (by linarith)
    simp only [spectrum,mem_insert,mem_Icc];omega
  rw [full,← sum_fiberwise_of_maps_to hm,sum_insert (by simp [spectrum])]
  rfl

theorem arc_zero (h : Scale A Q) (hx : Q^2/1024 ≤ X) :
    ‖∑ q ∈ arc Q X 0, value Q X q‖ ≤ 1800000*A := by
  have hn := h.qp
  have hp : 0 ≤ X := le_trans (by positivity) hx
  refine (first_bound hn hp h.gap.1 1 arc_support (arc_interval h.qb hp) ?_).trans_eq
    (by unfold gapsize;field_simp;ring)
  intro q hq
  have hs := arc_support hq
  have hb := denom_bounds h.qb hs
  have ht : 1/100000 ≤ speed X q := by
    rw [speed,le_div_iff₀ (lt_of_lt_of_le (by positivity) hb.1)]
    linarith [sq_nonneg Q]
  have hu := ((arc_test h.qb hp hs).mp hq).2
  push_cast at *
  constructor <;> linarith [h.gap.2]

end PrimeGaps.Saddle
