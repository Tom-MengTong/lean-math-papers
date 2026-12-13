import PrimeGaps07998.Grouping

/-!
# ARITHMETIC (2) before and after re-blocking

All terminating decimals in this file have type ℝ. The high route is
restricted to the two sources in the paper. A bound by H alone is not
enough. The selected slot is guaranteed to be longer than M^H.
-/
noncomputable section
namespace PrimeGaps.Grouping
open Finset

def α : ℝ := 1/10^10
def lower (t : ℝ) := t + α
def upper (t : ℝ) := 1 - 3*t - α

structure Before (d s : ℝ) : Prop where
  dlo : 0.1 ≤ d
  dhi : d ≤ 0.20561
  slo : 4/7 - α ≤ s
  shi : s ≤ 0.829
  first : 0.00000875 ≤ s - 18*d + 3
  second : 0.00000125 ≤ s - 3*d

structure Range (d s : ℝ) : Prop where
  dlo : 0.09999 ≤ d
  dhi : d ≤ 0.20562
  slo : 0.57 ≤ s
  shi : s ≤ 0.83
  first : 8 / 10^6 < s - 18*d + 3
  second : 1 / 10^6 < s - 3*d

/-- Sufficient room for both changes of lower-end exponents. -/
theorem Before.after {d s d' s' : ℝ} (h : Before d s)
    (hd : |d'-d| ≤ 1/10^8) (hs : |s'-s| ≤ 1/10^8) : Range d' s' := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  unfold α at h3
  constructor <;> linarith

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {w : ι → ℝ} {d z : ℝ}

def Route (I : Finset ι) (w : ι → ℝ) (d t : ℝ) : Prop :=
  Split I w (lower t) (upper t) ∨ ∃ i ∈ I,
    0.2055 < w i ∧ upper t < w i ∧
    (∀ j ∈ I, upper t < w j → w i ≤ w j) ∧
    (rest I w i < lower t ∨ Before d (rest I w i))

theorem low (hw : ∀ i ∈ I, 0 ≤ w i) (ht : ∑ i ∈ I, w i = 1 + d)
    (hd : -0.01 ≤ d) (he : d ≤ 0.1999995) : Route I w d (max 0.1 d) := by
  let t := max 0.1 d
  have hmin : 0.1 ≤ t := le_max_left _ _
  have hmax : t ≤ 0.1999995 := max_le (by norm_num) he
  by_cases h : Split I w (lower t) (upper t)
  · exact .inl h
  right
  have hs := small_total h ∅ (empty_subset _)
    (by rw [sum_empty]; unfold lower α; linarith)
    (by rw [sum_empty]; unfold lower upper α; linarith)
    (by rw [sum_empty]; unfold lower upper α; linarith)
  have h₀ : 0 ≤ ∑ i ∈ small I w (lower t), w i :=
    sum_nonneg fun i hi => hw i (mem_filter.mp hi).1
  obtain ⟨i,hi,hu,hshort,hcase⟩ := shortest h (by unfold lower upper α; linarith)
    hw ht (by unfold lower α; linarith) hs h₀
  refine ⟨i,hi,lt_trans (by unfold upper α; linarith : 0.2055 < upper t) hu,hu,hshort,?_⟩
  rcases hcase with h1|⟨h1,h2,h3⟩
  · exact .inl h1
  right
  have hd' : 0.1 ≤ d := by
    by_contra! hsmall
    have ht' : t = 0.1 := max_eq_left hsmall.le
    unfold upper α at h2 h3
    linarith
  have ht' : t = d := max_eq_right hd'
  rw [ht'] at h2 h3
  unfold upper α at h2 h3
  constructor <;> norm_num [α] <;> linarith

/-- A width-adjusted prefix with 10⁻⁶ room, or the W branch. -/
def HighSource (d z : ℝ) :=
    (∃ y : ℝ, 0.03 ≤ y ∧ y ≤ 0.17 ∧ y - 0.00002 ≤ z ∧
      d ≤ 0.2 + y/36 + 1/10^6) ∨ 0.19988 ≤ z

theorem high_margin {s : ℝ} (hd : 0.19998 ≤ d) (he : d ≤ 0.20561)
    (hz : HighSource d z) (hs : (1+d+z)/2 ≤ s) (hu : s < 1+d-upper d) :
    0.61 ≤ s ∧ s ≤ 0.83 ∧ 0.0003 < s - 18*d + 3 ∧ 0.0008 < s - 3*d := by
  unfold upper α at hu
  rcases hz with ⟨y,h1,h2,h3,h4⟩|h1 <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem high (hw : ∀ i ∈ I, 0 ≤ w i) (ht : ∑ i ∈ I, w i = 1 + d)
    (hd : 0.19998 ≤ d) (he : d ≤ 0.20561)
    (hz : HighSource d z) (hb : z ≤ ∑ i ∈ small I w (lower d), w i)
    (hk : ∃ k ∈ I, 0.02997 ≤ w k ∧ w k ≤ 0.17473) : Route I w d d := by
  by_cases h : Split I w (lower d) (upper d)
  · exact .inl h
  right
  obtain ⟨k,hk,h1,h2⟩ := hk
  have hk' : w k < lower d := by unfold lower α; linarith
  have hs := small_total h {k} (singleton_subset_iff.mpr (mem_filter.mpr ⟨hk,hk'⟩))
    (by rw [sum_singleton]; exact hk')
    (by rw [sum_singleton]; unfold lower upper α; linarith)
    (by rw [sum_singleton]; unfold lower upper α; linarith)
  obtain ⟨i,hi,hu,hshort,hcase⟩ := shortest h (by unfold lower upper α; linarith)
    hw ht (by unfold lower α; linarith) hs hb
  refine ⟨i,hi,lt_trans (by unfold upper α; linarith : 0.2055 < upper d) hu,hu,hshort,?_⟩
  rcases hcase with hlt|⟨hlo,_,hhi⟩
  · exact .inl hlt
  right
  obtain ⟨hm,_,hf,hg⟩ := high_margin hd he hz hlo hhi
  unfold upper α at hhi
  constructor <;> norm_num [α] <;> linarith

end PrimeGaps.Grouping
