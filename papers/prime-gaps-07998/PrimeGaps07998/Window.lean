import PrimeGaps07998.MovingInput

/-!
# A finite window on the sample variable

Right endpoints include their last integer. The upper truncation is
taken before the width, so that an empty window contributes exactly zero.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset

def win (L l r : ℝ) (u : Column) : Column := fun d =>
  if d ∈ band L l r then u d else 0

def run (q : ℕ) (u : Column) : Column := fun d => u (d*q)

def span (l r : ℝ) := max (r-l) 0

variable {K N p j : ℕ} {L l r t : ℝ} {f g : Column}

theorem run_win (hl : 0 < L) (hp : 0 < p) (l r : ℝ) (u : Column) :
    run p (win L l r u) = win L (l - scale L p) (r - scale L p) (run p u) := by
  funext d
  have he : d*p ∈ band L l r ↔ d ∈ band L (l - scale L p) (r - scale L p) := by
    by_cases hd : 0 < d
    · rw [mem_band hl, mem_band hl, scale_mul L hd hp]
      simp only [Nat.mul_pos hd hp,hd,true_and,sub_lt_iff_lt_add,le_sub_iff_add_le]
    · simp [mem_band hl, Nat.eq_zero_of_not_pos hd]
  simp only [win,run,he]

theorem run_R (hp : p.Prime) (hj : j ≠ 0) (K : ℕ) (L : ℝ) (g : Column) :
    run (p^j) (R K L g) = R K L g - R K L (jump K p g) := by
  rw [← jump_step hp hj]
  funext d
  simp [run,step]

theorem harm_win (hl : 0 < L) (l r t : ℝ) (f g : Column) :
    harm (cutoff L t) f (win L l r g) =
      ∑ d ∈ band L l (min r t), f d * g d / d := by
  have h : (ids (cutoff L t)).filter (· ∈ band L l r) = band L l (min r t) := by
    ext d
    simp only [mem_filter,ids,mem_Icc,mem_band hl]
    by_cases hd : 0 < d
    · rw [le_cutoff hl hd, le_min_iff]
      exact ⟨fun ⟨⟨_,ht⟩,h1,h2,h3⟩ => ⟨h1,h2,h3,ht⟩,
        fun ⟨h1,h2,h3,ht⟩ => ⟨⟨hd,ht⟩,h1,h2,h3⟩⟩
    · simp [hd]
  rw [← h, sum_filter]
  simp only [harm,ids,win,mul_ite,mul_zero,ite_div,zero_div]

theorem harm_double (hl : 0 < L) (l r u v : ℝ) (N : ℕ) (f g : Column) :
    harm N (win L l r f) (win L u v g) =
      harm N f (win L (max l u) (min r v) g) := by
  refine sum_congr rfl fun d _ => ?_
  have he : d ∈ band L (max l u) (min r v) ↔ d ∈ band L l r ∧ d ∈ band L u v := by
    simp only [mem_band hl,max_lt_iff,le_min_iff]
    tauto
  simp only [win,he]
  split_ifs <;> simp_all

theorem win_sub (L l r : ℝ) (f g : Column) :
    win L l r (f - g) = win L l r f - win L l r g := by
  funext d
  simp only [win,Pi.sub_apply]
  split <;> simp

theorem harm_diff (N : ℕ) (a b c : Column) : harm N a (b - c) = harm N a b - harm N a c := by
  simp only [harm,Pi.sub_apply,mul_sub,sub_div,sum_sub_distrib]

theorem win_bound (hl : 100 ≤ L) (hN : N ≤ cutoff L 1) (hK : K ≤ cutoff L 1)
    (hf : Small K f) (hg : Small K g) (l r : ℝ) :
    ∑ d ∈ ids N, |R K L f d * win L l r (R K L g) d / d| ≤ 10 := by
  refine le_trans (sum_le_sum fun d _ => ?_) (prefix_abs hl hN hK hf hg)
  unfold win
  split <;> simp

theorem A_band (hL : 100 ≤ L) (hl : 1/2 ≤ l) (hr : 1/2 ≤ r)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let K := cutoff L H
    |(∑ d ∈ band L l r, R K L f d * R K L g d / d) - span l r * diag K L f g| ≤
      2 * errA L := by
  intro K
  have hp : 0 < L := by linarith
  by_cases he : l ≤ r
  · rw [band_sum hp.le he,span,max_eq_left (sub_nonneg.mpr he)]
    change |harm (cutoff L r) (R K L f) (R K L g) - harm (cutoff L l) (R K L f)
      (R K L g) - _| ≤ _
    have h1 := abs_le.mp (A hL hr hf hg)
    have h2 := abs_le.mp (A hL hl hf hg)
    rw [main_eq] at h1 h2
    unfold K errA
    apply abs_le.mpr
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  · have hh : band L l r = ∅ := Ioc_eq_empty_of_le (cutoff_mono hp.le (le_of_not_ge he))
    rw [hh,sum_empty,span,max_eq_right (sub_nonpos.mpr (le_of_not_ge he)),zero_mul,sub_zero,abs_zero]
    unfold errA
    positivity

end PrimeGaps.Pair
