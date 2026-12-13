import PrimeGaps07998.MovingInput

/-! A discrete telescoping lemma for the three original grids.
A cell incurs both a quadratic mesh loss and a finite-L arithmetic loss. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset

def bill (J : ℕ) (L C D : ℝ) := C / J + J * (D/L)

variable {J : ℕ} {L C D a r : ℝ} {P : ℝ → ℝ} {f : Column} {T : ℝ → Finset ℕ}

theorem sum_bill (hJ : 0 < J) (ha : 0 ≤ a) (har : a ≤ r) (hr : r ≤ b) (hc : 0 ≤ C)
    (F : ℝ → ℝ → ℝ)
    (hp : ∀ y z, a ≤ y → y ≤ z → z ≤ r →
      P z - P y ≤ F y z + C*(z-y)^2 + D/L) :
    let x := gridpoint a ((r-a)/J)
    P r - P a ≤ (∑ i ∈ range J, F (x i) (x (i+1))) + bill J L C D := by
  intro x
  let w := (r-a)/(J:ℝ)
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr har) hj.le
  have hx : Monotone x := gridpoint_mono hw
  have h0 : x 0 = a := by simp [x,gridpoint]
  have he : x J = r := gridpoint_last hJ a r
  have hs : (∑ i ∈ range J, (P (x (i+1)) - P (x i))) ≤
      ∑ i ∈ range J, (F (x i) (x (i+1)) + (C*w^2+D/L)) := by
    refine sum_le_sum fun i hi => ?_
    have h := hp (x i) (x (i+1)) (h0 ▸ hx (Nat.zero_le i)) (hx (Nat.le_succ i))
      ((hx (mem_range.mp hi)).trans_eq he)
    have hd : x (i+1) - x i = w := by simp [x,w,gridpoint]; ring
    rw [hd,add_assoc] at h
    exact h
  rw [sum_range_sub (fun i => P (x i)),h0,he,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul] at hs
  refine hs.trans (add_le_add_right ?_ _)
  have hd : r-a ≤ 1 := by linarith only [ha,hr,show b ≤ 1 by norm_num [b,c,β]]
  have hq : (r-a)^2 ≤ 1 := by nlinarith only [hd,har]
  rw [mul_add,bill]
  refine add_le_add_left ?_ _
  unfold w
  have h := mul_le_of_le_one_right hc hq
  field_simp
  linarith only [h]

theorem emit (hJ : 0 < J) (ha : 0 ≤ a) (har : a ≤ r) (hr : r ≤ b) (hc : 0 ≤ C)
    (hp : ∀ y z, a ≤ y → y ≤ z → z ≤ r →
      P z - P y ≤ cost (cutoff L β) L f (cell L y z (T y)) + C*(z-y)^2 + D/L) :
    P r - P a ≤ cost (cutoff L β) L f (PrimeGaps.block L J a r T) + bill J L C D := by
  rw [PrimeGaps.block,cost_sum_right]
  exact sum_bill hJ ha har hr hc _ hp

theorem emitV (hJ : 0 < J) (hc : 0 ≤ C)
    (hp : ∀ y z, 0 ≤ y → y ≤ z → z ≤ b →
      P z - P y ≤ cost (cutoff L β) L f (cell L y z (rangeV L y)) + C*(z-y)^2 + D/L) :
    P b - P 0 ≤ cost (cutoff L β) L f (columnV L J) + 3 * bill J L C D := by
  have h (a r : ℝ) (ha : 0 ≤ a) (har : a ≤ r) (hr : r ≤ b) :
      P r - P a ≤ cost (cutoff L β) L f (PrimeGaps.block L J a r (rangeV L)) + bill J L C D :=
    emit hJ ha har hr hc (fun y z hy hyz hz => hp y z (ha.trans hy) hyz (hz.trans hr))
  rw [columnV,cost.add_right,cost.add_right]
  linarith only [h 0 (3/100) le_rfl (by norm_num) (by norm_num [b,β,c]),
    h (3/100) (17/100) (by norm_num) (by norm_num) (by norm_num [b,β,c]),
    h (17/100) b (by norm_num) (by norm_num [b,β,c]) le_rfl]

end PrimeGaps.Mesh
