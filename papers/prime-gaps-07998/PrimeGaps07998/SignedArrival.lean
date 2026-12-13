import PrimeGaps07998.ArrivalBounds
import PrimeGaps07998.StripMass
import PrimeGaps07998.GridSum

/-! A lower-bound consumer retaining the sign of the loss. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical Mesh

variable {L y z : ℝ} {S T : Finset ℕ} {F : Column}

theorem root_span (hy : 0 ≤ y) (hz : z ≤ b) : z-y ≤ 1 :=
  by linarith only [hy,hz,show b ≤ 1 by norm_num [b,c,β]]

theorem mask_lower (hL : 10^9 ≤ L) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ b)
    (hs : S ⊆ ids (cutoff L H)) (ht : T ⊆ ids (cutoff L H))
    (hb : ∀ k ∈ T, (z-y) * (F k - (z-y) - 80/L) ≤ response (cutoff L H) L y z S k) :
    (z-y) * (∑ k ∈ T, mass L k * F k) ≤
      cost (cutoff L β) L (whole S L) (cell L y z T) + (z-y)^2 + 2724/L := by
  have hl : 0 < L := by linarith
  have ho : 0 ≤ z-y := sub_nonneg.mpr hyz
  have hu := root_span hy hz
  have ha := (abs_le.mp (B_mask (by linarith : 100 ≤ L) hy hyz hz hs ht)).1
  have h1 : (z-y) * (∑ k ∈ T, mass L k * F k) -
      ((z-y)^2 + (z-y)*(80/L))*massSum T L ≤
      ∑ k ∈ T, mass L k * response (cutoff L H) L y z S k := by
    rw [massSum,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun k hk => ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hb k hk) (mass_nonneg hl.le k))
  have h2 := mul_le_of_le_one_right (show 0 ≤ (z-y)^2 + (z-y)*(80/L) by positivity)
    (massSum_le_one hL ht)
  have h3 := mul_le_of_le_one_left (show 0 ≤ (80:ℝ)/L by positivity) hu
  rw [show (2724:ℝ)/L = 2644/L + 80/L by ring]
  linarith only [ha,h1,h2,h3]

theorem range_linear (hL : 10^9 ≤ L) (hy : 0 ≤ y) (hb : y ≤ b) :
    (1-β)*y - 111/L ≤ ∑ k ∈ rangeV L y, mass L k * (1 - β + 2*scale L k - y) := by
  have hl : 0 < L := by linarith
  have h1 := (abs_le.mp (range_first hL hy hb)).1
  have h2 := range_mass hl hy
  have h3 := mul_le_of_le_one_left (abs_nonneg (massSum (rangeV L y) L - y))
    (show |1-β-y| ≤ 1 by
      apply abs_le.mpr
      norm_num [β,b,c] at hb ⊢
      constructor <;> linarith)
  rw [← abs_mul] at h3
  have h4 := (abs_le.mp (h3.trans h2)).1
  have he : (∑ k ∈ rangeV L y, mass L k * (1 - β + 2*scale L k - y)) =
      (1-β-y) * massSum (rangeV L y) L + 2 * firstMoment L (rangeV L y) := by
    rw [massSum,firstMoment,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [he,show (111:ℝ)/L = 3*(37/L) by ring]
  linarith only [h1,h4]

theorem AV_cell (hL : 10^9 ≤ L) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ b) :
    (1-β)*z^2/2 - (1-β)*y^2/2 ≤ cost (cutoff L β) L (whole (rangeV L b) L)
      (cell L y z (rangeV L y)) + 2*(z-y)^2 + 2835/L := by
  have hl : 0 < L := by linarith
  have hs := hyz.trans hz
  have h := mask_lower hL hy hyz hz (Asub hl) (range_sub hl hs)
    (F := fun k => 1-β+2*scale L k-y) fun k hk => by
      have ha := rangeV_scale hl hk
      have hi := loss_range hl hyz hz (le_refl (scale L k)) (ha.trans hyz) (cutoff L H)
      rw [response,flag,ite_eq_left (show k ∈ rangeV L b from Icc_subset_Icc_right (cutoff_mono hl.le hs) hk),tilt]
      linarith only [hi]
  have h1 := mul_le_mul_of_nonneg_left (range_linear hL hy hs) (sub_nonneg.mpr hyz)
  have h2 := mul_le_of_le_one_left (show 0 ≤ (111:ℝ)/L by positivity) (root_span hy hz)
  have h3 := mul_le_of_le_one_left (sq_nonneg (z-y)) (show (1-β)/2 ≤ 1 by norm_num [β])
  rw [show (2835:ℝ)/L = 2724/L + 111/L by ring]
  linarith only [h,h1,h2,h3]

theorem AV {J : ℕ} (hL : 10^9 ≤ L) (hJ : 0 < J) :
    (1-β)*v ≤ rowPair L J Columns.A Columns.V + 3 * bill J L 2 2835 := by
  have h := emitV hJ (show (0:ℝ) ≤ 2 by norm_num) (P := fun x => (1-β)*x^2/2)
    (D := 2835) (L := L) (f := whole (rangeV L b) L) (fun _ _ => AV_cell hL)
  simpa [v,rowPair,columnsAt,show (1-β)*b^2/2 = (1-β)*(b^2/2) by ring] using h

end PrimeGaps.Pair
