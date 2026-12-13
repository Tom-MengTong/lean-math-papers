import PrimeGaps07998.StripGrid
import PrimeGaps07998.SignedArrival

/-! The two lower estimates involving E and a whole column.
The sign of the shell term is used only after bounding its full loss. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Mesh

variable {J : ℕ} {L : ℝ} {S : Finset ℕ} {F : ℝ → ℝ}

theorem strip_signed (hL : 10^9 ≤ L) (hJ : 0 < J) (hs : S ⊆ ids (cutoff L H))
    (hf : StripTest F)
    (hi : ∀ y, 0 ≤ y → y ≤ 17/100 →
      sliceE F y - 111/L ≤ ∑ k ∈ rangeE L y, mass L k * F (scale L k))
    (hr : ∀ y z, 0 ≤ y → y ≤ z → z ≤ 17/100 → ∀ k ∈ rangeE L y,
      (z-y)*(F (scale L k) - (z-y) - 80/L) ≤ response (cutoff L H) L y z S k) :
    slab F ≤ cost (cutoff L β) L (whole S L) (columnE L J) + bill J L 4 2835 := by
  have hl : 0 < L := by linarith
  rw [← potE_end,columnE]
  refine emit hJ (by norm_num) (by norm_num) (by norm_num [b,β,c]) (by norm_num) ?_
  intro y z hy hyz hz
  have hy0 : 0 ≤ y := by linarith
  have hz' : z ≤ b := hz.trans (by norm_num [b,β,c])
  have ht := (Esub hl (hyz.trans hz)).trans (Asub hl)
  have h1 := mask_lower hL hy0 hyz hz' hs ht (F := fun k => F (scale L k))
    (hr y z hy0 hyz hz)
  have h2 := mul_le_mul_of_nonneg_left (hi y hy0 (hyz.trans hz)) (sub_nonneg.mpr hyz)
  have h3 := mul_le_of_le_one_left (show 0 ≤ (111:ℝ)/L by positivity) (root_span hy0 hz')
  have h4 := (abs_le.mp (hf.cell hy0 hyz hz)).2
  rw [show (2835:ℝ)/L = 2724/L + 111/L by ring]
  linarith only [h1,h2,h3,h4]

set_option maxHeartbeats 600000 in
theorem AE (hL : 10^9 ≤ L) (hJ : 0 < J) :
    slab (fun u => 1-β+u) ≤ rowPair L J Columns.A Columns.E + bill J L 4 2835 := by
  have hl : 0 < L := by linarith
  have hf : StripTest (fun u => 1-β+u) := by
    refine ⟨by fun_prop,fun u hu => abs_le.mpr ?_⟩
    obtain ⟨hu,hu'⟩ := hu
    unfold b at hu'
    norm_num [β,c] at hu' ⊢
    constructor <;> linarith
  change _ ≤ cost (cutoff L β) L (whole (rangeV L b) L) (columnE L J) + _
  refine strip_signed hL hJ (Asub hl) hf (fun _ => Etilt hL) ?_
  intro y z _ hyz hz k hk
  have h := (mem_band hl).mp hk
  have hi := loss_range hl hyz (hz.trans (by norm_num [b,β,c])) h.2.1.le hyz (cutoff L H)
  rw [response,flag,ite_eq_left (Esub hl (hyz.trans hz) hk),tilt]
  linarith only [hi]

set_option maxHeartbeats 600000 in
theorem EW (hL : 10^9 ≤ L) (hJ : 0 < J) :
    -δ*dE ≤ rowPair L J Columns.E Columns.W + bill J L 4 2835 := by
  have hl : 0 < L := by linarith
  have hf : StripTest (fun _ => -δ) := ⟨continuous_const,fun _ _ => by norm_num [δ,H]⟩
  change _ ≤ cost (cutoff L β) L (columnE L J) (whole (shellSet (cutoff L H) L) L) + _
  rw [← slab_const,cost.symm]
  refine strip_signed hL hJ (Wsub (cutoff L H) L) hf ?_ ?_
  · intro y hy _
    have h1 := (abs_le.mp (strip_mass hl hy (wide_ge hy))).2
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num [δ,H] : 0 ≤ δ)
    have h3 := mul_le_of_le_one_left (show 0 ≤ (37:ℝ)/L by positivity)
      (show δ ≤ 1 by norm_num [δ,H])
    rw [sliceE,intervalIntegral.integral_const,smul_eq_mul,← sum_mul,
      show (111:ℝ)/L = 3*(37/L) by ring]
    change _ ≤ massSum (band L y (wide y)) L * (-δ)
    linarith only [h2,h3,show 0 ≤ (37:ℝ)/L by positivity]
  · intro y z _ hyz hz k hk
    let K := cutoff L H
    have hb := rangeV_scale hl (Esub hl (hyz.trans hz) hk)
    have hi := (loss_bound hl y z (shellSet K L) K k).trans
      (mul_le_mul_of_nonneg_left (W_arrivals hl hb K) (sub_nonneg.mpr hyz))
    have hw : k ∉ shellSet K L := fun h =>
      not_le.mpr (mem_filter.mp h).2.1 (hb.trans (by norm_num [b,β,c]))
    change _ ≤ response K L y z (shellSet K L) k
    rw [response,flag,ite_eq_right hw]
    linarith only [hi,sq_nonneg (z-y)]

end PrimeGaps.Pair
