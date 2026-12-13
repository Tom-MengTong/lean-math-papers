import PrimeGaps07998.GridHarm
import PrimeGaps07998.StripGrid
import PrimeGaps07998.Jet

/-! Accumulate one common exceptional strip at the source.
All arithmetic errors in the main term carry their source widths. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair

variable {J : ℕ} {L y z a r : ℝ} {T : Mask} {F : ℝ → ℝ}

def rim (L z : ℝ) (k : ℕ) : ℝ := if scale L k ≤ z then 1 else 0

theorem rim_mass (hl : 0 < L) (hy : 0 ≤ y) (hyz : y ≤ z) (hw : z-y ≤ 1/(J:ℝ)) :
    (∑ k ∈ rangeE L y, mass L k * rim L z k) ≤ 1/(J:ℝ) + 37/L := by
  have hs : (rangeE L y).filter (fun k => scale L k ≤ z) ⊆ band L y z := by
    intro k hk
    have h := (mem_band hl).mp (mem_filter.mp hk).1
    exact (mem_band hl).mpr ⟨h.1,h.2.1,(mem_filter.mp hk).2⟩
  simp only [rim,mul_ite,mul_one,mul_zero,← sum_filter]
  exact (mass_mono hl hs).trans ((mass_band_upper hl hyz (hy.trans hyz)).trans (add_le_add_left hw _))

theorem strip_row (t : Grid J a r) (hL : 10^9 ≤ L) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hz : z ≤ 17/100) (hw : z-y ≤ 1/(J:ℝ))
    (hi : sliceE F y - 111/L ≤ ∑ k ∈ rangeE L y, mass L k * F (scale L k))
    (hp : ∀ k ∈ rangeE L y, (z-y) * (F (scale L k) - (3/(J:ℝ) + 80/L)) ≤
      meanT t L y z T k + (z-y) * rim L z k) :
    (z-y) * sliceE F y - (z-y) * (4/(J:ℝ) + 228/L) ≤ against t L y z (rangeE L y) T := by
  have hl : 0 < L := by linarith
  have hu := (Esub hl (hyz.trans hz)).trans (Asub hl)
  have hn := sub_nonneg.mpr hyz
  have hb := mul_le_of_le_one_right
    (by positivity : 0 ≤ (z-y)*(3/(J:ℝ)+80/L)) (massSum_le_one hL hu)
  have hs : (z-y)*(∑ k ∈ rangeE L y, mass L k * F (scale L k)) -
        (z-y)*(3/(J:ℝ)+80/L)*massSum (rangeE L y) L ≤
      against t L y z (rangeE L y) T + (z-y)*(∑ k ∈ rangeE L y, mass L k * rim L z k) := by
    rw [against_eq t _ hu,massSum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    linarith only [mul_le_mul_of_nonneg_left (hp k hk) (mass_nonneg hl.le k)]
  rw [show (4:ℝ)/J = 3/J + 1/J by ring,show (228:ℝ)/L = 111/L + 80/L + 37/L by ring]
  linarith only [hb,hs,mul_le_mul_of_nonneg_left hi hn,
    mul_le_mul_of_nonneg_left (rim_mass hl hy hyz hw) hn]

theorem strip_shift (s : Grid J (3/100) (17/100)) (t : Grid J a r)
    (hL : 10^9 ≤ L) (hf : StripTest F)
    (hi : ∀ y ∈ Set.Icc (3/100:ℝ) (17/100),
      sliceE F y - 111/L ≤ ∑ k ∈ rangeE L y, mass L k * F (scale L k))
    (hp : ∀ y z, 3/100 ≤ y → y ≤ z → z ≤ 17/100 → z-y ≤ 1/(J:ℝ) →
      ∀ k ∈ rangeE L y, (z-y) * (F (scale L k) - (3/(J:ℝ) + 80/L)) ≤
        meanT t L y z T k + (z-y) * rim L z k) :
    slab F - (7/(J:ℝ) + 228/L) ≤ pairT s t L (rangeE L) T := by
  have hl : 0 < L := by linarith
  rw [← potE_end]
  refine s.lower_sum mid_ok (P := potE F) (by positivity) fun i hm => ?_
  obtain ⟨h1,h2,h3⟩ := s.inside i hm
  have h0 := mid_ok.left.trans h1
  have h4 := s.thin i hm
  have h5 := strip_row t hL h0 h2 h3 h4 (hi _ ⟨h1,h2.trans h3⟩) (hp _ _ h1 h2 h3 h4)
  have h6 := (abs_le.mp (hf.cell h0 h2 h3)).2
  rw [show (7:ℝ)/J = 4/J + 3*(1/J) by ring]
  linarith only [h5,h6,mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h2)]

end PrimeGaps.Mesh
