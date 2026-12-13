import PrimeGaps07998.GridCost

/-! Main harmonic terms. With E as the source and V as the
target the possible intersection of their masks lies at the lower rim
of the E cell. Its width is paid once, not once per target. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair

variable {J : ℕ} {a b' d r L C : ℝ} {S T : Mask}

theorem mass_mono (hl : 0 < L) {X Y : Finset ℕ} (h : X ⊆ Y) : massSum X L ≤ massSum Y L :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => mass_nonneg hl.le _

theorem Grid.upper_sum (s : Grid J a r) (hs : Slice a r) (hC : 0 ≤ C)
    {F : s.I → ℝ} {P : ℝ → ℝ}
    (h : ∀ i ∈ s.keys, F i ≤ P (s.hi i) - P (s.lo i) + (s.hi i - s.lo i) * C) :
    ∑ i ∈ s.keys, F i ≤ P r - P a + C := by
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,s.collapse,← sum_mul,s.width]
  exact add_le_add_right (mul_le_of_le_one_left hC hs.width) _

theorem Grid.lower_sum (s : Grid J a r) (hs : Slice a r) (hC : 0 ≤ C)
    {F : s.I → ℝ} {P : ℝ → ℝ}
    (h : ∀ i ∈ s.keys, P (s.hi i) - P (s.lo i) - (s.hi i - s.lo i) * C ≤ F i) :
    P r - P a - C ≤ ∑ i ∈ s.keys, F i := by
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_sub_distrib,s.collapse,← sum_mul,s.width]
  exact sub_le_sub_left (mul_le_of_le_one_left hC hs.width) _

theorem Grid.H_bound (s : Grid J a r) (t : Grid J b' d) (hs : Slice a r) (ht : b' ≤ d)
    (hC : 0 ≤ C) {P : ℝ → ℝ}
    (h : ∀ i ∈ s.keys, ∃ B : ℝ, 0 ≤ B ∧
      (∀ j ∈ t.keys, 0 < overlap (s.lo i) (s.hi i) (t.lo j) (t.hi j) 0 →
        massSum (S (s.lo i) ∩ T (t.lo j)) L ≤ B) ∧
      (s.hi i-s.lo i)*B ≤ P (s.hi i) - P (s.lo i) + (s.hi i-s.lo i)*C) :
    pairH s t L S T ≤ P r - P a + C := by
  refine s.upper_sum hs hC (P := P) fun i hi => ?_
  obtain ⟨B,hb,h1,h2⟩ := h i hi
  calc
    _ ≤ ∑ j ∈ t.keys, overlap (s.lo i) (s.hi i) (t.lo j) (t.hi j) 0 * B := by
      refine sum_le_sum fun j hj => ?_
      rcases (overlap_nonneg (s.lo i) (s.hi i) (t.lo j) (t.hi j) 0).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h1 j hj he) he.le
    _ ≤ _ := by
      have ho := (s.inside i hi).2.1
      rw [← sum_mul,t.cover ht ho]
      exact (mul_le_mul_of_nonneg_right (overlap_le ho _ _ _) hb).trans h2

theorem H_VV (hl : 0 < L) (s : Grid J 0 b) :
    pairH s s L (rangeV L) (rangeV L) ≤ v + 37/L := by
  rw [show v = b^2/2 - (0:ℝ)^2/2 by unfold v; ring]
  refine s.H_bound s full_ok full_ok.order (P := fun x => x^2/2) (by positivity) ?_
  intro i hi
  have h := s.slices full_ok hi
  refine ⟨s.lo i + 37/L,add_nonneg h.left (by positivity),fun _ _ _ =>
    (mass_mono hl (inter_subset_left)).trans (mass_prefix_upper hl h.left),?_⟩
  linarith only [sq_nonneg (s.hi i - s.lo i)]

theorem H_EE (hl : 0 < L) (s : Grid J (3/100) (17/100)) :
    pairH s s L (rangeE L) (rangeE L) ≤ dE + 37/L := by
  rw [show dE = (17/100:ℝ)^2/72 - (3/100:ℝ)^2/72 by norm_num [dE]]
  refine s.H_bound s mid_ok mid_ok.order (P := fun x => x^2/72) (by positivity) ?_
  intro i hi
  have h := s.slices mid_ok hi
  have hu := wide_ge h.left
  refine ⟨wide (s.lo i) - s.lo i + 37/L,add_nonneg (sub_nonneg.mpr hu) (by positivity),
    fun _ _ _ => (mass_mono hl inter_subset_left).trans
      (mass_band_upper hl hu (h.left.trans hu)),?_⟩
  unfold wide
  linarith only [sq_nonneg (s.hi i - s.lo i)]

theorem H_EV (hl : 0 < L) (s : Grid J (3/100) (17/100)) (t : Grid J 0 b) :
    pairH s t L (rangeE L) (rangeV L) ≤ 1/(J:ℝ) + 37/L := by
  have hc : 0 ≤ 1/(J:ℝ) + 37/L := by positivity
  refine (s.H_bound (L := L) (S := rangeE L) (T := rangeV L) t mid_ok full_ok.order hc
    (P := fun _ => 0) ?_).trans_eq (by ring)
  intro i hi
  have h := s.slices mid_ok hi
  refine ⟨_,hc,?_,by ring_nf; exact le_rfl⟩
  intro j _ hh
  have hs : rangeE L (s.lo i) ∩ rangeV L (t.lo j) ⊆ band L (s.lo i) (s.hi i) := by
    intro k hk
    obtain ⟨he,hv⟩ := mem_inter.mp hk
    have hu := (mem_band hl).mp he
    exact (mem_band hl).mpr ⟨hu.1,hu.2.1,(rangeV_scale hl hv).trans
      (by linarith only [hit_upper hh])⟩
  exact (mass_mono hl hs).trans ((mass_band_upper hl h.order (h.left.trans h.order)).trans
    (add_le_add_left (s.thin i hi) _))

end PrimeGaps.Mesh
