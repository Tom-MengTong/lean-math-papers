import PrimeGaps07998.WingEnvelope

/-! Each atom belongs to a half-open interval of left endpoints of
length r. This identity avoids rounding the number of boxes on each wing. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Wings
open Filter MeasureTheory Finset

def sheet (r v c : ℝ) := (Set.Ico (v-r) v).indicator (fun _ => c)

theorem sheet_int (r v c : ℝ) : IntegrableOn (sheet r v c) band7 := by
  apply IntegrableOn.indicator _ measurableSet_Ico
  unfold band7
  exact continuous_const.integrableOn_Icc

theorem sheet_mass {r v : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hv : |v| ≤ 6) (c : ℝ) :
    (∫ u in band7, sheet r v c u) = r*c := by
  have h : Set.Ico (v-r) v ⊆ band7 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hv
    intro u hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  rw [sheet,setIntegral_indicator measurableSet_Ico,Set.inter_eq_self_of_subset_right h,
    setIntegral_const,Real.volume_real_Ico,sub_sub_cancel,max_eq_left hr.le,smul_eq_mul]

theorem sliding {w : ℝ → ℝ} (hw : RegularTest w) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (S : Finset ℕ) (v c : ℕ → ℝ)
    (hv : ∀ n ∈ S, |v n| ≤ 6)
    (hb : ∀ u : ℝ, |u| ≤ 7 →
      ∑ n ∈ S with u ∈ Set.Ico (v n-r) (v n), c n ≤ envelope w δ u) :
    r * ∑ n ∈ S, c n ≤ reserve w δ := by
  let R := fun n => sheet r (v n) (c n)
  have hi (n) (_ : n ∈ S) : IntegrableOn (R n) band7 := sheet_int _ _ _
  have he : (∫ u in band7, ∑ n ∈ S, R n u) = r * ∑ n ∈ S, c n := by
    rw [integral_finsetSum S hi,Finset.mul_sum]
    exact sum_congr rfl fun n hn => sheet_mass hr hr' (hv n hn) _
  rw [← he]
  refine integral_mono_ae (integrable_finsetSum S hi) (envelope_int hw hd hd') ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet band7 from measurableSet_Icc)] with u hu
  refine le_trans (le_of_eq ?_) (hb u (abs_le.mpr hu))
  rw [Finset.sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : u ∈ Set.Ico (v n-r) (v n) <;> simp [sheet,R,h]

theorem envelope_local (w : ℝ → ℝ) {δ u r : ℝ} (hd : 0 < δ) (hr : r ≤ δ)
    (S : Finset ℕ) (v : ℕ → ℝ)
    (hs : ∀ n ∈ S, u ∈ Set.Ico (v n-r) (v n))
    (hw : ∀ n ∈ S, w (v n) ≤ w u + δ)
    (hg : ∀ n ∈ S, n.Prime → 1 ≤ |v n|)
    (hp : ∑ n ∈ S with n.Prime, wt n ≤ B + δ)
    (hq : ∑ n ∈ S with ¬ n.Prime, wt n ≤ δ) :
    ∑ n ∈ S, wt n * w (v n) ≤ envelope w δ u := by
  have hh : ∑ n ∈ S with n.Prime, wt n ≤ charge δ u := by
    unfold charge
    split
    · exact hp
    · rename_i h0
      have he : S.filter Nat.Prime = ∅ := by
        apply eq_empty_of_forall_notMem
        intro n hn
        obtain ⟨hn,hp⟩ := mem_filter.mp hn
        have hv := hg n hn hp
        have h1 := abs_sub_abs_le_abs_sub (v n) u
        have h2 := hs n hn
        rw [abs_of_pos (sub_pos.mpr h2.2)] at h1
        exact h0 (by linarith [h2.1])
      rw [he,sum_empty]
  have ht : ∑ n ∈ S, wt n ≤ charge δ u + δ := by
    rw [← sum_filter_add_sum_filter_not S Nat.Prime]
    exact add_le_add hh hq
  rw [envelope,mul_comm (max _ _ + δ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (add_nonneg (le_max_right _ _) hd.le))
  rw [Finset.sum_mul]
  exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
    ((hw n hn).trans (add_le_add_left (le_max_left _ _) _)) (wt_nonneg _)

end PrimeGaps.Wings
