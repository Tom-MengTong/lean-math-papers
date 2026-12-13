import PrimeGaps07998.Moving

/-! All five entries involving the unit, at the actual resolution J. -/
noncomputable section
open Finset
namespace PrimeGaps

def gridError (L : ℝ) (J : ℕ) : ℝ := 1 / (J : ℝ) + 147 * J / L

theorem unit_V_block {L a r : ℝ} {J : ℕ} (hL : 10 ^ 9 ≤ L) (hJ : 0 < J)
    (ha : 0 ≤ a) (har : a ≤ r) (hr : r ≤ b) :
    cost (cutoff L β) L unitCol (block L J a r (rangeV L)) ≤
      -1 * (r ^ 2 - a ^ 2) / 2 + 1 * (r - a) ^ 2 / (2 * J) + J * (49 / L) := by
  have hl : 0 < L := by linarith
  refine block_bound hL hJ ha har hr _ ?_
  intro y hy
  have hyH := hy.2.trans (hr.trans (by norm_num [b,β,c,H] : b ≤ H))
  refine ⟨Icc_subset_Icc_right (cutoff_mono hl.le hyH), ?_⟩
  rw [one_mul]
  exact (sub_le_self _ (by positivity : 0 ≤ 37 / L)).trans (mass_prefix_lower hl y)

theorem unit_V {L : ℝ} {J : ℕ} (hL : 10 ^ 9 ≤ L) (hJ : 0 < J) :
    cost (cutoff L β) L unitCol (columnV L J) ≤ -v + gridError L J := by
  have h₁ := unit_V_block hL hJ (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 3 / 100)
    (by norm_num [b,β,c])
  have h₂ := unit_V_block hL hJ (by norm_num : (0 : ℝ) ≤ 3 / 100)
    (by norm_num : (3 / 100 : ℝ) ≤ 17 / 100) (by norm_num [b,β,c])
  have h₃ := unit_V_block hL hJ (by norm_num : (0 : ℝ) ≤ 17 / 100)
    (by norm_num [b,β,c] : (17 / 100 : ℝ) ≤ b) le_rfl
  rw [columnV, cost.add_right, cost.add_right]
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  have hl : 0 < L := by linarith
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  norm_num [gridError,v,b,β,c]
  field_simp
  linarith

theorem unit_E {L : ℝ} {J : ℕ} (hL : 10 ^ 9 ≤ L) (hJ : 0 < J) :
    cost (cutoff L β) L unitCol (columnE L J) ≤ -dE + gridError L J := by
  have hl : 0 < L := by linarith
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have h : ∀ y ∈ Set.Icc (3 / 100 : ℝ) (17 / 100),
      rangeE L y ⊆ Icc 1 (cutoff L H) ∧ 1 / 36 * y - 37 / L ≤ massSum (rangeE L y) L := by
    intro y hy
    have h0 : 0 ≤ y := (by norm_num : (0 : ℝ) ≤ 3 / 100).trans hy.1
    refine ⟨?_, ?_⟩
    · intro k hk
      exact mem_Icc.mpr ⟨((mem_band hl).mp hk).1,
        (mem_Ioc.mp hk).2.trans (cutoff_mono hl.le
          ((wide_le_b hy.2).trans (by norm_num [b,β,c,H])))⟩
    · rw [show 1 / 36 * y = wide y - y by unfold wide; ring]
      exact mass_band_lower hl (by unfold wide; linarith) h0
  refine (block_bound hL hJ (by norm_num) (by norm_num) (by norm_num [b,c,β]) _ h).trans ?_
  norm_num [gridError,dE]
  field_simp
  nlinarith [mul_pos hj hj]

theorem unit_row {L : ℝ} {J : ℕ} (hL : 10 ^ 9 ≤ L) (hJ : 0 < J) :
    let C := columnsAt L J
    let N := cutoff L β
    let p := shellMoments (cutoff L H) L (slab id)
    let ε := gridError L J
    cost N L unitCol unitCol = 1 ∧
    (1 - β) * b + v - ε ≤ cost N L unitCol C.A ∧
    cost N L unitCol C.V ≤ -v + ε ∧
    cost N L unitCol C.E ≤ -dE + ε ∧
    (1 - β) * p.m + p.X - ε ≤ cost N L unitCol C.W := by
  have hl : 0 < L := by linarith
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have he : 44 / L ≤ gridError L J :=
    (div_le_div_of_nonneg_right (by linarith : (44 : ℝ) ≤ 147 * J) hl.le).trans
      (le_add_of_nonneg_left (by positivity))
  have he' : 7 / L ≤ gridError L J :=
    (div_le_div_of_nonneg_right (by norm_num : (7 : ℝ) ≤ 44) hl.le).trans he
  have hw : shellSet (cutoff L H) L ⊆ Icc 1 (cutoff L H) := filter_subset _ _
  exact ⟨cost_unit_unit (cutoff_pos hl.le (by norm_num [β])) L,
    (sub_le_sub_left he _).trans (unit_A hL),unit_V hL hJ,unit_E hL hJ,
    (sub_le_sub_left he' _).trans (unit_whole hL hw)⟩

end PrimeGaps
