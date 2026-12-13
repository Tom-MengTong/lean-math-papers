import PrimeGaps07998.Allowances

/-! Turn the hyperbola over for edges longer than the square root. All endpoints retain the half-open convention. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

def win (x y : ℝ) := Ioc ⌊x⌋₊ ⌊y⌋₊
variable {x X y z : ℝ} {k m : ℕ}
theorem mem_win (hx : 0 ≤ x) (hy : 0 ≤ y) :
    k ∈ win x y ↔ x < k ∧ (k:ℝ) ≤ y := by
  rw [win,mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff hy]
theorem win_pos (hk : k ∈ win x y) : 0 < k := Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hk).1
theorem win_card (ho : x ≤ y) : ((win x y).card:ℝ) = hits x y := (hits_card ho).symm

theorem linked (hy : 0 ≤ y) (hz : 0 ≤ z) (hk : 0 < k) (hm : 0 < m) :
    m ∈ win (y/k) (z/k) ↔ k ∈ win (y/m) (z/m) := by
  rw [mem_win (by positivity) (by positivity),mem_win (by positivity) (by positivity),
    div_lt_iff₀ (by positivity),div_lt_iff₀ (by positivity),
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_comm (m:ℝ) k]

theorem project (hx : 0 < x) (ho : x ≤ X) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hk : k ∈ win x X) : win (y/k) (z/k) ⊆ win (y/X) (z/x) := by
  have hx' := hx.trans_le ho
  obtain ⟨hk₁,hk₂⟩ := (mem_win hx.le hx'.le).mp hk
  have hp := hx.trans hk₁
  intro m hm
  obtain ⟨h₁,h₂⟩ := (mem_win (by positivity) (by positivity)).mp hm
  exact (mem_win (by positivity) (by positivity)).mpr
    ⟨(div_le_div_of_nonneg_left hy hp hk₂).trans_lt h₁,
      h₂.trans (div_le_div_of_nonneg_left hz hx hk₁.le)⟩

theorem swap_hits (hx : 0 < x) (ho : x ≤ X) (hy : 0 ≤ y) (hz : y ≤ z) :
    (∑ k ∈ win x X, hits (y/k) (z/k)) ≤ ∑ m ∈ win (y/X) (z/x), hits (y/m) (z/m) := by
  calc
    _ = ∑ k ∈ win x X, ∑ m ∈ win (y/X) (z/x), if m ∈ win (y/k) (z/k) then (1:ℝ) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (project hx ho hy (hy.trans hz) hk),
        sum_const,nsmul_eq_mul,mul_one,win_card (div_le_div_of_nonneg_right hz (by positivity))]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun m hm => ?_
      have hs : (win x X).filter (fun k : ℕ => m ∈ win (y/k) (z/k)) ⊆ win (y/m) (z/m) := by
        intro k hk
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
        exact (linked hy (hy.trans hz) (win_pos h₁) (win_pos hm)).mp h₂
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,
        ← win_card (div_le_div_of_nonneg_right hz (by positivity : 0 ≤ (m:ℝ)))]
      exact Nat.cast_le.mpr (card_le_card hs)

end PrimeGaps.HB
