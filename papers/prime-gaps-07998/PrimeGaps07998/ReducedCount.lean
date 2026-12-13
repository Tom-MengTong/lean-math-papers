import PrimeGaps07998.FixedDeterminant

/-! Count and reciprocal-square-root moment of all nonzero differences.
In the second estimate there is no dyadic loss. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset Real

def dist (x y : Pair) : ℝ := |(det x y:ℝ)|
def index (x y : Pair) := (red x y).natAbs

theorem dist_eq (x y : Pair) : dist x y = (g x:ℝ)*index x y := by
  rw [dist,recover,Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (g x) : 0 ≤ (g x:ℝ)),
    mul_comm,index,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

variable {x : Pair} {U : Finset Pair}

theorem signed_card (hx : 0 < x.1) (hy : ∀ y ∈ U, y.1 ≤ 2*x.1) (t : ℕ) :
    (U.filter (fun y => index x y = t)).card ≤ 6 * g x := by
  have hsub : U.filter (fun y => index x y = t) ⊆
      U.filter (fun y => red x y = (t:ℤ)) ∪ U.filter (fun y => red x y = -(t:ℤ)) := by
    intro y h
    obtain ⟨hy',h'⟩ := mem_filter.mp h
    rw [mem_union,mem_filter,mem_filter]
    unfold index at h'
    rcases le_total 0 (red x y) with ht|ht
    · left; exact ⟨hy',by omega⟩
    · right; exact ⟨hy',by omega⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add
    (red_card hx U hy t) (red_card hx U hy (-t))).trans (by omega)))

theorem index_sum {D : ℝ} (hx : 0 < x.1) (hy : ∀ y ∈ U, y.1 ≤ 2*x.1)
    (hn : ∀ y ∈ U, 0 < dist x y ∧ dist x y ≤ D)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ y ∈ U, w (index x y)) ≤ 6 * (g x:ℝ) * ∑ t ∈ Icc 1 ⌊D/g x⌋₊, w t := by
  have hg : 0 < (g x:ℝ) := by exact_mod_cast g_pos hx
  have hm : ∀ y ∈ U, index x y ∈ Icc 1 ⌊D/g x⌋₊ := by
    intro y h
    obtain ⟨h₀,h₁⟩ := hn y h
    rw [dist_eq] at h₀ h₁
    have hi : 0 < index x y := Nat.cast_pos.mp (pos_of_mul_pos_right h₀ hg.le)
    exact mem_Icc.mpr ⟨hi,Nat.le_floor ((le_div_iff₀ hg).mpr (by rwa [mul_comm]))⟩
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum ?_
  intro t _
  calc
    _ = ∑ _ ∈ U.filter (fun y => index x y = t), w t :=
      sum_congr rfl fun _ h => congrArg w (mem_filter.mp h).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast signed_card hx hy t) (hw t)

theorem positive_count {D : ℝ} (hx : 0 < x.1) (hy : ∀ y ∈ U, y.1 ≤ 2*x.1)
    (hD : 0 ≤ D) (hn : ∀ y ∈ U, 0 < dist x y ∧ dist x y ≤ D) :
    (U.card:ℝ) ≤ 6 * D := by
  have hg : 0 < (g x:ℝ) := by exact_mod_cast g_pos hx
  have h := index_sum hx hy hn (fun _ => 1) (by intro;norm_num)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hg).mp (Nat.floor_le (div_nonneg hD hg.le))) (by norm_num)

theorem positive_inverse {D : ℝ} (hx : 0 < x.1) (hy : ∀ y ∈ U, y.1 ≤ 2*x.1)
    (hD : 0 ≤ D) (hn : ∀ y ∈ U, 0 < dist x y ∧ dist x y ≤ D) :
    (∑ y ∈ U, 1 / √(dist x y)) ≤ 12 * √D := by
  have hg : 0 < (g x:ℝ) := by exact_mod_cast g_pos hx
  have hg' := sqrt_pos.mpr hg
  have h := index_sum hx hy hn (fun t => 1 / √(t:ℝ)) (by intro;positivity)
  have h' := h.trans (mul_le_mul_of_nonneg_left ((Osc.sum_inverse_sqrt _).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.floor_le (div_nonneg hD hg.le)))
      (by norm_num))) (by positivity))
  calc
    _ = 1 / √(g x:ℝ) * (∑ y ∈ U, 1 / √(index x y:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by
        rw [dist_eq,sqrt_mul hg.le,div_mul_div_comm,one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 1/√(g x:ℝ))).trans_eq (by
      rw [sqrt_div hD]
      field_simp
      rw [sq_sqrt hg.le]
      ring)

end PrimeGaps.Ratios
