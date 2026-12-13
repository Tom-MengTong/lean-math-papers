import PrimeGaps07998.Increment

/-! The second derivative inequality for separated increasing differences.
Its application to real intervals follows from the mean value theorem. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc.Curve
open Finset
variable {f : ℤ → ℝ} {a b : ℤ} {l u : ℝ} (h : Curve f a b l u)
include h

theorem band (k : ℤ) {d : ℝ} (hd : 0 < d) :
    ‖∑ n ∈ Icc a b with ⌊inc f n⌋ = k, e (f n)‖ ≤ (d/l + 1) + ((d/l + 1) + 6/d) := by
  let S := (Icc a b).filter fun n => ⌊inc f n⌋ = k
  let A := S.filter fun n => step f k n < d
  let B := S.filter fun n => ¬step f k n < d
  let C := B.filter fun n => 1-d < step f k n
  let D := B.filter fun n => ¬1-d < step f k n
  have he (n : ℤ) : n ∈ S ↔ n ∈ Icc a b ∧ 0 ≤ step f k n ∧ step f k n < 1 := by
    simp only [S,mem_filter,Int.floor_eq_iff,step,inc]
    exact and_congr_right fun _ => by constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  have ha : ‖∑ n ∈ A, e (f n)‖ ≤ d/l + 1 := by
    refine h.few A (fun n hn => ((he n).mp (mem_filter.mp hn).1).1) hd.le ?_
    intro i hi j hj
    have hi' := ((he i).mp (mem_filter.mp hi).1).2.1
    have hj' := (mem_filter.mp hj).2
    change 0 ≤ inc f i - k at hi'
    change inc f j - k < d at hj'
    linarith
  have hc : ‖∑ n ∈ C, e (f n)‖ ≤ d/l + 1 := by
    refine h.few C (fun n hn => ((he n).mp (mem_filter.mp (mem_filter.mp hn).1).1).1) hd.le ?_
    intro i hi j hj
    have hi' := (mem_filter.mp hi).2
    have hj' := ((he j).mp (mem_filter.mp (mem_filter.mp hj).1).1).2.2
    change 1-d < inc f i - k at hi'
    change inc f j - k < 1 at hj'
    linarith
  have hh : ‖∑ n ∈ D, e (f n)‖ ≤ 6/d := by
    refine h.middle k D hd ?_
    intro n
    simp only [D,B,mem_filter,he,not_lt]
    constructor
    · rintro ⟨⟨⟨h1,_⟩,h2⟩,h3⟩; exact ⟨h1,h2,h3⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨⟨⟨h1,by linarith,by linarith⟩,h2⟩,h3⟩
  change ‖∑ n ∈ S, e (f n)‖ ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun n => step f k n < d)]
  refine (norm_add_le _ _).trans (add_le_add ha ?_)
  change ‖∑ n ∈ B, e (f n)‖ ≤ _
  rw [← sum_filter_add_sum_filter_not B (fun n => 1-d < step f k n)]
  exact (norm_add_le _ _).trans (add_le_add hc hh)

theorem second (hab : a ≤ b) :
    ‖segment f a b‖ ≤ (u * ((b:ℝ)-a+1) + 2) * (10 / Real.sqrt l) := by
  have hl := h.pos
  have ht := h.ordered
  have hu := hl.trans_le ht
  have hlen : (0:ℝ) ≤ (b:ℝ) - a := sub_nonneg.mpr (Int.cast_le.mpr hab)
  have hp := Real.sqrt_pos.mpr hl
  have hi : (a:ℤ) ∈ Icc a b := left_mem_Icc.mpr hab
  have hj : (b:ℤ) ∈ Icc a b := right_mem_Icc.mpr hab
  by_cases hs : 1 ≤ Real.sqrt l
  · have h0 : Real.sqrt l ≤ u := by nlinarith [Real.sq_sqrt hl.le]
    have hh := Lines.Line.integer_diameter (Icc a b) hlen (fun i hi j hj _ => by
      have h1 : (a:ℝ) ≤ i := Int.cast_le.mpr (mem_Icc.mp hi).1
      have h2 : (j:ℝ) ≤ b := Int.cast_le.mpr (mem_Icc.mp hj).2
      linarith)
    refine (triangle _ _).trans (hh.trans ?_)
    rw [← mul_div_assoc,le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right h0 (show 0 ≤ (b:ℝ)-a+1 by linarith)]
  let S := Icc ⌊inc f a⌋ ⌊inc f b⌋
  have he (i : ℤ) (hi' : i ∈ Icc a b) : ⌊inc f i⌋ ∈ S :=
    mem_Icc.mpr ⟨Int.floor_mono (h.growing hi hi' (mem_Icc.mp hi').1),
      Int.floor_mono (h.growing hi' hj (mem_Icc.mp hi').2)⟩
  have hcard : (S.card:ℝ) ≤ u * ((b:ℝ)-a+1) + 2 := by
    refine (Lines.Line.integer_diameter S (show 0 ≤ u*((b:ℝ)-a+1)+1 by positivity) ?_).trans
      (by linarith)
    intro i hi' j hj' _
    have h1 : (⌊inc f a⌋:ℝ) ≤ i := Int.cast_le.mpr (mem_Icc.mp hi').1
    have h2 : (j:ℝ) ≤ ⌊inc f b⌋ := Int.cast_le.mpr (mem_Icc.mp hj').2
    linarith [(h.diff a hi b hj hab).2,Int.lt_floor_add_one (inc f a),Int.floor_le (inc f b)]
  have ht' (k : ℤ) :
      ‖∑ n ∈ Icc a b with ⌊inc f n⌋ = k, e (f n)‖ ≤ 10 / Real.sqrt l := by
    refine (h.band k hp).trans ?_
    have hr : Real.sqrt l / l = 1 / Real.sqrt l := by
      rw [div_eq_div_iff hl.ne' hp.ne',one_mul,Real.mul_self_sqrt hl.le]
    rw [hr]
    field_simp
    linarith
  rw [segment,← sum_fiberwise_of_maps_to he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun k _ => ht' k)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end PrimeGaps.Osc.Curve
