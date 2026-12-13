import PrimeGaps07998.Area
import PrimeGaps07998.Scaling

/-!
# The actual even polygon, including the two tails

All knot computations are first done at unit spacing. The change of
variables giving the physical mesh 1/65 and the factor 1/10¹² is last.
-/
noncomputable section
open MeasureTheory Set
namespace PrimeGaps.Fourier

def spline : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: as, t => if t ≤ 1 then line a (as.headD 0) t else spline as (t - 1)

@[simp] theorem spline_zero (l : List ℤ) : spline l 0 = l.headD 0 := by
  cases l <;> simp [spline]

theorem spline_step (u : ℤ) (l : List ℤ) {t : ℝ} (ht : 1 ≤ t) :
    spline (u :: l) t = spline l (t - 1) := by
  rcases ht.eq_or_lt with h|h
  · simp [← h,spline]
  · simp only [spline,ite_eq_right (not_le_of_gt h)]

@[fun_prop] theorem continuous_spline (l : List ℤ) : Continuous (spline l) := by
  induction l with
  | nil => exact continuous_const
  | cons u l ih =>
    change Continuous fun t =>
      if t ≤ 1 then line u (l.headD 0) t else spline l (t - 1)
    exact (continuous_line _ _).if_le (ih.comp (continuous_id'.sub continuous_const))
      continuous_id' continuous_const (fun t he => by simp [he])

theorem spline_end (l : List ℤ) {t : ℝ} (ht : (l.length : ℝ) ≤ t) :
    spline l t = 0 := by
  induction l generalizing t with
  | nil => rfl
  | cons u l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
    have hp : 0 ≤ (l.length : ℝ) := by positivity
    rw [spline_step u l (by linarith : 1 ≤ t)]
    exact ih (by linarith)

theorem drop_spline (l : List ℤ) (j : ℕ) {t : ℝ} (ht : j ≤ t) :
    spline l t = spline (l.drop j) (t - j) := by
  induction j generalizing l t with
  | zero => simp
  | succ j ih =>
    cases l with
    | nil => rfl
    | cons u l =>
      push_cast at ht ⊢
      have hj : 0 ≤ (j : ℝ) := by positivity
      rw [spline_step u l (by linarith : 1 ≤ t), ih l (by linarith : (j : ℝ) ≤ t - 1),
        List.drop_succ_cons, show t - 1 - j = t - (j + 1 : ℝ) by ring]

theorem split_spline (u : ℤ) (l : List ℤ) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..↑(u :: l).length, g (spline (u :: l) x)) =
      (∫ x in (0 : ℝ)..1, g (line u (l.headD 0) x)) +
      ∫ x in (0 : ℝ)..↑l.length, g (spline l x) := by
  have hi : ∀ a b, IntervalIntegrable (fun x => g (spline (u :: l) x)) volume a b :=
    fun a b => (hg.comp (continuous_spline _)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 _)]
  congr 1
  · refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp only [spline,ite_eq_left hx.2]
  · have he := intervalIntegral.integral_comp_sub_right (a := 1) (b := ↑(u :: l).length)
      (fun x => g (spline l x)) 1
    rw [sub_self,List.length_cons,Nat.cast_add,Nat.cast_one, add_sub_cancel_right] at he
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,← he]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (by simp : (1 : ℝ) ≤ l.length + (1 : ℝ))]
    intro x hx
    exact congrArg g (spline_step u l hx.1)

theorem spline_area (l : List ℤ) :
    2 * (∫ x in (0 : ℝ)..↑l.length, spline l x) = zeroSum l := by
  induction l with
  | nil => simp [zeroSum]
  | cons u l ih =>
    have he := split_spline u l id continuous_id
    simp only [id_eq] at he
    rw [he, mul_add, ih, line_area]
    simp only [zeroSum, List.headD_cons, List.sum_cons]
    push_cast
    ring

theorem spline_wing (l : List ℤ) :
    2 * (∫ x in (0 : ℝ)..↑l.length, max (spline l x) 0) * areaScale ≤ wingSum l := by
  induction l with
  | nil => simp [wingSum]
  | cons u l ih =>
    rw [split_spline u l (fun x => max x 0) (by fun_prop),mul_add,add_mul,wingSum,
      Nat.cast_add]
    exact add_le_add (area_bound u (l.headD 0)) ih

theorem tail_spline {l : List ℤ} {j : ℕ} (hj : j ≤ l.length) (g : ℝ → ℝ) :
    (∫ x in (j : ℝ)..↑l.length, g (spline l x)) =
    ∫ x in (0 : ℝ)..↑(l.drop j).length, g (spline (l.drop j) x) := by
  have he := intervalIntegral.integral_comp_sub_right (a := ↑j) (b := ↑l.length)
    (fun x => g (spline (l.drop j) x)) j
  rw [sub_self,← Nat.cast_sub hj,← List.length_drop] at he
  rw [← he]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (by exact_mod_cast hj : (j : ℝ) ≤ l.length)]
  intro x hx
  exact congrArg g (drop_spline l j hx.1)

end PrimeGaps.Fourier
