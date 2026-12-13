import PrimeGaps07998.Tent

/-! Identify the recursively defined spline on the entire real axis.
The knot at zero is the only one that occurs in both reflections. -/
noncomputable section
namespace PrimeGaps.Fourier
open Set

def ray : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a * tent x + ray l (x-1)

theorem tent_neg (x : ℝ) : tent (-x) = tent x := by simp [tent]
theorem tent_left {x : ℝ} (h : x ≤ -1) : tent x = 0 := by
  rw [tent,abs_of_nonpos (by linarith : x ≤ 0),max_eq_right (by linarith)]

theorem ray_front (l : List ℤ) {x : ℝ} (hx : x ≤ 0) :
    ray l x = (l.headD 0 : ℝ) * tent x := by
  induction l generalizing x with
  | nil => simp [ray]
  | cons a l ih =>
    rw [ray,ih (by linarith : x-1 ≤ 0),tent_left (by linarith : x-1 ≤ -1)]
    simp

theorem ray_eq (l : List ℤ) {x : ℝ} (hx : 0 ≤ x) : ray l x = spline l x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [ray]
    rcases le_total x 1 with h|h
    · rw [ray_front l (by linarith : x-1 ≤ 0)]
      simp only [tent, abs_of_nonneg hx,abs_of_nonpos (by linarith : x-1 ≤ 0),
        max_eq_left (by linarith : 0 ≤ 1-x),max_eq_left (by linarith : 0 ≤ 1- -(x-1)),
        spline,ite_eq_left h,line]
      ring
    · rw [spline_step a l h,ih (by linarith : 0 ≤ x-1),tent,abs_of_nonneg hx,
        max_eq_right (by linarith : 1-x ≤ 0),mul_zero,zero_add]

def symmetric (j : ℕ) (l : List ℤ) (x : ℝ) := ray l (x-j) + ray l (-x-j)

theorem spline_symm (l : List ℤ) (x : ℝ) :
    spline l |x| = symmetric 0 l x - (l.headD 0 : ℝ) * tent x := by
  simp only [symmetric,Nat.cast_zero,sub_zero]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,ray_eq _ h,ray_front _ (neg_nonpos.mpr h),tent_neg]
    ring
  · rw [abs_of_nonpos h,ray_eq _ (neg_nonneg.mpr h),ray_front _ h]
    ring

theorem symmetric_cons (j : ℕ) (a : ℤ) (l : List ℤ) (x : ℝ) :
    symmetric j (a::l) x = a * (tent (x-j) + tent (x+j)) + symmetric (j+1) l x := by
  simp only [symmetric,ray,Nat.cast_add,Nat.cast_one]
  rw [show -x-j = -(x+j:ℝ) by ring,tent_neg,
    show -(x+(j:ℝ))-1 = -x-(j+1:ℝ) by ring,sub_sub]
  ring

@[fun_prop] theorem tent_cont : Continuous tent :=
  (continuous_const.sub continuous_abs).max continuous_const

theorem tent_compact : HasCompactSupport tent := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro x hx
  exact max_eq_right (sub_nonpos.mpr (le_of_not_ge fun h => hx (abs_le.mp h)))

@[simp] theorem symmetric_nil (j : ℕ) : symmetric j [] = 0 := by
  ext x
  simp [symmetric,ray]

theorem symmetric_compact (j : ℕ) (l : List ℤ) : HasCompactSupport (symmetric j l) := by
  induction l generalizing j with
  | nil => rw [symmetric_nil]; exact HasCompactSupport.zero
  | cons a l ih =>
    simp_rw [show symmetric j (a::l) = _ from funext (symmetric_cons j a l)]
    exact (((tent_compact.comp_homeomorph (Homeomorph.subRight (j:ℝ))).add
      (tent_compact.comp_homeomorph (Homeomorph.addRight (j:ℝ)))).mul_left (f := fun _ => (a:ℝ))).add (ih _)

@[fun_prop] theorem symmetric_cont (j : ℕ) (l : List ℤ) : Continuous (symmetric j l) := by
  induction l generalizing j with
  | nil => rw [symmetric_nil]; exact continuous_const
  | cons a l ih =>
    rw [show symmetric j (a::l) = _ from funext (symmetric_cons j a l)]
    exact Continuous.add (by fun_prop) (ih _)

end PrimeGaps.Fourier
