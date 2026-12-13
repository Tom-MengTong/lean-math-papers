import PrimeGaps07998.Increment

/-! Zero extension is made on the full original interval. Every shifted
correlation still uses the actual intersection, including the last point. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Finset
open scoped ComplexConjugate

def pad (a b : ℤ) (H : ℕ) := Icc (a-(H:ℤ)) b

def col (f : ℤ → ℝ) (a b : ℤ) (r : ℕ) (n : ℤ) :=
  if n+r ∈ Icc a b then e (f (n+r)) else 0

def gap (f : ℤ → ℝ) (r : ℕ) (n : ℤ) := f (n+r) - f n

theorem pad_card {a b : ℤ} (hab : a ≤ b) (H : ℕ) :
    ((pad a b H).card:ℝ) = ((b:ℝ)-a+1)+H := by
  rw [pad,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

theorem shift_sum (f : ℤ → ℝ) (a b : ℤ) {r H : ℕ} (hr : r ≤ H) :
    ∑ n ∈ pad a b H, col f a b r n = segment f a b := by
  rw [segment]
  simp only [col,← sum_filter]
  refine sum_bij' (fun n _ => n+r) (fun m _ => m-r)
    (fun n hn => (mem_filter.mp hn).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    simp only [mem_filter,mem_Icc,pad] at *
    omega
  · intro n _; simp
  · intro m _; simp

theorem shift_diag (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) {r H : ℕ} (hr : r ≤ H) :
    ∑ n ∈ pad a b H, ‖col f a b r n‖^2 = (b:ℝ)-a+1 := by
  have hE (n : ℤ) : ‖col f a b r n‖^2 = if n+r ∈ Icc a b then (1:ℝ) else 0 := by
    unfold col
    split <;> simp
  have hcard : ((Icc a b).card:ℝ) = (b:ℝ)-a+1 := by simpa [pad] using pad_card hab 0
  simp only [hE,← sum_filter]
  rw [← hcard]
  have he : ((Icc a b).card:ℝ) = ∑ _n ∈ Icc a b, (1:ℝ) := by simp
  rw [he]
  refine sum_bij' (fun n _ => n+r) (fun m _ => m-r)
    (fun n hn => (mem_filter.mp hn).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    simp only [mem_filter,mem_Icc,pad] at *
    omega
  · intro n _; simp
  · intro m _; simp

theorem shift_corr (f : ℤ → ℝ) (a b : ℤ) {r s H : ℕ} (hr : r ≤ s) (hs : s ≤ H) :
    (∑ n ∈ pad a b H, col f a b s n * conj (col f a b r n)) =
      segment (gap f (s-r)) a (b-((s-r:ℕ):ℤ)) := by
  have hcast : ((s-r:ℕ):ℤ) = s-r := Int.ofNat_sub hr
  have hE (n : ℤ) :
      col f a b s n * conj (col f a b r n) =
        if n+r ∈ Icc a (b-((s-r:ℕ):ℤ)) then e (gap f (s-r) (n+r)) else 0 := by
    unfold col
    by_cases h : n+r ∈ Icc a (b-((s-r:ℕ):ℤ))
    · have h1 : n+r ∈ Icc a b := by simp only [mem_Icc] at *; omega
      have h2 : n+s ∈ Icc a b := by simp only [mem_Icc] at *; omega
      rw [ite_eq_left h1,ite_eq_left h2,ite_eq_left h,gap,sub_eq_add_neg,e_add,e_neg]
      rw [show n+↑r+↑(s-r:ℕ) = n+↑s by omega]
    · rw [ite_eq_right h]
      by_cases h1 : n+r ∈ Icc a b
      · have h2 : n+s ∉ Icc a b := by simp only [mem_Icc] at *; omega
        rw [ite_eq_right h2,zero_mul]
      · rw [ite_eq_right h1,map_zero,mul_zero]
  simp only [hE,← sum_filter,segment]
  refine sum_bij' (fun n _ => n+r) (fun m _ => m-r)
    (fun n hn => (mem_filter.mp hn).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    simp only [mem_filter,mem_Icc,pad] at *
    omega
  · intro n _; simp
  · intro m _; simp

end PrimeGaps.Osc
