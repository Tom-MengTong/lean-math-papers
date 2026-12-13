import PrimeGaps07998.PaddedShift

/-! A finite van der Corput inequality with literal shifted intersections. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Finset
open scoped ComplexConjugate

def block (f : ℤ → ℝ) (a b : ℤ) (h : ℕ) (n : ℤ) :=
  ∑ r ∈ range h, col f a b r n

def off (f : ℤ → ℝ) (a b : ℤ) (H : ℕ) :=
  ∑ k ∈ Icc 1 H, ‖segment (gap f k) a (b-k)‖

theorem block_sum (f : ℤ → ℝ) (a b : ℤ) (H : ℕ) :
    ∑ n ∈ pad a b H, block f a b H n = (H:ℂ) * segment f a b := by
  unfold block
  rw [sum_comm]
  calc
    _ = ∑ _r ∈ range H, segment f a b := sum_congr rfl
      (fun _ hr => shift_sum f a b (mem_range.mp hr).le)
    _ = _ := by simp [nsmul_eq_mul]

theorem off_bound (f : ℤ → ℝ) (a b : ℤ) {h H : ℕ} (hh : h ≤ H) :
    (∑ n ∈ pad a b H, (col f a b h n * conj (block f a b h n)).re) ≤ off f a b H := by
  let v (k : ℕ) := ‖segment (gap f k) a (b-k)‖
  have hr : (∑ r ∈ range h, v (h-r)) = ∑ k ∈ Icc 1 h, v k := by
    refine sum_bij' (fun r _ => h-r) (fun k _ => h-k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals simp only [mem_Icc,mem_range]; intros; omega
  have he : ∀ (s : Finset ℤ) (w : ℤ → ℂ), (∑ n ∈ s, w n).re = ∑ n ∈ s, (w n).re := by
    intro s w
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih => simp [sum_insert hn,ih]
  rw [← he]
  refine (Complex.re_le_norm _).trans ?_
  simp only [block,map_sum,mul_sum]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ r ∈ range h, v (h-r) := by
      refine sum_congr rfl ?_
      intro r hr'
      rw [shift_corr f a b (mem_range.mp hr').le hh]
    _ = _ := hr
    _ ≤ off f a b H := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hh)
      (by intros; exact norm_nonneg _)

theorem block_energy (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) {h H : ℕ} (hh : h ≤ H) :
    (∑ n ∈ pad a b H, ‖block f a b h n‖ ^ 2) ≤
      h * (((b:ℝ)-a+1)+2 * off f a b H) := by
  induction h with
  | zero => simp [block]
  | succ h ih =>
    have h' : h ≤ H := by omega
    have step (n : ℤ) : ‖block f a b (h+1) n‖ ^ 2 =
        ‖col f a b h n‖ ^ 2 + ‖block f a b h n‖ ^ 2 +
          2 * (col f a b h n * conj (block f a b h n)).re := by
      have eq : block f a b (h+1) n = col f a b h n + block f a b h n := by
        rw [block,sum_range_succ,add_comm]
        rfl
      rw [eq,← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    simp only [step,sum_add_distrib,← mul_sum,shift_diag f hab h',Nat.cast_succ]
    linarith only [ih h',off_bound f a b h']

theorem van_der_corput (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) (H : ℕ) :
    (H:ℝ)^2 * ‖segment f a b‖^2 ≤
      (((b:ℝ)-a+1)+H) * (H * (((b:ℝ)-a+1)+2 * off f a b H)) := by
  have h := sum_mul_sq_le_sq_mul_sq (pad a b H) (fun _ => (1:ℝ))
    (fun n => ‖block f a b H n‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  have hs := norm_sum_le (pad a b H) (block f a b H)
  rw [block_sum,norm_mul,Complex.norm_natCast] at hs
  rw [← mul_pow,← pad_card hab H]
  exact (pow_le_pow_left₀ (by positivity) hs 2).trans
    (h.trans (mul_le_mul_of_nonneg_left (block_energy f hab (le_refl H)) (by positivity)))

end PrimeGaps.Osc
