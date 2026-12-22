import OGCell
open Real Finset Filter FourSelmer.Flip FourSelmer.Gaussian FourSelmer.Signs
noncomputable section
namespace FourSelmer.Central

def expect (h t : ℕ) := ∑ k ∈ range (4*h+1), prob (4*h) k * cell h (shifted t k)

variable {h t n : ℕ}

lemma expect_bounds (h t : ℕ) : expect h t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun k _ => mul_nonneg (prob_nonneg _ _) (cell_bounds _ _).1),?_⟩
  exact (sum_le_sum fun k _ => mul_le_of_le_one_right
    (prob_nonneg _ _) (cell_bounds _ (shifted t k)).2).trans_eq (pmass _)

lemma expect_dev (hh : 16 ≤ h) (ht : 1 ≤ t) (hp : (t:ℝ) ≤ span h) :
    |expect h t - rho/2| ≤ 4/3*((2:ℝ)⁻¹)^h + 8 * exp (-(√h/2)) := by
  have e : ∀ k : ℕ, |prob (4*h) k * cell h (shifted t k)-prob (4*h) k * evenPart t k| ≤
      prob (4*h) k * (4/3*((2:ℝ)⁻¹)^h) +
      4 * (if span h ≤ |(k:ℝ)-2*h| then prob (4*h) k else 0) := by
    intro k
    have a := prob_nonneg (4*h) k
    rw [←mul_sub,abs_mul,abs_of_nonneg a]
    split
    · rw [mul_comm (4:ℝ)]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left (rough _ _ _) a)
    · rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (fine hh ht hp (lt_of_not_ge (by assumption))) a
  rw [expect,←fair (n:=4*h) (by omega) t,←sum_sub_distrib]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => e k)).trans ?_
  rw [sum_add_distrib,←sum_mul,←mul_sum,pmass,one_mul]
  linarith only [deviation (h:=h) (by omega)]

theorem single (n : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → ¬high h t → |expect h t-rho/2| ≤ 10*saving h n := by
  filter_upwards [eventually_ge_atTop (16:ℕ),rapid n,deviation_small n,log_bound 2 one_pos]
    with h hh a b c t ht lo
  rw [one_mul] at c
  have e := expect_dev hh ht ((le_of_not_gt lo).trans (c.trans (span_sqrt (by omega))))
  linarith only [a h (.inr le_rfl),b,e,(saving_pos (by omega : 0 < h) n)]

#print axioms single
end FourSelmer.Central
