import VLCells

/-! One admissible test attains the sum of the absolute deviations,
simultaneously on every tuple. Its choice uses the signed measure, not
any extra argument supplied to a test at evaluation time. -/
noncomputable section
open Finset FourSelmer.Replace FourSelmer.Sample FourSelmer.NormGrid
open scoped Classical
namespace FourSelmer.Chart.Observe

variable {n : ℕ} {G : List ℕ → Finset ℕ} {D : Data n}
  {t : ℕ → ℕ} {l k : ℤ} {m : List ℕ} {c : ℕ → ℂ}

def rotate (z : ℂ) : ℂ := (‖z‖ : ℂ) / z

theorem rotate_mul (z : ℂ) : rotate z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

theorem norm_rotate (z : ℂ) : ‖rotate z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h, rotate]
  simp [rotate, div_self (norm_ne_zero_iff.mpr h)]

def best (G : List ℕ → Finset ℕ) (D : Data n) (t : ℕ → ℕ) (l k : ℤ)
    (c : ℕ → ℂ) : Test n := flat fun o => rotate (deviation G D t l k c o.m o)

theorem best_ok : bounded (best G D t l k c) :=
  fun _ _ _ _ _ _ => norm_rotate _

def sumNorm (G : List ℕ → Finset ℕ) (D : Data n) (t : ℕ → ℕ) (l k : ℤ)
    (c : ℕ → ℂ) (m : List ℕ) : ℝ :=
  ∑ o ∈ outcomes l k m G D t, ‖deviation G D t l k c m o‖

theorem attained :
    ‖∑ p ∈ G m, c p * gap (best G D t l k c) l k m (t p) p (D m p)‖ =
      sumNorm G D t l k c m := by
  rw [← expand_cells]
  have hh : (∑ o ∈ outcomes l k m G D t,
      unpack (best G D t l k c) o * deviation G D t l k c m o) =
        (sumNorm G D t l k c m : ℂ) := by
    rw [sumNorm,Complex.ofReal_sum]
    refine sum_congr rfl fun o ho => ?_
    change rotate (deviation G D t l k c o.m o) * _ = _
    rw [outcome_tuple ho,rotate_mul]
  have h : 0 ≤ sumNorm G D t l k c m := sum_nonneg fun _ _ => norm_nonneg _
  rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]

theorem upper {u : Test n} (hu : bounded u) :
    ‖∑ p ∈ G m, c p * gap u l k m (t p) p (D m p)‖ ≤ sumNorm G D t l k c m := by
  rw [← expand_cells]
  refine (norm_sum_le _ _).trans (sum_le_sum fun o _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu _ _ _ _ _ _)

#print axioms attained
#print axioms upper
end FourSelmer.Chart.Observe
