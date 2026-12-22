import DirectLaw
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

open Finset Module FourSelmer.Flip
noncomputable section
namespace FourSelmer.TestLaw

def avg {A : Type} [Fintype A] (f : A → ℂ) := (∑ x, f x) / (Fintype.card A : ℂ)

def model (n : ℕ) (f : ℕ → ℂ) :=
  ∑ j ∈ range (n+1), (law n j : ℂ) * f (2^j)

lemma enlarge {n N : ℕ} (h : n < N) (f : ℕ → ℂ) :
    model n f = ∑ j ∈ range N, (law n j : ℂ) * f (2^j) := by
  refine sum_subset (range_mono h) (fun j _ hj => ?_)
  rw [paper_kernel, ite_eq_right (by simp at hj; omega)]
  simp

lemma model_gap {r s : ℕ} (hr : r ≤ s) (hp : r%2 = s%2)
    (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖model r f - model s f‖ ≤ 4/3*((2:ℝ)⁻¹^r - (2:ℝ)⁻¹^s) := by
  rw [enlarge (Nat.lt_succ_of_le hr), model, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ j ∈ range (s+1), |(law r j : ℝ) - (law s j : ℝ)|)
  · refine sum_le_sum fun j _ => ?_
    rw [← sub_mul, norm_mul, ← Rat.cast_sub, Complex.norm_ratCast, Rat.cast_sub]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf _)
  · have h := (Rat.cast_le (K := ℝ)).mpr (same_parity r s (s+1) hr hp (by omega))
    push_cast at h
    exact h

lemma avg_model {A : Type} [Fintype A] {r : ℕ} (size : A → ℕ)
    (hsize : ∀ x, ∃ j ≤ r, size x = 2^j)
    (h : ∀ j, (Nat.card {x // size x = 2^j} : ℚ) / Nat.card A = law r j)
    (f : ℕ → ℂ) : avg (fun x => f (size x)) = model r f := by
  have point (x : A) : f (size x) =
      ∑ j ∈ range (r+1), if size x = 2^j then f (2^j) else 0 := by
    obtain ⟨i,hi,e⟩ := hsize x
    simp only [e, pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)]
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]
  unfold avg model
  simp_rw [point]
  rw [sum_comm, sum_div]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← h j, ← sum_filter, sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.card_eq_fintype_card, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  ring

#print axioms avg_model
#print axioms model_gap
end FourSelmer.TestLaw
