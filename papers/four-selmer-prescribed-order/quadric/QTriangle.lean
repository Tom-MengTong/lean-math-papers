import QWave
/-! Square differencing on a finite integer interval. -/
open Finset Real
open scoped ComplexConjugate
namespace FourSelmer.Arc
noncomputable section

def upper (n : ℕ) (u : ℕ → ℂ) :=
  ∑ h ∈ range n, ∑ i ∈ range (n-h), u (i+h)*conj (u i)

lemma upper_eq (n : ℕ) (u : ℕ → ℂ) : upper n u =
    ∑ i ∈ range n, ∑ j ∈ range n, if i ≤ j then u j*conj (u i) else 0 := by
  calc
    _ = ∑ i ∈ range n, ∑ h ∈ range n, if i+h < n then u (i+h)*conj (u i) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [←sum_filter]
      have he : {i ∈ range n | i+h<n} = range (n-h) := by
        ext i; simp only [mem_filter,mem_range]; omega
      rw [he]
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [←sum_filter,←sum_filter]
      have he : {h ∈ range n | i+h<n} = range (n-i) := by
        ext h; simp only [mem_filter,mem_range]; omega
      have hf : {j ∈ range n | i ≤ j} = Ico i n := by
        ext h; simp only [mem_filter,mem_range,mem_Ico]; omega
      rw [he,hf,sum_Ico_eq_sum_range]

lemma upper_sq (n : ℕ) (u : ℕ → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    upper n u + conj (upper n u) = ((‖∑ i ∈ range n, u i‖^2 + n : ℝ):ℂ) := by
  have he : conj (upper n u) =
      ∑ i ∈ range n, ∑ j ∈ range n, if j ≤ i then u j*conj (u i) else 0 := by
    rw [upper_eq,map_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      rw [map_sum]
      exact sum_congr rfl fun j _ => by split <;> simp [mul_comm]
  have ht : (∑ i ∈ range n, u i) * (∑ i ∈ range n, conj (u i)) =
      ∑ i ∈ range n, ∑ j ∈ range n, u j * conj (u i) := by rw [sum_mul_sum,sum_comm]
  rw [he,upper_eq,Complex.ofReal_add,Complex.ofReal_pow,←Complex.mul_conj',map_sum,
    show ((n:ℝ):ℂ) = ∑ i ∈ range n, ∑ j ∈ range n, if i = j then (1:ℂ) else 0 by
      simp; rw [filter_true_of_mem (fun _ hx => mem_range.mp hx),card_range],
    ht,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h.le,h.not_ge,h.ne]
  · simp [Complex.mul_conj',hu]
  · simp [h.le,h.not_ge,h.ne']

lemma upper_bound (n : ℕ) (u : ℕ → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    ‖∑ i ∈ range n, u i‖^2 ≤
      2*∑ h ∈ range n, ‖∑ i ∈ range (n-h), u (i+h)*conj (u i)‖ := by
  have h := norm_add_le (upper n u) (conj (upper n u))
  rw [upper_sq n u hu,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),←two_mul] at h
  exact ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans h).trans
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num))

#print axioms upper_bound
end
end FourSelmer.Arc
