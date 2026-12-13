import PrimeGaps07998.ReciprocalPair

/-! Exact positive energy of a frequency cell before the pair estimate.
The coefficient bound is used only after summing the long variable. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset Osc
open scoped ComplexConjugate

def wave (X : ℝ) (P : Pair → ℂ) (n : ℤ) (x : Pair) :=
  P x * e (X*slope x/n)

def cell (X : ℝ) (P : Pair → ℂ) (V : Finset Pair) (n : ℤ) :=
  ∑ x ∈ V, wave X P n x

theorem wave_product (X : ℝ) (P : Pair → ℂ) (n : ℤ) (x y : Pair) :
    wave X P n x * conj (wave X P n y) =
    P x * conj (P y) * e (sample (reciprocal (pairPhase X x y)) n) := by
  unfold wave sample reciprocal pairPhase
  rw [mul_sub,sub_div,sub_eq_add_neg,e_add,e_neg,map_mul]
  ring

theorem pair_expand (X : ℝ) (P : Pair → ℂ) (a b : ℤ) (V : Finset Pair) :
    ((∑ n ∈ Icc a b, ‖cell X P V n‖^2 : ℝ) : ℂ) =
      ∑ x ∈ V, ∑ y ∈ V, P x * conj (P y) *
        Osc.segment (sample (reciprocal (pairPhase X x y))) a b := by
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,cell,map_sum,
    sum_mul,mul_sum,wave_product,Osc.segment]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cell_energy {P : Pair → ℂ} {B : ℝ} {V : Finset Pair}
    (hp : ∀ x ∈ V, ‖P x‖ ≤ B) (X : ℝ) (a b : ℤ) :
    (∑ n ∈ Icc a b, ‖cell X P V n‖^2) ≤
      B^2 * (∑ x ∈ V, ∑ y ∈ V, pairCost X a b x y) := by
  have he := congrArg norm (pair_expand X P a b V)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
  rw [he,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro x hx
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro y hy
  rw [norm_mul,norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hp _ hx) (hp _ hy) (norm_nonneg _) ((norm_nonneg _).trans (hp _ hx)))
    (norm_nonneg _)

theorem norm_cauchy {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ s, f i * g i‖^2 ≤ (∑ i ∈ s, ‖f i‖^2)*(∑ i ∈ s, ‖g i‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun i => ‖g i‖)

end PrimeGaps.Ratios
