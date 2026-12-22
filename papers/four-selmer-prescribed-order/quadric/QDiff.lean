import QTriangle
/-! One differencing step. The bound is independent of both the initial
coordinate and the linear frequency. -/
open Finset Real
open scoped ComplexConjugate
namespace FourSelmer.Arc
noncomputable section

def atom (b θ r : ℝ) (j : ℕ) := E (b*(r+j)^2+θ*(r+j))
def pulse (b θ r : ℝ) (n : ℕ) := ∑ j ∈ range n, atom b θ r j
def corr (b θ r : ℝ) (n h : ℕ) :=
  ∑ j ∈ range (n-h), atom b θ r (j+h) * conj (atom b θ r j)

@[simp] lemma atom_norm (b θ r : ℝ) (j : ℕ) : ‖atom b θ r j‖ = 1 := norm_E _

lemma pulse_trivial (b θ r : ℝ) (n : ℕ) : ‖pulse b θ r n‖ ≤ n :=
  (norm_sum_le _ _).trans (by simp)

lemma corr_trivial (b θ r : ℝ) (n h : ℕ) : ‖corr b θ r n h‖ ≤ n := by
  unfold corr
  refine (norm_sum_le _ _).trans ?_
  simp

lemma E_lin (u : ℝ) (j : ℕ) : E (u*j) = E u ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ,mul_add,mul_one,E_add,ih,pow_succ]

lemma corr_exact (b θ r : ℝ) (n h : ℕ) :
    corr b θ r n h = E (b*(2*r*h+h^2)+θ*h) *
      ∑ j ∈ range (n-h), E (2*b*h) ^ j := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [atom,atom,←E_sub,←E_lin,←E_add]
  apply congrArg E; push_cast; ring

lemma corr_space (b θ r : ℝ) (n h : ℕ) :
    ‖corr b θ r n h‖ * |remZ (2*b*h)| ≤ 1 := by
  have he : ‖corr b θ r n h‖ * ‖E (2*b*h)-1‖ ≤ 2 := by
    rw [corr_exact,norm_mul,norm_E,one_mul,←norm_mul,geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_E,one_pow,norm_one]; norm_num
  linarith [mul_le_mul_of_nonneg_left (E_min (2*b*h)) (norm_nonneg (corr b θ r n h))]

#print axioms corr_space
end
end FourSelmer.Arc
