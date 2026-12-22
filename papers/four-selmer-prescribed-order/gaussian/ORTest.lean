import OGParity
import NGClip

/-! A different conditioning event: pure two-Selmer rank instead of
four-Selmer order. The parity factor now remains in the kernel law. -/
open Finset Real FourSelmer.Flip FourSelmer.Signs FourSelmer.Sample
open FourSelmer.Gaussian
noncomputable section
open scoped Classical
namespace FourSelmer.GivenRank

def kernel (r : ℕ) (U : Set ℕ) : ℝ :=
  ∑ j ∈ range (r+1), if j ∈ U then (law r j:ℝ) else 0

lemma full (r : ℕ) : kernel r Set.univ = 1 := by
  have v := congrArg (Rat.cast (K:=ℝ)) (Flip.mass r (r+1) (Nat.lt_succ_self r))
  simpa [kernel] using v

lemma bounds (r : ℕ) (U : Set ℕ) : kernel r U ∈ Set.Icc (0:ℝ) 1 := by
  have a : ∀ j, 0 ≤ (law r j:ℝ) := fun j => by exact_mod_cast law_nonneg r j
  refine ⟨sum_nonneg (fun j _ => by split;exact a j;exact le_rfl),?_⟩
  rw [←full r]
  unfold kernel
  refine sum_le_sum (fun j _ => ?_)
  simpa using (show (if j ∈ U then (law r j:ℝ) else 0) ≤ law r j from
    by split;exact le_rfl;exact a j)

def test (r : ℕ) (U : Set ℕ) (s n : ℕ) : ℂ :=
  if s=r ∧ Nat.log 2 n ∈ U then 1 else 0

lemma bounded (r : ℕ) (U : Set ℕ) (s n : ℕ) : ‖test r U s n‖ ≤ 1 := by
  unfold test
  split <;> simp

lemma test_value (r s : ℕ) (U : Set ℕ) :
    TestLaw.model s (test r U s) = if s=r then (kernel r U:ℂ) else 0 := by
  by_cases h : s=r
  · subst s
    rw [ite_eq_left rfl,TestLaw.model,kernel,Complex.ofReal_sum]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases v : j ∈ U <;> simp [test,Nat.log_pow (by decide : 1 < 2),v]
  · simp [TestLaw.model,test,h]

lemma binom_value {h r t : ℕ} (hr : 0 < r) (ht : 1 ≤ t)
    (e : r+t-1 ≤ 4*h) (U : Set ℕ) :
    target h t (test r U) = ((prob (4*h) (r+t-1) * kernel r U:ℝ):ℂ) := by
  simp only [target,Signs.test,test_value]
  rw [sum_eq_single_of_mem (r+t-1) (mem_range.mpr (Nat.lt_succ_of_le e))]
  · rw [show shifted t (r+t-1)=r by unfold shifted;omega,ite_eq_left rfl,Complex.ofReal_mul]
  · intro j _ v
    rw [ite_eq_right (show shifted t j ≠ r by unfold shifted;omega),mul_zero]

#print axioms binom_value
end FourSelmer.GivenRank
