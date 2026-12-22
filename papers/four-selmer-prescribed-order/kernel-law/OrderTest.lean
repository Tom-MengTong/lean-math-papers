import PrescribedOrder
import BlockEstimate

open Finset FourSelmer.Flip
noncomputable section
namespace FourSelmer.TestLaw

def orderTest (m : ℕ) (f : ℕ → ℂ) (r k : ℕ) : ℂ :=
  if r ≤ 2*m ∧ k = 2^(2*m-r) then f (2*m-r) else 0

lemma order_bound (m : ℕ) (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) (r k : ℕ) :
    ‖orderTest m f r k‖ ≤ 1 := by unfold orderTest; split; exact hf _; simp

theorem test_order_model (m : ℕ) (f : ℕ → ℂ) (r : ℕ) :
    model r (orderTest m f r) =
      ∑ j ∈ range (2*m+1), if r+j = 2*m then (law (2*m-j) j:ℂ) * f j else 0 := by
  by_cases hr : r ≤ 2*m
  · rw [enlarge (Nat.lt_succ_of_le hr)]
    apply sum_congr rfl
    intro j _
    unfold orderTest
    simp only [pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)]
    by_cases he : r+j = 2*m
    · rw [ite_eq_left he,ite_eq_left ⟨hr,by omega⟩,
          show 2*m-j = r by omega,show 2*m-r = j by omega]
    · rw [ite_eq_right he,ite_eq_right (by omega),mul_zero]
  · simp [model,orderTest,hr,show ∀ j, r+j ≠ 2*m from fun j => by omega]

theorem test_order_value (m : ℕ) (f : ℕ → ℂ) (r k : ℕ) :
    orderTest m f r (2^k) =
      ∑ j ∈ range (2*m+1), if r+j = 2*m ∧ k=j then f j else 0 := by
  simp only [orderTest,pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)]
  rw [sum_eq_single k]
  · split_ifs <;> first | rfl | congr 1; omega
  · intro j _ hj
    exact ite_eq_right (by omega)
  · intro h
    simp at h
    exact ite_eq_right (by omega)
#print axioms test_order_model
#print axioms test_order_value
end FourSelmer.TestLaw
