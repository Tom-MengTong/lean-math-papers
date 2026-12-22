import FiberMarkov
import BinomLaw
open Finset FourSelmer.Signs FourSelmer.TestLaw
noncomputable section
namespace FourSelmer.Fibers

def support (h : ℕ) : Finset (ℕ × ℕ) :=
  (range (4*h+2)) ×ˢ ((range (4*h+2)).image fun j => 2^j)

lemma support_bound (h : ℕ) : (support h).card ≤ (4*h+2)^2 := by
  rw [support,card_product,card_range,sq]
  exact Nat.mul_le_mul_left _ (card_image_le.trans_eq (card_range _))

def atom (h t : ℕ) (x : ℕ × ℕ) :=
  target h t (fun r n => delta x (r,n))

theorem atom_sum (h t : ℕ) (f : ℕ × ℕ → ℂ) :
    ∑ x ∈ support h, atom h t x * f x = target h t (fun r n => f (r,n)) := by
  unfold atom target
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp_rw [mul_assoc,←mul_sum]
  congr 1
  unfold test model
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp_rw [mul_assoc,←mul_sum]
  have hs : (shifted t j,2^k) ∈ support h := by
    rw [support,mem_product]
    simp only [mem_range,shifted] at hj hk ⊢
    exact ⟨by omega,mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩⟩
  simp [delta,ite_mul,hs]

#print axioms atom_sum
end FourSelmer.Fibers
