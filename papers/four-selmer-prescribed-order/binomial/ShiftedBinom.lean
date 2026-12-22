import BinomLaw
open Finset FourSelmer.TestLaw
noncomputable section
namespace FourSelmer.Signs
variable {B : Type} [Fintype B]

def weight (h : ℕ) (b : B → ℝ) (i : B × Fin (4*h+1)) := b i.1 * prob (4*h) i.2
def draw (h : ℕ) (t : B → ℕ) (i : B × Fin (4*h+1)) := shifted (t i.1) i.2

lemma weight_sum (h : ℕ) (b : B → ℝ) :
    ∑ i, weight h b i = ∑ i, b i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  change ∑ j : Fin (4*h+1), b i * prob (4*h) j = b i
  rw [←mul_sum,Fin.sum_univ_eq_sum_range (prob (4*h)),pmass,mul_one]

lemma target_sum (h : ℕ) (b : B → ℝ) (t : B → ℕ) (u : ℕ → ℕ → ℂ) :
    ∑ i, (weight h b i:ℂ)*model (draw h t i) (u (draw h t i)) =
      ∑ i, (b i:ℂ)*target h (t i) u := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  unfold target
  rw [←Fin.sum_univ_eq_sum_range,mul_sum]
  exact sum_congr rfl fun j _ => by simp [weight,test,draw,mul_assoc]

theorem shifted_weight (h m j : ℕ) (hj : j < 2*m) (b : B → ℝ)
    (t : B → ℕ) (ht : ∀ i, 1 ≤ t i) :
    expected m (weight h b) (draw h t) j =
      ∑ i, b i * prob (4*h) (2*m-j+t i-1) := by
  unfold expected
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  change (∑ k : Fin (4*h+1), if shifted (t i) k + j = 2*m then
    b i * prob (4*h) k else 0) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun k => if shifted (t i) k + j = 2*m then b i * prob (4*h) k else 0)]
  have he (k : ℕ) : shifted (t i) k + j = 2*m ↔ k = 2*m-j+t i-1 := by
    unfold shifted
    have := ht i
    omega
  simp only [he,sum_ite_eq',mem_range]
  split
  · rfl
  · rename_i ha
    simp [prob,Nat.choose_eq_zero_of_lt (show 4*h < 2*m-j+t i-1 by omega)]
#print axioms shifted_weight
end FourSelmer.Signs
