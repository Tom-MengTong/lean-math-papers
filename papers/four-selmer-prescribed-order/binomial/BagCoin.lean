import AffineChain
import BlockOrder
open Finset
noncomputable section
namespace FourSelmer.Signs

theorem bag_succ (n : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ range (n+2), ((n+1).choose j:ℂ)*f j =
      ∑ j ∈ range (n+1), (n.choose j:ℂ)*(f j + f (j+1)) := by
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,Nat.cast_add,Nat.cast_one,one_mul,
    add_mul,mul_add,sum_add_distrib]
  have hv : (∑ j ∈ range (n+1), (n.choose (j+1):ℂ)*f (j+1)) + f 0 =
      ∑ j ∈ range (n+1), (n.choose j:ℂ)*f j := by
    have he := sum_range_succ' (fun j => (n.choose j:ℂ)*f j) (n+1)
    rw [sum_range_succ _ (n+1)] at he
    simpa using he.symm
  rw [←hv]
  ring

def prob (n j : ℕ) : ℝ := (n.choose j:ℝ)/2^n

theorem coin_binom (n : ℕ) (f : ℕ → ℂ) (k : ℕ) :
    (coin^[n] f) k = ∑ j ∈ range (n+1), (prob n j:ℂ)*f (k+j) := by
  induction n generalizing f with
  | zero => simp [prob]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    simp only [prob,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,
      Complex.ofReal_ofNat,coin]
    simp_rw [div_mul_eq_mul_div,←sum_div]
    rw [bag_succ n (fun j => f (k+j))]
    simp_rw [←add_assoc,mul_div_assoc',←sum_div,pow_succ]
    ring
#print axioms coin_binom
end FourSelmer.Signs
