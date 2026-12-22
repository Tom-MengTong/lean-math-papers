import PointProduct
/-! The chosen moving point uses exactly the numerator and denominator
from the arithmetic calculation, with no further change of branch. -/
open FourSelmer.NormGrid FourSelmer.Short
namespace FourSelmer.Place
noncomputable section
open scoped Classical
variable {p A U q h : ℕ} {d : Short.Local A U} {I Q : Finset ℕ}

namespace Point
variable (a : Reduced d)
lemma reduced_eq :
    ((a.x:ℚ) / a.z)^2 - A*((a.y:ℚ) / a.z)^2 = (U:ℚ) := by
  have hz : (a.z:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  have eq : (a.x:ℚ)^2 - A*(a.y:ℚ)^2 = U*(a.z:ℚ)^2 := by exact_mod_cast a.eq
  field_simp
  linear_combination eq

def reduced : Point A :=
  ⟨a.x / (a.z:ℚ),a.y / (a.z:ℚ), by rw [reduced_eq a]; exact_mod_cast d.freeU.ne_zero⟩

@[simp] lemma reduced_N : (reduced a).N = U := reduced_eq a

lemma reduced_symbol (b : Choices) (q p : ℕ) :
    (reduced a).symbol b q p = factor a b q p := by
  by_cases e : SplitAt A p
  · let : Fact p.Prime := ⟨e.1⟩
    simp only [symbol,factor,dite_eq_left e]
    apply congrArg (fun x => H p x q)
    simp only [reduced, val,entry]
    push_cast
    ring
  · simp [symbol,factor,e]

lemma moving_product (H : Pool8 h Q) (b : Choices) (g : Ready h I U) (q : ℕ) :
    (reduced (pick H b g)).product b q = moving H b I U q := by
  rw [moving,dite_eq_left g]
  exact finprod_congr (reduced_symbol _ _ _)

#print axioms moving_product
end Point
end
end FourSelmer.Place
