module

public import VisibilityTwins.Example
public import VisibilityTwins.Comparison
public import VisibilityTwins.Lines
public import VisibilityTwins.Parameters
public import VisibilityTwins.Densities
public import VisibilityTwins.Energy

@[expose] public section

/-! A direct entry point with the signed-prime hypotheses of the paper. -/
namespace VisibilityTwins
open WeierstrassCurve

/-- Uniform arithmetic consequences. All three groups use the affine
Weierstrass models over the rationals. -/
def Consequences (D : ℤ) : Prop :=
  0 < D ∧ Squarefree D ∧
  Nat.card (E (D:ℚ)).Point = 2 ∧ Nat.card (Twin (D:ℚ)).Point = 2 ∧
  (∃ P : (Aux (D:ℚ)).Point, ¬ IsOfFinAddOrder P) ∧
  (∃ P : (Aux (D:ℚ)).Point, ∀ Q, P ≠ (3:ℕ) • Q)

theorem Input.consequences (i : Input) : Consequences i.D := by
  refine ⟨i.D_pos,?_,i.rational_card.1,i.rational_card.2,
    ⟨i.witnessPoint,i.witness_infinite⟩,i.aux_not_three_divisible⟩
  rw [← i.D_nat, Int.squarefree_natCast]
  exact i.D_squarefree

/-- Given only the progressions, sign and three primality conditions,
there are exactly two rational points on each twin, and an infinite
order point on the auxiliary curve. -/
theorem per_parameter (U V : ℤ) (q : ℕ) (hu : ∃ x : ℤ, U = 19 + 400920*x)
    (hv : ∃ y : ℤ, V = 11 + 400920*y) (hs : 0 < U*V)
    (he : (q : ℤ) = normForm U V) (pu : U.natAbs.Prime)
    (pv : V.natAbs.Prime) (pq : q.Prime) : Consequences (U*V*q) :=
  (Input.ofPrimePair U V q hu hv hs he pu pv pq).consequences

theorem Example.arithmetic :
    Consequences 418176002531612163503153422925373834449 := by
  rw [← Example.example_descent.1]
  exact Example.witness.consequences

end VisibilityTwins
