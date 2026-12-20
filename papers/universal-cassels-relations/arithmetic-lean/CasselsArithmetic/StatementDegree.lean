module

public import CasselsArithmetic.StatementForm
public import CasselsArithmetic.BalanceParity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Statement
open Primes CasselsRelations.Frame Blocks42 Atlas Module LinearMap
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P}
    {b : I → Row} {D : ℕ} {g : Closure} {τ : Places}
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 60000

variable (t : Data o b D g τ)
local notation "U" => I → F

/-- The parity argument gives finiteness and even dimension for
every admissible twist, including twists outside the construction. -/
instance finite : Finite (V t) := by
  obtain ⟨d,s⟩ := Balance.parity t
  apply Nat.finite_of_card_ne_zero
  rw [Nat.card_congr (forget t).toEquiv,s]
  positivity

theorem order : Nat.card (Pure t) = 2 ^ finrank F (V t) := by
  let k := finrank F (V t)
  let a : Vec k ≃ₗ[F] V t := LinearEquiv.ofFinrankEq _ _ (by simp [k,Vec])
  exact (Nat.card_congr (a.toEquiv.trans (forget t).toEquiv).symm).trans (card_vec k)

theorem size (m : ℕ) : Nat.card (Pure t) = 2^m ↔ finrank F (V t) = m := by
  rw [order]
  exact (Nat.pow_right_injective (by decide : 1 < (2:ℕ))).eq_iff

theorem even : Even (finrank F (V t)) := Balance.even_of_size t (order t)

end Statement
end
end CasselsRelations.Arith
