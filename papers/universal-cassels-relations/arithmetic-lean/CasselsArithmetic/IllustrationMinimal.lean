module

public import CasselsArithmetic.IllustrationResults
public import CasselsArithmetic.BalanceBasis
public import CasselsArithmetic.BalanceParity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Illustration
open Primes CasselsRelations.Frame SquareTest Atlas MainResult
variable {rs : List Row} {d : ℕ}
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 60000

/-- Exactness and minimality in the *actual* family. The quantifier
in the lower bound ranges over every admissible twist. -/
def Minimum (c : Certificate rs d) (p : 0 < rs.length) (m : ℕ) : Prop :=
  let h := family c p
  (detects_all c h m).Infinite ∧ ∀ D (a : Admissible (oldData c) D),
    (∀ u, Rel (twist h a) u ↔ u ∈ CasselsRelations.line rs) →
      2^m ≤ Nat.card (Pure (twist h a))

theorem minimum_of_optimal (c : Certificate rs d) (p : 0 < rs.length)
    {m : ℕ} (o : Optimal rs m) : Minimum c p m := by
  refine ⟨attain c (family c p) o,?_⟩
  intro D a det
  let t := twist (family c p) a
  obtain ⟨k,e⟩ := Balance.parity t
  obtain ⟨Z,eq⟩ := Balance.any_table t e
  have line : LinearMap.ker Z = CasselsRelations.line rs :=
    Submodule.ext fun u => (eq u).symm.trans (det u)
  have lo := o.1 (2*k) 0 Z ⟨k,(Nat.add_zero _).trans (two_mul _)⟩ line
  rw [Nat.add_zero] at lo
  exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lo).trans_eq e.symm

theorem minimum42 : Minimum L42.certificate (by rw [L42.size];decide) 10 :=
  minimum_of_optimal _ _ list42.2

theorem minimum76 : Minimum L76.certificate (by rw [L76.size];decide) 14 :=
  minimum_of_optimal _ _ list76.2

end Illustration
end
end CasselsRelations.Arith
