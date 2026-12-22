import PXBlocks
import PXSmall

/-! Accounting for the dyadic coordinate and the sign. -/
open Module LinearMap CasselsRelations.Arith FourSelmer.Flip
noncomputable section
namespace FourSelmer.Signed
open Patch
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000

lemma full_dim (P : Finset Nat.Primes) : finrank F (Box P) ≤ 2 * (P.card+1) := by
  have a := charge P (fun p => Nat.card (SC (fp p))) (fun p => (pad_count p).le)
  rw [← Finset.prod_attach] at a
  have k : Nat.card (Box P) ≤ 2^(2*(P.card+1)) := by
    rw [Nat.card_pi,Fintype.prod_option]
    change Nat.card (SC .real) * (∏ i : ↥P, Nat.card (SC (fp i.val))) ≤ _
    rw [show Nat.card (SC .real) = 2 from real_count,pow_mul,pow_succ']
    exact (Nat.mul_le_mul_left 2 a).trans_eq (mul_assoc 2 2 _).symm
  rw [count_exp (Box P)] at k
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k

theorem half {P : Finset Nat.Primes} {A : Submodule F (Box P)}
    (h : A ≤ (form P).orthogonal A) (hi : P.card+1 ≤ finrank F A) :
    (form P).orthogonal A = A ∧ finrank F A = P.card+1 ∧
      finrank F (Box P) = 2 * (P.card + 1) := by
  have d := LinearMap.BilinForm.finrank_orthogonal (sep P) A
  have k := Submodule.finrank_mono h
  have e := full_dim P
  refine ⟨(Submodule.eq_of_le_of_finrank_le h (by omega)).symm,by omega,by omega⟩

#print axioms half
end FourSelmer.Signed
