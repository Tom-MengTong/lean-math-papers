import PXSpace
import ZTArea
import PXIntersection

/-! Accounting for the dyadic coordinate and the sign. -/
open Module LinearMap CasselsRelations.Arith FourSelmer.Flip
noncomputable section
namespace FourSelmer.Signed
open Patch
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000

def twoPrime : Nat.Primes := ⟨2,by decide⟩

lemma pad_count (p : Nat.Primes) : Nat.card (SC (fp p)) =
    if p.val = 2 then 8 else 4 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact unit_count p.val

instance finite_sc (v : CasselsRelations.Arith.Place) : Finite (SC v) := by
  apply Nat.finite_of_card_ne_zero
  cases v with
  | real => exact real_count.trans_ne (by decide)
  | finite p hp =>
    rw [pad_count ⟨p,hp⟩]
    split <;> decide

#print axioms finite_sc
end FourSelmer.Signed
