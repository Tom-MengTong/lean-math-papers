import EVGeometry
import CasselsArithmetic.AbsolutePair
import CasselsArithmetic.ExactSumPlaces

/-! Move a sum of Brauer invariants indexed by bundled primes to the
finite product used in the geometric readings. Real vanishing and
two-torsion are kept visible here. -/
noncomputable section
open TauCeti ContCohomology CasselsRelations.Arith Classical
namespace FourSelmer.Bridge
open FourSelmer.Replace
open Delta
local notation "toQZ" => ZMod.toRatAddCircle 2

def signAt (c : MS.LocalBr) (p : ℕ) : Bit :=
  if h : p.Prime then if c (.finite p h) = 0 then 0 else 1 else 0

theorem via_inv (c : MS.LocalBr) (p : Nat.Primes) :
    MS.finiteInv c p = 0 ↔ signAt c p.val = 0 := by
  rw [ExactSum.finite_zero,signAt,dite_eq_left p.property]
  simp

theorem total_sign (c : MS.LocalBr) (r : c .real = 0)
    (hs : Function.HasFiniteSupport (MS.finiteInv c))
    (d : ∀ v, (2:ℕ) • c v = 0)
    (z : Bit) (e : toQZ z = total c) :
    (fun p => sgn (signAt c p)).HasFiniteMulSupport ∧
      sgn z = ∏ᶠ p, sgn (signAt c p) := by
  let S := hs.toFinset
  let T := S.image (fun p : Nat.Primes => p.val)
  have h : Function.mulSupport (fun p => sgn (signAt c p)) ⊆ (T:Set ℕ) := by
    intro p a
    change sgn (signAt c p) ≠ 1 at a
    by_cases hp : p.Prime
    · let q : Nat.Primes := ⟨p,hp⟩
      have b : MS.finiteInv c q ≠ 0 := fun b => a (by
        change sgn (signAt c q.val) = 1
        rw [(via_inv _ _).mp b,sgn_zero])
      exact Finset.mem_image.mpr ⟨q,hs.mem_toFinset.mpr b,rfl⟩
    exact (a (by rw [signAt,dite_eq_right hp,sgn_zero])).elim
  refine ⟨T.finite_toSet.subset h,?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ h]
  have m (p : Nat.Primes) : MS.finiteInv c p = toQZ (signAt c p.val) := by
    refine read_binary _ _ ?_ (via_inv c p)
    let _ : Fact p.val.Prime := ⟨p.property⟩
    change (2:ℕ) • ClassFieldTheory.invMap ℚ_[p.val] (c (.finite p.val p.property)) = 0
    have q : (2:ℕ) • (c (.finite p.val p.property) : TauCeti.ClassFieldTheory.Br ℚ_[p.val]) = 0 := d _
    exact (map_nsmul (ClassFieldTheory.invMap ℚ_[p.val]) 2 (c (.finite p.val p.property))).symm.trans
      ((congrArg (ClassFieldTheory.invMap ℚ_[p.val]) q).trans (map_zero _))
  have hz : z = ∑ p ∈ S, signAt c p.val := by
    apply ZMod.toRatAddCircle_injective 2
    rw [e,total,r,map_zero,zero_add,finsum_eq_sum_of_support_subset _
      (show Function.support (MS.finiteInv c) ⊆ (S:Set Nat.Primes) from
        fun _ a => hs.mem_toFinset.mpr a),map_sum]
    exact Finset.sum_congr rfl fun p _ => m p
  rw [hz]
  unfold T
  erw [Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
  change sgn (∑ p ∈ S, signAt c p.val) = ∏ p ∈ S, sgn (signAt c p.val)
  clear hz h T
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s t ih => rw [Finset.sum_insert t,Finset.prod_insert t,sgn_add,ih]

#print axioms total_sign
end FourSelmer.Bridge
