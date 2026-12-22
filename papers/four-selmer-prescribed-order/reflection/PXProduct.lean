import PXSpace
import ZWSymbol
import ZWTotal
import CasselsArithmetic.ExactSumLaw

/-! Rational Hilbert reciprocity including the real sign, at the same
indices used by the Kummer spaces. -/
noncomputable section
open TauCeti CasselsRelations.Arith FourSelmer.Flip TauCeti.ClassFieldTheory
namespace FourSelmer.Signed
open Patch Bridge
local notation "ι" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 900000

def inc (K : Type) [Field K] [Algebra ℚ K] : ℚˣ →* Kˣ :=
  Units.map (algebraMap ℚ K).toMonoidHom

abbrev atV (v : CasselsRelations.Arith.Place) (a : ℚˣ) : SC v :=
  value (inc (Loc v) a)

def vec (P : Finset Nat.Primes) (a : ℚˣ) : Box P :=
  fun i => atV (spot i) a

theorem bit_base (v : CasselsRelations.Arith.Place) (a b : ℚˣ) :
    ExactSum.base (brauer a b) v = 0 ↔ pairBit (atV v a) (atV v b) = 0 := by
  rw [ExactSum.base,brauer,brBaseChange_kummerBrauerClass,
    kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one,atV,atV,read_zero]
  rfl

lemma loc_zero (v : CasselsRelations.Arith.Place) (x : Br (Loc v)) :
    placeInv v x = 0 ↔ x = 0 := by
  cases v with
  | real => exact map_eq_zero_iff _ realInv_injective
  | finite p hp =>
    let _ : Fact p.Prime := ⟨hp⟩
    exact map_eq_zero_iff _ (invMap ℚ_[p]).injective

lemma loc_eq (v : CasselsRelations.Arith.Place) (a b : ℚˣ) :
    placeInv v (ExactSum.base (brauer a b) v) = ι (pairBit (atV v a) (atV v b)) := by
  refine read_binary _ _ ?_ ((loc_zero v _).trans (bit_base v a b))
  rw [← map_nsmul,ExactSum.base,← map_nsmul,brauer,
    nsmul_kummerBrauerClass_eq_zero,map_zero,map_zero]

theorem product (P : Finset Nat.Primes) (a b : ℚˣ)
    (off : ∀ p, p ∉ P → pairBit (atV (fp p) a) (atV (fp p) b) = 0) :
    form P (vec P a) (vec P b) = 0 := by
  let w := ExactSum.base (brauer a b)
  have h := ExactSum.all (brauer a b)
    (nsmul_kummerBrauerClass_eq_zero _ _ _ _)
  have hs : Function.support (MS.finiteInv w) ⊆ (P:Set Nat.Primes) := by
    intro p e
    by_contra n
    exact e ((ExactSum.finite_zero w p).mpr ((bit_base (fp p) a b).mpr (off p n)))
  change Delta.total w = 0 at h
  rw [Delta.total,finsum_eq_sum_of_support_subset _ hs,← Finset.sum_attach] at h
  apply ZMod.toRatAddCircle_injective 2
  rw [form_apply,Fintype.sum_option,map_zero,← h,map_add,map_sum]
  exact congrArg₂ (· + ·) (loc_eq .real a b).symm
    (Finset.sum_congr rfl (fun i _ => (loc_eq (fp i.val) a b).symm))

#print axioms product
end FourSelmer.Signed
