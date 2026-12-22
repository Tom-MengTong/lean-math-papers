import MixedSplit
import MixedRamEval
import MovingSigns
import InternalReads

/-! Separate the fixed formal columns and a single variable bit.
The columns make sense without local solubility of individual targets. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {a : ℕ} [Fact a.Prime] (e : Point a) (b : Choices) (J : Finset ℕ)

def constantTerm (q : ℕ) := bitOf ((e.mul (twiceRoot (Fact.out : a.Prime).ne_zero)).product b q)

def variableTerm (r : ZMod a) := bitOf (diagonal e r)

def mixedCode (r : ZMod a) : Bit :=
  (∑ q ∈ J, constantTerm e b q) + if a ∈ J then variableTerm e r else 0

lemma sgn_sum (f : ℕ → Bit) : sgn (∑ q ∈ J, f q) = ∏ q ∈ J, sgn (f q) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert q J h ih => rw [sum_insert h,sgn_add,ih,prod_insert h]

theorem code_sign {r : ZMod a} (h : ∀ q ∈ J, q ≠ 0)
    (hz : a ∈ J → BaseAt e (zPick e)) (hr : a ∈ J → r ≠ 1) :
    sgn (mixedCode e b J r) =
      (e.mul (twiceRoot (Fact.out : a.Prime).ne_zero)).product b (modulus J) *
       if a ∈ J then diagonal e r else 1 := by
  rw [mixedCode,sgn_add,sgn_sum,Point.product_all _ _ h]
  congr 1
  · exact prod_congr rfl fun q hq => of_square (Point.product_square _ _ (h q hq))
  · split
    · next ha =>
      apply of_square
      rw [diagonal,mul_mul_mul_comm,chi_sq (unit_red (hz ha).unit),
        chi_sq (sub_ne_zero.mpr (root_ne_one (hr ha))),one_mul]
    · exact sgn_zero

lemma code_sum (r : ZMod a) :
    mixedCode e b J r = ∑ q ∈ J,
      (constantTerm e b q + if a = q then variableTerm e r else 0) := by
  simp [mixedCode,sum_add_distrib]

#print axioms code_sign
#print axioms code_sum
end
end FourSelmer.Place
