import RZAffine

/-! The counts refer to primes in the tuple, including pivots.
The integer need not be prime or positive. -/
open Finset FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag.Window

def hits (m : List ℕ) (p : ℤ) : Finset ℕ :=
  m.toFinset.filter (fun q => jacobiSym p q = 1)

lemma sides {h n : ℕ} {Q : Finset ℕ} {m : List ℕ} (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (ν : Bool) (l k : ℤ) (p : ℕ) :
    side m.toFinset (first ν l k m) p = hits m p ∧
    side m.toFinset (second ν l k m) p = hits m (l*(p:ℤ)+k) := by
  have lemma' (q) (hq : q ∈ m.toFinset) :
      (first ν l k m q p ↔ jacobiSym (p:ℤ) q = 1) ∧
      (second ν l k m q p ↔ jacobiSym (l*(p:ℤ)+k) q = 1) := by
    have pp := (H.in_tuple hm _ hq).1
    let _ : Fact q.Prime := ⟨pp⟩
    have e : (((l*(p:ℤ)+k):ℤ):ZMod q) = l*(p:ZMod q)+k := by push_cast; rfl
    rw [first,second,panel,dite_eq_left pp]
    change (chi q p = 1 ↔ _) ∧ (chi q (l*(p:ZMod q)+k) = 1 ↔ _)
    rw [←e,←Int.cast_natCast,symbol_res,symbol_res]
    simp [symbol]
  exact ⟨filter_congr fun q hq => (lemma' q hq).1,filter_congr fun q hq => (lemma' q hq).2⟩

#print axioms sides
end FourSelmer.Diag.Window
