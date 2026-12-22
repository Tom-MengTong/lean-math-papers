import LCOne
import MixedPool

/-! The two directions of splitting used by a divisor axis.
The depth of a collision off the divisor support plays no role. -/
open Finset FourSelmer.Place FourSelmer.NormGrid FourSelmer.Replace
noncomputable section
namespace FourSelmer.Family.Residue
variable {h q p n : ℕ} {I Q : Finset ℕ} {l k x y : ℤ} {m : List ℕ}

/-- On I, the coefficient is a square. At each odd prime killing
the coefficient, the product of I is a square. -/
structure Linked (I : Finset ℕ) (x : ℤ) : Prop where
  at_source : ∀ q ∈ I, ∀ [Fact q.Prime], IsSquare (x:ℚ_[q])
  at_other : ∀ r : ℕ, ∀ [Fact r.Prime], r ≠ 2 → (x:ZMod r) = 0 → IsSquare (modulus I:ℚ_[r])

lemma Linked.mul (a : Linked I x) (b : Linked I y) : Linked I (x*y) := by
  constructor
  · intro q hq _
    rw [Int.cast_mul]
    exact (a.at_source q hq).mul (b.at_source q hq)
  · intro r _ hr e
    rw [Int.cast_mul] at e
    exact (mul_eq_zero.mp e).elim (a.at_other _ hr) (b.at_other _ hr)

lemma split_minus [Fact q.Prime] (h : q%8=1) : IsSquare (-1:ℚ_[q]) := by
  have he : q%4 = 1 := by omega
  have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one he)
  have hw : ¬(q:ℤ) ∣ -1 := by
    simp only [dvd_neg]
    exact_mod_cast (show ¬q ∣ 1 by simp [(Fact.out : q.Prime).ne_one])
  rw [←Int.cast_one,←Int.cast_neg, TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one
    (by omega) hw]
  rw [jacobiSym.legendreSym.to_jacobiSym q]
  rw [jacobiSym.at_neg_one ho,ZMod.χ₄_nat_one_mod_four he]

lemma Linked.neg (H : Pool8 h Q) (sub : I ⊆ Q) (a : Linked I x) : Linked I (-x) := by
  constructor
  · intro q hq _
    rw [Int.cast_neg,←neg_one_mul]
    exact (split_minus (H.eight _ (sub hq))).mul (a.at_source q hq)
  · intro r _ hr e
    exact a.at_other _ hr (by simpa using e)

lemma split_two (H : Pool8 h Q) (hq : q ∈ Q) [Fact q.Prime] : IsSquare (2:ℚ_[q]) := by
  have hm := H.eight q hq
  have he := H.two hq
  unfold jac symbol at he
  have h2 : jacobiSym (↑(2:ℕ)) q = 1 := by exact_mod_cast he
  simpa using square_of_one (by omega : q ≠ 2) h2

lemma scaled_square (H : Pool8 h Q) (hm : m ∈ tuples n Q) (hi : I ⊆ m.toFinset)
    [Fact q.Prime] (hq : q ∈ I) (hx : Linked I x) :
    IsSquare (-((2:ℚ_[q])*twist m*x)/modulus I) := by
  have hq' := from_tuple hm (hi hq)
  have hd : twist m = modulus (m.toFinset \ I) * modulus I := (prod_sdiff hi).symm
  have hn : (modulus I:ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr
    ((H.in_tuple hm).restrict hi).sqfree.ne_zero
  have ht := target_square_other H hm (hi hq) (sdiff_subset (s:=m.toFinset) (t:=I))
    (by simp [hq])
  have hu := (((split_minus (H.eight _ hq')).mul (split_two H hq')).mul ht).mul
    (hx.at_source _ hq)
  rw [hd,Nat.cast_mul,show -((2:ℚ_[q])*(↑(modulus (m.toFinset \ I))*↑(modulus I))*↑x) /
      ↑(modulus I) = -1*2*↑(modulus (m.toFinset \ I))*↑x by field_simp]
  exact hu

#print axioms scaled_square
end FourSelmer.Family.Residue
