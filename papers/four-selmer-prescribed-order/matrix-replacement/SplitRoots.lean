import ByBranches

/-! One choice of branches for all rows, tuples and prime factors.
Reciprocity turns the column condition for the source into the other
set of roots in the norm equation. -/
open Finset Real FourSelmer.Replace FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {h A U p q : ℕ} {I : Finset ℕ}

/-- A coherent table of roots is indexed by the radicand and the place.
No row, target or auxiliary mask appears in the index. -/
structure Choices where
  atPrime : ∀ (_ q : ℕ), ZMod q
  sq : ∀ A q : ℕ, q.Prime → jacobiSym (A:ℤ) q = 1 → (atPrime A q)^2 = A

def choices : Choices where
  atPrime A q := if H : ∃ x : ZMod q, x^2 = A then H.choose else 0
  sq A q hp hs := by
    let _ : Fact q.Prime := ⟨hp⟩
    have ex : ∃ x : ZMod q, x^2 = A := by
      obtain ⟨x,hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one hs
      exact ⟨x,by simpa [pow_two] using hx.symm⟩
    rw [dite_eq_left ex]
    exact ex.choose_spec

lemma coprime_of_one (hp : q.Prime) (h : jacobiSym (A:ℤ) q = 1) :
    Nat.Coprime A q := by
  by_contra hc
  have hz : jacobiSym (A:ℤ) q = 0 := jacobiSym.eq_zero_iff.mpr
    ⟨hp.ne_zero,by simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast,Nat.Coprime] using hc⟩
  rw [hz] at h
  contradiction

lemma Choices.ne (b : Choices) (hp : q.Prime) (h : jacobiSym (A:ℤ) q = 1) :
    b.atPrime A q ≠ 0 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have h0 := ((ZMod.isUnit_iff_coprime A q).mpr (coprime_of_one hp h)).ne_zero
  intro hz
  rw [← b.sq A q hp h,hz] at h0
  simp at h0

lemma factors_eq (H : Pool h I) : (modulus I).primeFactors = I :=
  Nat.primeFactors_prod fun _ h => (H _ h).1

lemma not_square (H : Pool h I) (hn : I.Nonempty) :
    ¬ IsSquare (modulus I) := by
  intro hs
  exact not_le.mpr (H.big hn)
    (Nat.le_of_dvd Nat.one_pos (H.sqfree.dvd_of_isSquare_mul (y:=1) (by simpa)))

/-- The actual column condition, restricted to each factor of U. -/
structure Conditions (I : Finset ℕ) (U : ℕ) : Prop where
  onSource : ∀ q ∈ I, jacobiSym (U:ℤ) q = 1
  total : ∀ s ∈ U.primeFactors, ∑ q ∈ I, bit s q = 0

namespace Conditions
variable (c : Conditions I U)
include c

lemma cop (H : Pool h I) : (modulus I).Coprime U := by
  exact Nat.coprime_prod_left_iff.mpr fun q hq =>
    (coprime_of_one (H _ hq).1 (c.onSource q hq)).symm

lemma onOther (H : Pool h I) (ho : Odd U) (s : ℕ) (hs : s ∈ U.primeFactors) :
    jacobiSym (modulus I:ℤ) s = 1 := by
  have hd := Nat.dvd_of_mem_primeFactors hs
  have os := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_even_iff_odd.mpr ho (he.trans_dvd hd)
  have ht : (∑ q ∈ I, bit q s) = 0 := by
    rw [← c.total s hs]
    exact sum_congr rfl fun q hq => by
      rw [bit,bit,jacobiSym.quadratic_reciprocity_one_mod_four (H q hq).2.1 os]
  rw [sign_product (Nat.Coprime.of_dvd_right hd (c.cop H)), ht]
  rfl

def localData (H : Pool h I) (hn : I.Nonempty) (hu : Squarefree U) (ho : Odd U)
    (b : Choices) : Local (modulus I) U where
  freeA := H.sqfree
  freeU := hu
  oddA := H.odd
  oddU := ho
  cop := c.cop H
  ns := not_square H hn
  r := b.atPrime (modulus I)
  s := b.atPrime U
  hr s hs := b.sq _ _ (Nat.prime_of_mem_primeFactors hs) (c.onOther H ho s hs)
  hs q hq := by
    rw [factors_eq H] at hq
    exact b.sq _ _ (H q hq).1 (c.onSource q hq)

end Conditions

lemma left_conditions (hp : p.Prime) (hi : ∀ q ∈ I, jacobiSym (p:ℤ) q = 1) :
    Conditions I p := by
  refine ⟨hi,fun s hs => ?_⟩
  rw [hp.primeFactors,mem_singleton] at hs
  subst s
  exact sum_eq_zero fun q hq => by simp [bit,hi _ hq]

lemma right_conditions {t : ℕ} (f : Factors U t)
    (hi : ∀ q ∈ I, jacobiSym (U:ℤ) q = 1)
    (hc : ∑ q ∈ I, f.col q = 0) : Conditions I U := by
  refine ⟨hi,fun s hs => ?_⟩
  rw [← f.full] at hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  simpa [sum_apply,Factors.col] using congrFun hc i

#print axioms choices
#print axioms Conditions.localData
#print axioms left_conditions
#print axioms right_conditions
end
end FourSelmer.NormGrid
