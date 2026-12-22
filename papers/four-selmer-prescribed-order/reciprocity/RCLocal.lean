import RCDelta
import RCEqual

/-! Pointwise reciprocity. The common rational entry is allowed to
switch sign, since -1 pairs trivially with every permitted target. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace
open scoped Classical
noncomputable section
namespace FourSelmer.Place.Recip
variable {h n p A B : ℕ} {Q I J : Finset ℕ} {m : List ℕ}

lemma switch (a : Point A) (c : Point B) :
    delta c a = delta a c ∨ delta c a = -1*delta a c := by
  by_cases e : a.x = c.x
  · left; simp [delta,e]
  · right
    rw [delta,delta,ite_eq_right e,ite_eq_right (Ne.symm e)]
    ring

lemma swap (a : Point A) (c : Point B) (hi : Allowed I) (p : ℕ) :
    factor (delta c a) (modulus I) p = factor (delta a c) (modulus I) p := by
  rcases switch a c with he|he
  · rw [he]
  rw [he,mul,hi.minus,one_mul]

lemma when_split (hs : SplitAt A p) (b : Choices) (a : Point A)
    (c : Point B) (he : a.N = c.N) (hb : B ≠ 0) :
    a.symbol b B p = factor (delta a c) B p := by
  let : Fact p.Prime := ⟨hs.1⟩
  rw [Point.symbol,dite_eq_left hs,prime]
  exact rationalize a c he hb (root_field b hs)

lemma invisible (hs : SplitAt A p) {x : ℚ} (hx : x ≠ 0) :
    factor x A p = 1 := by
  let : Fact p.Prime := ⟨hs.1⟩
  rw [prime]
  have hr := root_field choices hs
  exact H_square_right (by exact_mod_cast hx) (Nat.cast_ne_zero.mpr
    (show A ≠ 0 from fun e => hs.2.2.1 (by simp [e]))) ⟨_,by rw [←sq,hr]⟩

theorem place (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hi : I ⊆ m.toFinset) (hj : J ⊆ m.toFinset)
    (a : Point (modulus I)) (c : Point (modulus J)) (he : a.N = c.N)
    (b d : Choices) (p : ℕ) :
    a.symbol b (modulus J) p * c.symbol d (modulus I) p =
      factor (delta a c) (modulus J) p * factor (delta a c) (modulus I) p := by
  have ha := allowed H hm hi
  have hc := allowed H hm hj
  by_cases hA : SplitAt (modulus I) p
  · rw [when_split hA b a c he hc.nz]
    by_cases hB : SplitAt (modulus J) p
    · rw [when_split hB d c a he.symm ha.nz,swap a c ha]
    rw [Point.symbol,dite_eq_right hB,invisible hA (nonzero a c)]
  by_cases hB : SplitAt (modulus J) p
  · rw [when_split hB d c a he.symm ha.nz,swap a c ha,Point.symbol,dite_eq_right hA,
      invisible hB (nonzero a c)]
  rw [Point.symbol,Point.symbol,dite_eq_right hA,dite_eq_right hB,
    cancel H hm hi hj (nonzero a c) hA hB,one_mul]

#print axioms place
end FourSelmer.Place.Recip
