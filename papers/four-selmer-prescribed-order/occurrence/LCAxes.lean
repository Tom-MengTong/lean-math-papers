import LCLabels

/-! Build both axes of the prescribed descent for either orientation.
The lifting argument is uniform in the prime support. -/
open Finset FourSelmer.Place FourSelmer.NormGrid FourSelmer.Replace FourSelmer.Chart
open FourSelmer.Family.Residue
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {h n p : ℕ} {Q I J : Finset ℕ} {l k : ℤ} {m : List ℕ}

theorem axes (H : Pool8 h Q) (hm : m ∈ tuples n Q) (iw : I ⊆ m.toFinset)
    (iy : J ⊆ m.toFinset) {L R : ℤ} (hx : Linked I L) (hs : Linked I (L+R))
    (hy : Linked J (-R)) (ht : Linked J (-(L+R))) :
    let U := 2*(twist m:ℚ)*L
    let V := 2*(twist m:ℚ)*R
    (Family.Everywhere U V (modulus I) 1 (modulus I)) ∧
    (Family.Everywhere U V (modulus J) (modulus J) 1) := by
  let u := 2*(twist m:ℤ)*L
  let v := 2*(twist m:ℤ)*R
  have hi : 0 < (modulus I:ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero ((H.in_tuple hm).restrict iw).sqfree.ne_zero
  have hj : 0 < (modulus J:ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero ((H.in_tuple hm).restrict iy).sqfree.ne_zero
  have W := from_admits hi (linked_admits H hm iw (u:=u) (v:=v) rfl
    (by dsimp [u,v]; ring) hx hs)
  have Y := from_admits_rev hj (u:=u) (v:=v)
    (linked_admits H hm iy (by dsimp [v]; ring) (by dsimp [u,v]; ring) hy ht)
  simpa [u,v] using And.intro W Y

theorem Links.axes (D : Links I J l k p m) (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hpos : 0 < l*p+k) (ν : Bool) :
    let U := 2*(twist m:ℚ)*leftShift ν l p
    let V := 2*(twist m:ℚ)*rightShift ν l k p
    (Family.Everywhere U V (modulus I) 1 (modulus I)) ∧
    (Family.Everywhere U V (modulus J) (modulus J) 1) := by
  have ee : (affineValue l k p:ℚ) = l*(p:ℚ)+k := by
    exact_mod_cast (show (affineValue l k p:ℤ) = l*p+k from Int.toNat_of_nonneg hpos.le)
  have iw := D.iw.trans (from_tuple hm)
  have iy := D.iy.trans (from_tuple hm)
  cases ν
  · have s : l*(p:ℤ) + -(l*p+k) = -k := by ring
    have E := FourSelmer.Pick.axes H hm D.iw D.iy (R:=-(l*p+k)) D.w
      (by rw [s]; exact D.wk.neg H iw) (by simpa using D.y) (by simpa only [s,neg_neg] using D.yk)
    simpa [leftShift,rightShift,ee] using E
  · have s : -(l*(p:ℤ))+(l*p+k) = k := by ring
    have E := FourSelmer.Pick.axes H hm D.iw D.iy (R:=l*p+k) (D.w.neg H iw)
      (by rw [s]; exact D.wk) (D.y.neg H iy) (by rw [s]; exact D.yk.neg H iy)
    simpa [leftShift,rightShift,ee] using E

#print axioms Links.axes
end FourSelmer.Pick
