import ULScale
import LCLabels

/-! The hypotheses on coefficient primes and the completed labels
supply the local norm comparisons in either orientation. -/
open Finset FourSelmer.Chart FourSelmer.NormGrid FourSelmer.Replace FourSelmer.Place
open FourSelmer.Place.Constancy FourSelmer.Family.Residue
noncomputable section
namespace FourSelmer.Pick
variable {n h p : ℕ} {Q I J : Finset ℕ} {m : List ℕ} {l k : ℤ}

theorem Links.balance (D : Links I J l k p m) (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hpos : 0 < l*p+k) (ν : Bool) :
    Balanced I (Urow ν l p m + Vrow ν l k p m) (Urow ν l p m) ∧
    Balanced J (Urow ν l p m + Vrow ν l k p m) (Vrow ν l k p m) := by
  have ee : (affineValue l k p:ℚ) = l*(p:ℚ)+k := by
    exact_mod_cast (show (affineValue l k p:ℤ) = l*p+k from Int.toNat_of_nonneg hpos.le)
  have iw := D.iw.trans (from_tuple hm)
  have iy := D.iy.trans (from_tuple hm)
  unfold Urow Vrow
  rw [←mul_add,S_shift ν hpos]
  cases ν
  · have hw := balanced H hm D.iw (D.wk.neg H iw) D.w
    have hy := balanced H hm D.iy (D.yk.neg H iy) (D.y.neg H iy)
    simpa [baseS,unitSign,leftShift,rightShift,ee] using And.intro hw hy
  · have hw := balanced H hm D.iw D.wk (D.w.neg H iw)
    have hy := balanced H hm D.iy D.yk D.y
    simpa [baseS,unitSign,leftShift,rightShift,ee] using And.intro hw hy

def LinkedRow (l k : ℤ) (p : ℕ) (m : List ℕ) : Prop :=
  ∀ S, admissibleSets p (affineValue l k p) m S →
    Links (primes m S.1) (primes m S.2) l k p m

variable {d : Frame (n+1)}
theorem LinkedRow.axis (D : LinkedRow l k p m) (H : Pool8 h Q) (hm : m ∈ tuples (n+1) Q)
    (s : RowSize l k p (twist m)) (a : Aligned (width l k p) p (affineValue l k p) m d)
    (ν : Bool) (x : Bits (Fin d.a)) (y : Bits (Fin d.b)) :
    Balanced (wSupport (width l k p) (affineValue l k p) m d.left x)
      (Urow ν l p m + Vrow ν l k p m) (Urow ν l p m) ∧
    Balanced (ySupport (width l k p) (affineValue l k p) m d.right y)
      (Urow ν l p m + Vrow ν l k p m) (Vrow ν l k p m) :=
  (D _ (a.sets_ok s.free rfl (x,y))).balance H hm s.pos ν

#print axioms LinkedRow.axis
end FourSelmer.Pick
