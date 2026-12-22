import RCSide
import AllTangents
import CVLabels

/-! All supports along a row have the same two norm arguments.
No pairing or class-group input is needed for this verification. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Place.Recip
noncomputable section
namespace FourSelmer.Pick
variable {n p h : ℕ} {l k : ℤ} {P Q : Finset ℕ} {m : List ℕ}
    {d : Frame (n+1)}

def Urow (ν : Bool) (l : ℤ) (p : ℕ) (m : List ℕ) := 2*(twist m:ℚ)*leftShift ν l p
def Vrow (ν : Bool) (l k : ℤ) (p : ℕ) (m : List ℕ) := 2*(twist m:ℚ)*rightShift ν l k p

variable (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
  (hm : m ∈ tuples (n+1) Q) (al : Aligned (width l k p) p (affineValue l k p) m d)
  (s : RowSize l k p (twist m)) (ν : Bool)

include z old hp hm al

theorem sourceW (x : Bits (Fin d.a)) :
    Source h m (wSupport (width l k p) (affineValue l k p) m d.left x) (baseS ν k)
      (baseP ν l) p := by
  have a := al.w_sub x
  have hs := supported_on (a.trans (filter_subset _ _))
  have hi := hs.trans (Place.from_tuple hm)
  refine ⟨hs,fun hn => ?_⟩
  have sg := sign_safe z.pool hi hn ν
  exact ⟨⟨hn,(z.pool.in_tuple hm).restrict hs,z.left hp (positive_on a)⟩,
    sg.mul (old.haveK _ hi hn),(sg.minus z.pool hi hn).mul (old.haveL _ hi hn)⟩

theorem sourceY (x : Bits (Fin d.b)) :
    Source h m (ySupport (width l k p) (affineValue l k p) m d.right x) (baseS ν k)
      (unitSign ν) (affineValue l k p) := by
  have a := al.y_sub x
  have hs := supported_on ((completed_ok a).1.trans (filter_subset _ _))
  have hi := hs.trans (Place.from_tuple hm)
  refine ⟨hs,fun hn => ?_⟩
  have sg := sign_safe z.pool hi hn ν
  exact ⟨⟨hn,(z.pool.in_tuple hm).restrict hs,z.right hp rfl (positive_on (completed_ok a).1)
    (bits_on (pairwise_distinct z.pool.basic hm) a)⟩,sg.mul (old.haveK _ hi hn),sg⟩

include s

theorem conicsW (x : Bits (Fin d.a)) :
    Both m (wSupport (width l k p) (affineValue l k p) m d.left x)
      (Urow ν l p m + Vrow ν l k p m) (Urow ν l p m) := by
  obtain ⟨hd,hl,_⟩ := s.shifts ν
  have hn := mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hd
  rw [Urow,Vrow,←mul_add,S_shift ν s.pos,L_shift]
  refine Source.both z.pool hm (sourceW z old hp hm al ν x) (Or.inl rfl) ?_ ?_
  · rw [← S_shift ν s.pos]; exact mul_ne_zero hn (s.sum ν)
  rw [← L_shift]; exact mul_ne_zero hn hl

theorem conicsY (x : Bits (Fin d.b)) :
    Both m (ySupport (width l k p) (affineValue l k p) m d.right x)
      (-(Urow ν l p m + Vrow ν l k p m)) (-(Vrow ν l k p m)) := by
  obtain ⟨hd,_,hr⟩ := s.shifts ν
  have hn := neg_ne_zero.mpr (mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hd)
  rw [Urow,Vrow,←mul_add,←neg_mul (2*(twist m:ℚ)),←neg_mul (2*(twist m:ℚ)),S_shift ν s.pos,R_shift]
  refine Source.both z.pool hm (sourceY z old hp hm al ν x) (Or.inr rfl) ?_ ?_
  · rw [← S_shift ν s.pos]; exact mul_ne_zero hn (s.sum ν)
  rw [← R_shift]; exact mul_ne_zero hn hr

theorem axesW :
    Axis m ((Urow ν l p m + Vrow ν l k p m)*Urow ν l p m)
      (wSupport (width l k p) (affineValue l k p) m d.left) := by
  have H := conicsW z old hp hm al s ν
  exact ⟨fun x => (H x).sub,fun x => (H x).has,fun x y =>
    (al.labels (pairwise_distinct z.pool.basic hm) (x,0) (y,0)).1⟩

theorem axesY :
    Axis m ((-(Urow ν l p m + Vrow ν l k p m))*(-Vrow ν l k p m))
      (ySupport (width l k p) (affineValue l k p) m d.right) := by
  have H := conicsY z old hp hm al s ν
  exact ⟨fun x => (H x).sub,fun x => (H x).has,fun x y =>
    (al.labels (pairwise_distinct z.pool.basic hm) (0,x) (0,y)).2⟩

#print axioms axesW
#print axioms axesY
end FourSelmer.Pick
