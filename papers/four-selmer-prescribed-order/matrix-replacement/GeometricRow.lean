import SignedCurve
import LocalProducts

/-! Evaluation of the actual Selmer marking in the supplied quotient
of the everywhere locally trivial group. The underlying formula is
independent of analytic weights. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p d : ℕ} {l k : ℤ} {ν : Bool} {V : Places}
  {m : List ℕ} {a : ReadingTable} {c : CrossTable}

abbrev nW (n : ℕ) (l k : ℤ) (p : ℕ) (m : List ℕ) :=
  wDim n (width l k p) p (affineValue l k p) m
abbrev nY (n : ℕ) (l k : ℤ) (p : ℕ) (m : List ℕ) :=
  yDim n (width l k p) (affineValue l k p) m

structure Marked (V : Places) (ν : Bool) (l k : ℤ)
    (n p : ℕ) (m : List ℕ) where
  target : Type
  [add : AddCommGroup target]
  mark : Tier.marking (model ν l k p (twist m)) V.fin (fun _ : Unit => V.inf)
    (nW n l k p m) (nY n l k p m)
  pairing : Character.PerfectQuotient
    (Tier.localSha (model ν l k p (twist m)) V.fin (fun _ : Unit => V.inf)) target

attribute [instance] Marked.add
namespace Marked
variable (f : Marked V ν l k n p m)

def frame : Frame n :=
  lay n (width l k p) p (affineValue l k p) m (f.mark.form f.pairing)

theorem eval (x y : Space (nW n l k p m) (nY n l k p m)) :
    f.frame.B.val x y = Character.bit (f.pairing.B
      (f.pairing.q (Tier.shaMap (model ν l k p (twist m)) V.fin (fun _ : Unit => V.inf)
        (f.mark.rep (0,x)))) (f.pairing.q (Tier.shaMap (model ν l k p (twist m)) V.fin
        (fun _ : Unit => V.inf) (f.mark.rep (0,y))))) := rfl

lemma aligned : Aligned (width l k p) p (affineValue l k p) m f.frame :=
  laid_out _


theorem record (s : RowSize l k p (twist m)) :
    f.frame.records (realRow V ν l k p (twist m)) := by
  have he := s.nonsingular ν
  simp only [realRow,dite_eq_left he]
  exact Tier.marked_row _ V.fin (fun _ : Unit => V.inf) (by norm_num) (by norm_num)
    f.mark f.pairing (s.image ν)

#print axioms eval
#print axioms record
end Marked
end FourSelmer.Pick
