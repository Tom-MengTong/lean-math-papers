import CVFamily
import MSOn

/-! A coordinate chart and an alternating pairing on full 2-Selmer.
These witnesses are constructed for each retained row separately. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n p : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {τ : QFinPlaces} {σ : QRealPlace}

structure Coordinates (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (n p : ℕ) (m : List ℕ) where
  mark : Tier.marking (model ν l k p (twist m)) τ (fun _ : Unit => σ)
    (nW (n+1) l k p m) (nY (n+1) l k p m)
  pair : Direct (model ν l k p (twist m)) τ σ

namespace Coordinates
variable (f : Coordinates τ σ ν l k n p m)

def frame : Frame (n+1) :=
  lay (n+1) (width l k p) p (affineValue l k p) m (f.mark.restriction f.pair.B)

lemma aligned : Aligned (width l k p) p (affineValue l k p) m f.frame :=
  laid_out _

theorem record (s : RowSize l k p (twist m)) :
    f.frame.records (realRow (rational τ σ) ν l k p (twist m)) := by
  have he := s.nonsingular ν
  simp only [realRow,dite_eq_left he]
  exact Tier.FirstPair.read _ τ (fun _ : Unit => σ) f.pair (by norm_num) (by norm_num)
    f.mark (s.image ν)

abbrev basisClass (x : WVec n l k p m) (y : YVec n l k p m) :
    Two (model ν l k p (twist m)) τ σ :=
  f.mark.rep (0,(x,y))

theorem entries (x x' : WVec n l k p m) (y y' : YVec n l k p m) :
    f.frame.B.val (x,y) (x',y') = f.pair.B.val (f.basisClass x y) (f.basisClass x' y') :=
  f.mark.restrict_eval _ _ _

variable [(model ν l k p (twist m)).IsElliptic]
def Named : Prop :=
  ∀ x : Space f.frame.a f.frame.b,
    ProductClass (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
      m (supportsOf (width l k p) (affineValue l k p) m f.frame x) (f.mark.rep (0,x))

def Comparison : Prop :=
  SignedOn (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
    (W:=model ν l k p (twist m)) (τ:=τ) (σ:=σ) f.pair

#print axioms record
#print axioms entries
end Coordinates
end FourSelmer.Pick
