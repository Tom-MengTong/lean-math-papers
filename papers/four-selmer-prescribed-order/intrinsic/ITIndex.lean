import ITEquiv
import ITCode

/-! Two statistics of actual classes and their geometric readings, as
functions of (p,D). On the retained locus they are the dimensions in
any admissible matrix presentation. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

def dimensions (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p D : ℕ) : ℕ × ℕ :=
  if _ : (model ν l k p D).IsElliptic then
    (Nat.log 2 (Nat.card (markedSet τ σ ν l k p D)),Nat.log 2 (Nat.card (nullSet τ σ ν l k p D)))
  else (0,0)

variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)} {D : Data (n+1)}
  (z : Scope P Q l k h) (old : Place.Old Q l k)
include z old

theorem TangentRow.readout [(model ν l k p (twist m)).IsElliptic]
    (hp : p ∈ P) (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m))
    (e : LinkedRow l k p m) (g : TangentRow τ σ ν l k p m d) :
    dimensions τ σ ν l k p (twist m) =
      (d.a+d.b,Module.finrank F (LinearMap.ker d.B.val)) := by
  obtain ⟨ha,hb⟩ := TangentRow.count z old hp hm s e g
  rw [dimensions,dite_eq_left (s.nonsingular ν),ha,hb,order_radical,
    Nat.log_pow (by decide : 1 < 2),Nat.log_pow (by decide : 1 < 2)]

theorem TangentData.readout
    (s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (r : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m)
    (g : TangentData τ σ ν l k P Q h D) :
    ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, Retained p (affineValue l k p) h m →
      (D m p).records (indexCode (dimensions τ σ ν l k p (twist m))) := by
  intro m hm p hp h
  obtain ⟨_,b⟩ := g _ _ ⟨hm,hp,h⟩
  rw [Frame.records,indexCode_r,indexCode_j,
    TangentRow.readout z old hp hm (s m hm p hp) (r m hm p hp) b]
  exact ⟨rfl,(order_radical _).symm⟩

#print axioms TangentRow.readout
#print axioms TangentData.readout
end FourSelmer.Pick
