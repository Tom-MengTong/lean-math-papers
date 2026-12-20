module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Convert
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section

namespace Quartic
variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {E : WeierstrassCurve F}
  (a : E.a₁ = 0) (b : E.a₃ = 0)
local notation "Pt" => E.toAffine.Point
local notation "NS" => E.toAffine.Nonsingular
set_option maxHeartbeats 1500000

/-- A section of 4[O], with the value at O read in the leading trivialization. -/
def shape (E : WeierstrassCurve F) (u r s t d : F) : E.toAffine.Point → F
  | .zero => d
  | .some x y _ => r + s*(x-u) + t*y + d*(x-u)^2

def Form (E : WeierstrassCurve F) (f : E.toAffine.Point → F) : Prop :=
  ∃ (r s t : F), ∀ (x y : F) (h : E.toAffine.Nonsingular x y),
    f (.some x y h) = r + s*x + t*y + f 0*x^2

def Preserves (u : Pt) (w : Pt → F) : Prop :=
  ∀ f, Form E f → Form E (fun p => w p * f (u+p))

omit [CharZero F] [DecidableEq F] in
theorem of_shape (u r s t d : F) : Form E (shape E u r s t d) := by
  refine ⟨r-s*u+d*u^2,s-2*d*u,t,?_⟩
  intro x y h
  change _ = _ + _ + _ + d*x^2
  rw [shape]
  ring

omit [CharZero F] [DecidableEq F] in
theorem at_center (u : F) {f : Pt → F} (hf : Form E f) :
    ∃ r s t d : F, f = shape E u r s t d := by
  obtain ⟨r,s,t,h⟩ := hf
  refine ⟨r+s*u+f 0*u^2,s+2*f 0*u,t,f 0,?_⟩
  funext p
  cases p with
  | zero => rfl
  | some x y k => rw [h,shape]; ring

omit [CharZero F] in
theorem combine {x y : Pt} {w v : Pt → F}
    (hx : Preserves x w) (hy : Preserves y v) :
    Preserves (x+y) (fun p => w p * v (x+p)) := by
  intro f hf
  convert hx _ (hy _ hf) using 1
  funext p
  dsimp
  rw [mul_assoc,add_comm x y,add_assoc]

omit [CharZero F] in
theorem identity : Preserves (0 : Pt) (fun _ => 1) := by
  intro f hf
  simpa only [one_mul,zero_add] using hf

end Quartic
end
end CasselsRelations.Arith
