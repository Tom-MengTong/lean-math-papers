module

public import CasselsArithmetic.CoordinateUnique
public import CasselsArithmetic.FlexibleRead

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Coordinate
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 260000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 220000

open Atlas GlobalTag

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

open Flexible
variable (s : Split D q l)
local notation "G" => t.good t.ref

omit [Fintype I]
/-- Positive representatives of the primary squareclass of a pure
Selmer element. The support vector is independent of the lift. -/
def Represents (q : J → ℕ) (x : Pure t) (w : J → F) : Prop :=
  let _ : (X).IsElliptic := (G).elliptic.2
  ∃ y : S, Atlas.project t y = x ∧ labels D q (b t.ref) τ (y,w)

include s in
theorem exists_unique (x : Pure t) : ∃! w, Represents t q x w := by
  let _ : (X).IsElliptic := (G).elliptic.2
  obtain ⟨y,w,e,d⟩ := normalized t s x
  refine ⟨w,⟨y,e,d⟩,?_⟩
  rintro v ⟨z,h,u⟩
  exact unique G s z y v w (h.trans e.symm) u d

def alpha : Pure t →+ (J → F) := by
  let _ : (X).IsElliptic := (G).elliptic.2
  let f := fun x => (exists_unique t s x).exists.choose
  have hf (x) : Represents t q x (f x) := (exists_unique t s x).exists.choose_spec
  apply AddMonoidHom.mk' f
  intro x y
  refine ((exists_unique t s (x+y)).unique ?_ (hf (x+y))).symm
  obtain ⟨a,e,k⟩ := hf x
  obtain ⟨d,l,m⟩ := hf y
  exact ⟨a+d,by rw [map_add,e,l],labels_add s (a,f x) (d,f y) k m⟩

theorem alpha_spec (x : Pure t) : Represents t q x (alpha t s x) := by
  exact (exists_unique t s x).exists.choose_spec

theorem label_eq (x : S) (w : J → F) :
    let _ : (X).IsElliptic := (G).elliptic.2
    labels D q (b t.ref) τ (x,w) → alpha t s (Atlas.project t x) = w := by
  dsimp only
  exact fun p => (exists_unique t s _).unique (alpha_spec t s _) ⟨x,rfl,p⟩

theorem alpha_hits (x : Pure t) : passes D q (alpha t s x) 0 0 := by
  obtain ⟨_,_,e⟩ := alpha_spec t s x
  exact e.2

end Coordinate
end
end CasselsRelations.Arith
