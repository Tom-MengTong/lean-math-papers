import ZZMatrix
import ZYTest
import ZTRow

/-! The arithmetic form itself passes every required test on an
aligned chart. Hence its pullback, and not just an auxiliary form,
has exactly the entries used by the replacement argument. -/
noncomputable section
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction CasselsRelations.Arith
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Split
open FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)}
    [(Pick.model ν l k p (twist m)).IsElliptic] {ρ : CasselsRelations.Arith.Places}
    (u : Absolute.Complete (Pick.model ν l k p (twist m)) ρ)
    (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
    (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m))
    (a : Aligned (width l k p) p (affineValue l k p) m d)
    (f : Atlas τ σ ν l k p m d)
include z old hp hm s a

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000

theorem actual_tests : TangentRow τ σ ν l k p m (onChart u f) := by
  obtain ⟨hd,hl,hr⟩ := s.shifts ν
  have A := conicsW z old hp hm a s ν
  have B := conicsY z old hp hm a s ν
  refine ⟨sameAxes u f a,⟨sameChart u f⟩,?_,?_,?_⟩
  · intro x y
    exact Bridge.first_test u hd hl hr (s.sum ν) z.pool hm (f.W x) (f.W y) (A x) (A y)
  · intro x y
    exact Bridge.second_test u hd hl hr (s.sum ν) z.pool hm (f.Y x) (f.Y y) (B x) (B y)
  intro i j
  let x := Pi.basisFun Bit (Fin d.a) i
  let y := Pi.basisFun Bit (Fin d.b) j
  exact Bridge.cross_test u hd hl hr (s.sum ν) z.pool hm (f.W x) (f.Y y) (A x) (B y)

include f
theorem actual_entries (R : LinkedRow l k p m) :
    Matches (ν:=ν) (l:=l) (k:=k) (p:=p) (d:=twist m) (ρ:=ρ) u τ σ :=
  matches_onChart u f z old hp hm s R (actual_tests u z old hp hm s a f)

theorem lifting_on_chart (R : LinkedRow l k p m)
    (C : Covered τ σ ν l k p (twist m)) :
    LiftTest τ σ ν l k p (twist m) := by
  let v := chosenPlaces
  exact of_entries s v C (actual_entries (actual s ν v) z old hp hm s a f R)

#print axioms actual_tests
#print axioms actual_entries
#print axioms lifting_on_chart
end FourSelmer.Split
