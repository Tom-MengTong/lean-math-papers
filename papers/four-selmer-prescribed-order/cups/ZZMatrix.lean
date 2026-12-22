import ZSForm
import ITEquiv

/-! Put the actual first pairing into the divisor chart. No prescribed
matrix entries are used. Relabelling the chart preserves its axes. -/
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
    (f : Atlas τ σ ν l k p m d)

def pulled : Form d.a d.b :=
  ⟨LinearMap.BilinForm.comp (asForm u τ σ).val f.map f.map,
    fun x => (asForm u τ σ).property (f.map x)⟩

def onChart : Frame (n+1) := ⟨d.a,d.b,d.left,d.right,pulled u f⟩

def sameChart : Atlas τ σ ν l k p m (onChart u f) := ⟨f.map,f.inj,f.named⟩

theorem sameAxes (a : Aligned (width l k p) p (affineValue l k p) m d) :
    Aligned (width l k p) p (affineValue l k p) m (onChart u f) := ⟨a.left,a.right⟩

theorem read_onChart (x y : Space d.a d.b) :
    (onChart u f).B.val x y = Split.first u (f.map x) (f.map y) := rfl

variable (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
    (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m)) (R : LinkedRow l k p m)
include z old hp hm s R

set_option maxHeartbeats 1500000
theorem matches_onChart (g : TangentRow τ σ ν l k p m (onChart u f)) :
    Matches (ν:=ν) (l:=l) (k:=k) (p:=p) (d:=twist m) (ρ:=ρ) u τ σ := by
  intro a b
  let e := Atlas.classes z.pool hm s g.layout (sameChart u f)
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  exact (Atlas.isometry z old hp hm s R g (sameChart u f) x y).symm

#print axioms read_onChart
#print axioms matches_onChart
end FourSelmer.Split
