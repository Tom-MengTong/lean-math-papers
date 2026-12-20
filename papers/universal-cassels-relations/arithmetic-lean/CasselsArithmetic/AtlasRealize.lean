module

public import CasselsArithmetic.AtlasFamily
public import CasselsArithmetic.AtlasAnchor
public import CasselsArithmetic.AtlasAligned

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Atlas
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable (c : ∀ i, Certified (b i) o.d)
  (w : ∀ i, covered o (b i)) (j : I) (hg : g^2 = 5)
  (τ : Places)
local notation "R" => Trace.rows o b j
local notation "F₀" => Trace.flag o b

variable (lifts : Lifts o b τ)
include c w hg lifts

theorem compare :
    Comparison o (Twist.paired o τ (Signed.realized (b j) τ)) R (display o b j g τ) := by
  intro n L f D G K al data r a inj rad
  let t := packet c w j hg τ lifts al.admissible
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  let _ : (model (coeffA (b t.ref) D) (coeffB (b t.ref) D)).IsElliptic :=
    (t.good t.ref).elliptic.1
  obtain ⟨z⟩ := chart_exists (t.good t.ref) data.2
  obtain ⟨y,e⟩ := z.section_exists (t.cert t.ref) (t.cv t.ref) al data.1 rad
  have covered' := basis t z (z.basis (t.cert t.ref) (t.cv t.ref) al data.1 inj rad e)
  refine ⟨table t (baseK z) (baseH z y), ?_,?_,?_,?_,?_⟩
  · exact ⟨t,rfl,baseK z,baseH z y,⟨covered',L,f,a,al,inj,on_left t z al,on_right t z al e,G,data.1,rad⟩,rfl⟩
  · exact (Blocks42.reference (t.cert t.ref) (t.cv t.ref) al data.2 _).mp (z.reads (anchor t z y))
  · exact on_top t z al y
  · exact on_cross t z al e
  · exact on_bottom t z al e

/-- All three simultaneous prescriptions on the ordinary Selmer
pairings, in one common basis, at infinitely many admissible twists. -/
theorem prescribe : Realization F₀ (actual o b j g τ) :=
  Signed.from_comparison R (c j) (w j) τ (compare c w j hg τ lifts)

end Atlas
end
end CasselsRelations.Arith
