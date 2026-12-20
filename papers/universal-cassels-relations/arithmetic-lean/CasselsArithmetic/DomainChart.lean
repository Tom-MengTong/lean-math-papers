module

public import CasselsArithmetic.DomainReduction
public import CasselsArithmetic.DomainZero
public import CasselsArithmetic.AtlasThree

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Domain
open Primes CasselsRelations.Frame Blocks42 Atlas Coordinate GlobalTag
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable (t : Data o b D g τ) (s : Split D q l)
local notation "X" => Xcurve (b t.ref) D
local notation "Y" => model (coeffA (b t.ref) D) (coeffB (b t.ref) D)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b
local notation "G" => t.good t.ref
local notation "ε" => eps ∘ q

variable {n : ℕ} (k : Vec n →ₗ[F] (J → F))

/-- Presentation of the left kernel via signed ordinary Selmer representatives. -/
structure Left (A : Vec n →+ S) : Prop where
  signs : OnK (q := q) t k.toAddMonoidHom A
  inj : Function.Injective ((Atlas.project t).comp A)
  full : Function.Exact ((Atlas.project t).comp A) (alpha t s)

omit [Fintype I] in
theorem vanishing (z : S)
    (e : let _ : (X).IsElliptic := (G).elliptic.2
         tests (markedTest (b t.ref) D) z.val = 0) :
    alpha t s (Atlas.project t z) = 0 := by
  let _ : (X).IsElliptic := (G).elliptic.2
  refine label_eq t s z _ ?_
  refine ⟨⟨1,by simp [scalar,mag,sign],?_⟩,(s.sp.target_passes _).mpr fun _ => map_zero _⟩
  simpa [value] using e

omit [Fintype I] in
theorem representative {z : Pure t} (e : alpha t s z = 0) :
    let _ : (X).IsElliptic := (G).elliptic.2
    ∃ x : S, Atlas.project t x = z ∧ tests (markedTest (b t.ref) D) x.val = 0 := by
  let _ : (X).IsElliptic := (G).elliptic.2
  dsimp only
  have r := alpha_spec t s z
  rw [e] at r
  obtain ⟨x,d,⟨u,f,v⟩,_⟩ := r
  have j : u = 1 := Units.ext (by simpa [scalar,mag,sign] using f)
  exact ⟨x,d,by simpa [j,value] using v⟩

end Domain
end
end CasselsRelations.Arith
