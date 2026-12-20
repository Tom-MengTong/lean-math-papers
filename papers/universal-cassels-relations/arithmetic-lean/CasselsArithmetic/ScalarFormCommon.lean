module

public import CasselsArithmetic.ScalarFormRadical

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarForm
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

open Statement Domain
variable {n : ℕ} (p : Vec n →ₗ[F] (J → F))

omit [Fintype I] in
theorem carries (L : Alt n) (i : I) :
    let _ : (X).IsElliptic := (G).elliptic.2
    let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
    Realizes (b t.ref) D τ q p L → Realizes (b i) D τ q p L := by
  let _ : (X).IsElliptic := (G).elliptic.2
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  dsimp only
  intro f x y
  obtain ⟨u,z,e,w,C,h,r⟩ := f x y
  exact ⟨u,z,e,w,C,transport (G) (t.cert t.ref) t.adm (t.cv t.ref)
    (t.good i) (t.cert i) (t.cv i) h,r⟩

/-- A common model in the two-torsion plane, with Kummer local conditions. -/
def Common (L : Alt n) : Prop :=
  ∀ i, let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
       Realizes (b i) D τ q p L

omit [Fintype I] in
theorem common (ip : Function.Injective p)
    (hp : ∀ w, passes D q w 0 0 ↔ ∃ x, p x = w) :
    ∃ L : Alt n, Common (q := q) t p L ∧
      ∀ x, L.val x = 0 ↔ p x ∈ LinearMap.range (primary t s) := by
  obtain ⟨L,m,k⟩ := radical t s p ip hp
  exact ⟨L,fun i => carries (q := q) t p L i m,k⟩

end ScalarForm
end
end CasselsRelations.Arith
