module

public import CasselsArithmetic.DomainExact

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

open Statement
def ZeroKK (u : U) : Prop :=
  ∀ x ∈ K t, ∀ y ∈ K t, Φ t u x y = 0

def ZeroKV (u : U) : Prop :=
  ∀ x ∈ K t, ∀ y, Φ t u x y = 0

theorem vanishKK {u : U} (e : u ∈ (F₀).J) : ZeroKK t u := by
  obtain ⟨l,s⟩ := Flexible.indexing t.adm
  obtain ⟨_,k,_,A,_,_,_,_,h,_,f,_⟩ := exact_sequence t s
  intro x hx y hy
  rw [← f] at hx hy
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  rw [left t s A k h u e.1]
  have z : Trace.levels o b Trace.M u = 0 := e.2
  simp [z]

theorem vanishKV {u : U} (e : u ∈ (F₀).J₀) : ZeroKV t u := by
  obtain ⟨l,s⟩ := Flexible.indexing t.adm
  obtain ⟨_,k,_,A,_,_,_,_,h,_,f,_⟩ := exact_sequence t s
  intro x hx y
  rw [← f] at hx
  obtain ⟨x,rfl⟩ := hx
  rw [mixed t s A k h u e.1]
  have z : Trace.levels o b Trace.orient u = 0 := e.2
  simp [z]

end Domain
end
end CasselsRelations.Arith
