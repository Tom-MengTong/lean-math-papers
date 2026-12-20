module

public import CasselsArithmetic.DomainKernel
public import CasselsArithmetic.StatementReference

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
variable (t' : Data o b D g τ)

omit [Fintype I] in
/-- Changing the reference curve preserves every primary coordinate. -/
theorem unchanged (x : V t) :
    primary t' s (change t t' x) = primary t s x := by
  let _ : (X).IsElliptic := (G).elliptic.2
  let _ : (Xcurve (b t'.ref) D).IsElliptic := (t'.good t'.ref).elliptic.2
  obtain ⟨a,r,⟨z,h,p⟩,k⟩ := alpha_spec t s (forget t x)
  have u : forget t' (change t t' x) = Atlas.project t' (move t t'.ref a) := by
    have m := (forget t).symm_apply_eq.mpr r
    exact (congrArg (fun y => forget t' (change t t' y)) m.symm).trans rfl
  change alpha t' s (forget t' (change t t' x)) = alpha t s (forget t x)
  rw [u]
  refine label_eq t' s _ _ ⟨⟨z,h,?_⟩,k⟩
  exact (common_test (t.good t.ref) (t.good t'.ref) t.root a.val).trans p

omit [Fintype I] in
theorem invariant (x : V t) : change t t' x ∈ K t' ↔ x ∈ K t := by
  obtain ⟨l,s⟩ := Flexible.indexing t.adm
  rw [equals t' s,equals t s,LinearMap.mem_ker,LinearMap.mem_ker,unchanged]

end Domain
end
end CasselsRelations.Arith
