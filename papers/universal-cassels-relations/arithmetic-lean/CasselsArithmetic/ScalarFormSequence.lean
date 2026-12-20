module

public import CasselsArithmetic.ScalarFormCommon
public import CasselsArithmetic.ScalarFormUnique
public import CasselsArithmetic.DomainExact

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

open Statement Domain LinearMap

omit [Fintype I] in
/-- The exact sequence and common isogeny pairing at an arbitrary
admissible twist, in bases of the two matrix kernels. -/
theorem sequence :
    ∃ (n : ℕ) (k p : Vec n →ₗ[F] (J → F)) (A : Vec n →+ S) (L : Alt n),
      Function.Injective k ∧ Function.Injective p ∧
      range k = ker (readMatrix q l D).transpose.mulVecLin ∧
      range p = ker (readMatrix q l D).mulVecLin ∧
      OnK (q := q) t k.toAddMonoidHom A ∧
      Function.Injective (inclusion t A) ∧ range (inclusion t A) = K t ∧
      (∀ L' : Alt n, Common (q:=q) t p L' ↔ L' = L) ∧
      range (primary t s) = (ker L.val).map p := by
  obtain ⟨n,k,p,A,ik,ip,hk,hp,y,z,w,e⟩ := exact_sequence t s
  have pass (v) : passes D q v 0 0 ↔ ∃ x, p x = v := by
    change passes D q v 0 0 ↔ v ∈ range p
    rw [hp,mem_ker,s.sp.target_passes,← row_zeros]
    exact ⟨fun h => funext h,fun h => congrFun h⟩
  obtain ⟨L,m,r⟩ := common t s p ip pass
  refine ⟨n,k,p,A,L,ik,ip,hk,hp,y,z,w,?_,?_⟩
  · let _ : (X).IsElliptic := (G).elliptic.2
    let _ : (Y).IsElliptic := (G).elliptic.1
    intro L'
    exact ⟨fun c => unique (G) (t.cert t.ref) t.adm (t.cv t.ref) s p ip pass
      (c t.ref) (m t.ref),fun h => h.symm ▸ m⟩
  apply Submodule.ext
  intro a
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := e h
    exact ⟨x,mem_ker.mpr ((r x).mpr h),rfl⟩
  rintro ⟨x,h,rfl⟩
  exact (r x).mp (mem_ker.mp h)

end ScalarForm
end
end CasselsRelations.Arith
