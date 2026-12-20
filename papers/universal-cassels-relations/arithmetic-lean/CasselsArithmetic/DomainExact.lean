module

public import CasselsArithmetic.DomainExistence
public import CasselsArithmetic.DomainEvaluation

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

open Statement LinearMap
variable {n : ℕ} {k : Vec n →ₗ[F] (J → F)} {A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2}

omit [Fintype I] in
theorem left_kernel (a : Left t s k A) :
    Function.Injective (inclusion t A) ∧ range (inclusion t A) = K t := by
  refine ⟨fun x y e => a.inj (congrArg (forget t) e),?_⟩
  apply Submodule.ext
  intro x
  rw [mem t s,a.full]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,rfl⟩
  rintro ⟨y,e⟩
  exact ⟨y,(forget t).injective e⟩

omit [Fintype I] in
/-- Simultaneous identifications of both kernels and the exact sequence
for every twist. The signed section is an isomorphism onto K and the
primary map takes its values in the right kernel of the same matrix. -/
theorem exact_sequence :
    ∃ (n : ℕ) (k c : Vec n →ₗ[F] (J → F)) (A : Vec n →+ S),
      Function.Injective k ∧ Function.Injective c ∧
      LinearMap.range k = ker (readMatrix q l D).transpose.mulVecLin ∧
      LinearMap.range c = ker (readMatrix q l D).mulVecLin ∧
      OnK (q := q) t k.toAddMonoidHom A ∧ Function.Injective (inclusion t A) ∧
      range (inclusion t A) = K t ∧ range (primary t s) ≤ range c := by
  obtain ⟨n,k,c,A,ik,ic,lk,lc,w⟩ := complete t s
  have j := left_kernel t s w
  refine ⟨n,k,c,A,ik,ic,?_,?_,w.signs,j.1,j.2,?_⟩
  · apply Submodule.ext
    intro z
    rw [mem_ker,mem_range,← lk,s.sp.source_passes,← col_zeros]
    exact ⟨fun h => funext h,fun h => congrFun h⟩
  · apply Submodule.ext
    intro z
    rw [mem_ker,mem_range,← lc,s.sp.target_passes,← row_zeros]
    exact ⟨fun h => funext h,fun h => congrFun h⟩
  rintro _ ⟨x,rfl⟩
  exact (lc _).mp (alpha_hits t s (forget t x))

end Domain
end
end CasselsRelations.Arith
