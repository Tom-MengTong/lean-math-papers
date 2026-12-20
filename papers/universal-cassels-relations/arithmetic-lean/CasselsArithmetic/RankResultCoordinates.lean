module

public import CasselsArithmetic.StatementBasis
public import CasselsArithmetic.DomainKernel
public import CasselsArithmetic.StatementDegree

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace RankResult
open Module LinearMap Classical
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

variable {n r : ℕ} {f : (Vec n × Vec r) ≃ₗ[F] V t}

omit [Fintype I] in
theorem first_factor (w : Fits t f) :
    range (f.toLinearMap.comp (inl F (Vec n) (Vec r))) = K t := by
  obtain ⟨A,B,h,e⟩ := w
  obtain ⟨_,_,_,a,_,_,_,_,_,v,_⟩ := Coordinate.adapted t A B h
  have first (x : Vec n) : forget t (f (x,0)) = ((Atlas.project t).comp A) x := by
    rw [e,map_zero,add_zero]
    rfl
  apply Submodule.ext
  intro u
  rw [Domain.mem t a,v]
  change (∃ x : Vec n, f (x,0) = u) ↔ _
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(first x).symm⟩
  rintro ⟨x,q⟩
  exact ⟨x,(forget t).injective ((first x).trans q)⟩

theorem sizes (w : Fits t f) : finrank F (K t) = n ∧ finrank F (V t ⧸ K t) = r := by
  have a : finrank F (K t) = n := by
    rw [← first_factor t w,finrank_range_of_inj
      (f := f.toLinearMap.comp (inl F (Vec n) (Vec r))) (f.injective.comp inl_injective)]
    simp [Vec]
  have e := f.finrank_eq
  rw [finrank_prod] at e
  simp only [Vec,finrank_pi,Fintype.card_fin] at e
  have u := (K t).finrank_quotient_add_finrank
  exact ⟨a,by omega⟩

end RankResult
end
end CasselsRelations.Arith
