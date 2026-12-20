module

public import CasselsArithmetic.DomainChart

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

open Isogeny.Hom (ofIsogeny)
variable {n : ℕ} (k : Vec n →ₗ[F] (J → F))

omit [Fintype I] in
/-- The same coordinates for the signed classes and the kernel of α. -/
theorem lift [(X).IsElliptic] [(Y).IsElliptic]
    (ψ : Isogeny (Y).toAffine (X).toAffine) (d : ψ.degree = 2)
    (η : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
    (i : Function.Bijective η)
    (f : FullFamily ψ.dual τ (G).only_two.1 η k (fun x => dot ε (k x)) q)
    (ok : ∀ x, passes D q (k x) (dot ε (k x)) 1) :
    ∃ A, Left t s k A := by
  obtain ⟨m,read,e,rep⟩ := f
  let d' := ψ.degree_dual.trans d
  let L := (toOrdinary (b := b t.ref) τ d').comp
    (ψ.dual.selmerGroupToTorsion (L := Loc) τ)
  let A := L.comp m
  have a : OnK (q := q) t k.toAddMonoidHom A := by
    refine ⟨fun x => ?_,ok⟩
    obtain ⟨u,p,w⟩ := read x
    change Secondary (toOrdinary τ d'
      (ψ.dual.selmerGroupToTorsion (L := Loc) τ (m x))).val _
    erw [toOrdinary_apply]
    exact signed (G) ψ d i _ p w
  have fact (y z : ψ.dual.selmerGroup (L := Loc) τ) :
      Atlas.project t (L y) = Atlas.project t (L z) ↔
      (y : Reduced ψ.dual τ (G).only_two.1) = z :=
    reduced_eq (G) ψ.dual d' y z
  refine ⟨A,a,fun x y j => e.injective ?_,fun z => ⟨fun v => ?_,?_⟩⟩
  · rw [rep,rep]
    exact (fact _ _).mp j
  · obtain ⟨x,hx,z₀⟩ := representative t s v
    obtain ⟨y,rfl⟩ := from_isogeny (G) ψ.dual d' x z₀
    obtain ⟨w,hw⟩ := e.surjective y
    rw [rep] at hw
    exact ⟨w,((fact _ _).mpr hw).trans hx⟩
  rintro ⟨x,rfl⟩
  exact vanishing t s (A x) (a.tag x).zero

end Domain
end
end CasselsRelations.Arith
