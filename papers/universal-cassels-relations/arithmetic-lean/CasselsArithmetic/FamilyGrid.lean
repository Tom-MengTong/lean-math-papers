module

public import CasselsArithmetic.TestGrid

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

set_option maxHeartbeats 950000 in
/-- For the normalized scalar coordinates of the paper, the right domain is
full and the remaining left condition is equivalent to finite support of
the entries for n by (n+1) probes. No bound on the primes is asserted. -/
theorem Good.support_reduction (h : Good r D) (c : Certified r o.d)
    (s : Aligned o L f D) (v : covered o r) (τ : Places) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2,
    ∃ ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
    ∃ l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ,
    let t := connecting ψ.dual (L := Loc) τ (rationalT r D)
    Function.Bijective ξ ∧
      (∀ x, ∃ u : ℚˣ, (u:ℚ) = scalar f 0 0 (embed L (x,0)) ∧ readSel ψ.dual τ ξ (l x) = value u) ∧
      Generates l t ∧ tateRight ψ τ d = ⊤ ∧
      (∃ a, TestRows ψ τ d l a) ∧
      ∀ a, TestRows ψ τ d l a →
        (Function.Surjective (forgetLeft ψ τ d) ↔ FiniteGrid ψ τ d l t a) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  refine (h.scalar_iso c s v τ).imp fun ψ hp => hp.imp fun d hd => ?_
  refine hd.elim fun _ he => he.imp fun ξ hx => ?_
  refine hx.2.2.2.2.imp fun l hl => ?_
  have j := hx.2.1
  have b := hl.1
  refine hl.2.elim fun e u => ?_
  let t := connecting ψ.dual (L := Loc) τ (rationalT r D)
  have g : Generates l t :=
    coordinate_generation l t (connecting_twice ψ.dual (L := Loc) τ h.only_two.2) e u
  have k : t ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range :=
    ⟨middle ψ (L := Loc) τ d (rationalT r D),middle_image ψ (L := Loc) τ d (rationalT r D)⟩
  refine ⟨j,b,g,h.tateRight_eq_top ψ d τ,?_,grid_iff ψ τ d l t g k⟩
  exact (rows_exist ψ τ d l).elim fun _ z => z.2.elim fun a ha => ⟨_,ha.2⟩

end
end CasselsRelations.Arith
