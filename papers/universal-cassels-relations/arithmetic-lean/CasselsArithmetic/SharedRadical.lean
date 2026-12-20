module

public import CasselsArithmetic.AlignedRadical
public import CasselsArithmetic.SharedDefect

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)

variable {n : ℕ} {D : ℕ} {I : Type} [Fintype I] {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

/-- The marking is part of the conclusion. No change of coordinates on
the common vector space is allowed when comparing radicals. -/
def HasRadical (r : Row) (D : ℕ) (τ : Places) (L : Tail n I) (f : Site n I → ℕ)
    (H : AddSubgroup (Vec n)) : Prop :=
  ∃ h : Good r D,
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2,
    ∃ ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
    ∃ l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ,
      let C := tateMatrix ψ τ d (real_full h ψ d) l
      Function.Bijective ξ ∧
      (∀ x, ∃ u : ℚˣ, (u:ℚ) = scalar f 0 0 (embed L (x,0)) ∧ readSel ψ.dual τ ξ (l x) = value u) ∧
      Function.Surjective ((obstruction ψ τ d).comp l) ∧
      (∀ x y, C x y = C y x) ∧ (∀ x, C x = 0 ↔ x ∈ H)

set_option maxHeartbeats 1500000 in
theorem shared_radical (a : Aligned o L f D) (τ : Places) :
    ∃ H : AddSubgroup (Vec n), ∀ r : Row, Certified r o.d → covered o r →
      Shared r D τ H ∧ HasRadical r D τ L f H := by
  obtain ⟨H,test⟩ := shared_defect a τ
  refine ⟨H,fun r c v => ?_⟩
  have h := good_certified c a.admissible.1
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨u,m⟩ := test r c v
  obtain ⟨ψ,d,ξ,l,j,b,s,_,sym,_,k,_⟩ := h.marked_tate c a v τ
  exact ⟨u,h,ψ,d,ξ,l,j,b,s,sym,fun x =>
    (k.mp (aligned_exact ψ τ d h c a v) x).trans (m h x).symm⟩

theorem many_radicals (o : Old I) (L : Tail n I) :
    Set.Infinite {D | Admissible o D ∧
      ∃ f : Site n I → ℕ, Aligned o L f D ∧
      ∀ τ : Places, ∃ H : AddSubgroup (Vec n), ∀ r : Row, Certified r o.d → covered o r →
        Shared r D τ H ∧ HasRadical r D τ L f H} := by
  apply (unbounded_seeds o (request o L)).mono
  rintro D ⟨s,rfl,hD⟩
  exact ⟨hD,s.q,aligned s,shared_radical (aligned s)⟩

end
end CasselsRelations.Arith
