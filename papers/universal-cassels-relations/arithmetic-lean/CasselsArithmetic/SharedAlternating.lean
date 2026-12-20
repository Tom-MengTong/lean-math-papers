module

public import CasselsArithmetic.AlternatingTate

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
open Primes CasselsRelations.Frame
variable {n : ℕ} {D : ℕ} {I : Type} [Fintype I] {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

/-- The marking is part of the conclusion. No change of coordinates on
the common vector space is allowed when comparing radicals. -/
def HasAlternating (r : Row) (D : ℕ) (τ : Places) (L : Tail n I) (f : Site n I → ℕ)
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
      C ∈ alternating n ∧ (∀ x, C x = 0 ↔ x ∈ H)

theorem HasRadical.toAlternating {r : Row} {τ : Places} {H : AddSubgroup (Vec n)}
    (test : HasRadical r D τ L f H) : HasAlternating r D τ L f H := by
  obtain ⟨h,p⟩ := test
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,ξ,l,j,b,s,_,k⟩ := p
  exact ⟨h,ψ,d,ξ,l,j,b,s,h.matrix_alternating ψ τ d l,k⟩

theorem shared_alternating (a : Aligned o L f D) (τ : Places) :
    ∃ H : AddSubgroup (Vec n), ∀ r : Row, Certified r o.d → covered o r →
      Shared r D τ H ∧ HasAlternating r D τ L f H := by
  obtain ⟨H,test⟩ := shared_radical a τ
  exact ⟨H,fun r c v => (test r c v).imp_right HasRadical.toAlternating⟩

theorem many_alternating (o : Old I) (L : Tail n I) :
    Set.Infinite {D | Admissible o D ∧
      ∃ f : Site n I → ℕ, Aligned o L f D ∧
      ∀ τ : Places, ∃ H : AddSubgroup (Vec n), ∀ r : Row, Certified r o.d → covered o r →
        Shared r D τ H ∧ HasAlternating r D τ L f H} := by
  apply (many_radicals o L).mono
  rintro D ⟨hD,f,a,_⟩
  exact ⟨hD,f,a,shared_alternating a⟩

end
end CasselsRelations.Arith
