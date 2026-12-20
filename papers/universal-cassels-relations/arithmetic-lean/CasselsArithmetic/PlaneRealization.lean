module

public import CasselsArithmetic.NaturalMatrix
public import CasselsArithmetic.SharedAlternating

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
variable {n : ℕ} {D : ℕ} {I : Type} [Fintype I] {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ} {r s : Row} {τ : Places} {A B : Alt n}

/-- The same marked lift realizes A on the Selmer group, on the
obstruction quotient, and by the ordinary four-torsion formula. -/
def Realizes (r : Row) (D : ℕ) (τ : Places) (L : Tail n I) (f : Site n I → ℕ)
    (A : Alt n) : Prop :=
  ∃ h : Good r D,
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2,
    ∃ ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
    ∃ l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ,
      let p := (obstruction ψ τ d).comp l
      let j := ψ.dual.selmerGroupToTorsion (L := Loc) τ
      Function.Bijective ξ ∧
      (∀ x, ∃ u : ℚˣ, (u:ℚ) = scalar f 0 0 (embed L (x,0)) ∧ readSel ψ.dual τ ξ (l x) = value u) ∧
      Function.Surjective p ∧
      tateMatrix ψ τ d (real_full h ψ d) l = A.val ∧
      (∀ x y, shaForm ψ τ d (real_full h ψ d) (p x) (p y) = A.val x y) ∧
      (∀ x y t, MS.FourValue (model (coeffA r D) (coeffB r D)) τ (j (l x)) (j (l y)) t ↔
        ZMod.toRatAddCircle 2 (A.val x y) = t)

theorem realize {H : AddSubgroup (Vec n)} (z : HasAlternating r D τ L f H) :
    ∃ A : Alt n, Realizes r D τ L f A ∧ ∀ x, A.val x = 0 ↔ x ∈ H := by
  obtain ⟨h,p⟩ := z
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,ξ,l,i,t,e,m,k⟩ := p
  exact ⟨⟨_,m⟩,⟨h,ψ,d,ξ,l,i,t,e,rfl,
    fun x y => (tateMatrix_sha ψ τ d (real_full h ψ d) l x y).symm,
    fun x y => h.entry_ordinary_iff ψ τ d l x y⟩,k⟩

set_option maxHeartbeats 1100000 in
theorem unique (a : Aligned o L f D) (c : Certified r o.d) (b : Certified s o.d)
    (v : covered o r) (w : covered o s)
    (p : Realizes r D τ L f A) (q : Realizes s D τ L f B) : A = B := by
  obtain ⟨h,p⟩ := p
  obtain ⟨k,q⟩ := q
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  let _ : (model (coeffA s D) (coeffB s D)).IsElliptic := k.elliptic.1
  let _ : (Xcurve s D).IsElliptic := k.elliptic.2
  obtain ⟨ψ,d,ξ,l,i,t,_,m,_⟩ := p
  obtain ⟨χ,e,η,l',j,u,_,m',_⟩ := q
  exact Subtype.ext (m.symm.trans ((matrix_eq h k a c b v w τ ψ χ d e ξ η i j l l' t u).trans m'))

end Plane
end
end CasselsRelations.Arith
