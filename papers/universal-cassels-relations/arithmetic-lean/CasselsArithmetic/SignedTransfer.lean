module

public import CasselsArithmetic.SignedVariation
public import CasselsArithmetic.SignedLaws

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

/-- No assertion about pairings or global cohomology is required here. -/
def TransportAt (r : Row) (D B : ℕ) (S : Finset ℕ) (τ : Places) : Prop :=
  ∀ (h : Good r D) (k : Good r B),
    let _ : (E r D).IsElliptic := h.elliptic.1
    let _ : (E r B).IsElliptic := k.elliptic.1
    ∃ g : Closure, ∃ hg : g^2 = 5, Outside h k hg S τ

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {r : Row} {D B : ℕ} {f : Site n I → ℕ} {S : Finset ℕ} {τ : Places} {A A' : Alt n}

set_option maxHeartbeats 1900000 in
/-- Compare any realizations in the same split coordinates, even when
the two realizations were chosen independently. -/
theorem matrix_step (c : Certified r o.d) (v : covered o r)
    (a : Aligned o L f D) (t : Twist.Update D B S)
    (out : TransportAt r D B S τ)
    (p : realized r τ n L f D A) (q : realized r τ n L f B A') (x y : Vec n) :
    A.val x y + change S (sourceRep f L x)
      (sourceRep f L y) = A'.val x y := by
  obtain ⟨h,p⟩ := p
  obtain ⟨k,q⟩ := q
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  let _ : (model (coeffA r B) (coeffB r B)).IsElliptic := k.elliptic.1
  let _ : (Xcurve r B).IsElliptic := k.elliptic.2
  obtain ⟨ψ,d,ξ,l,i,reads,_,m,_⟩ := p
  obtain ⟨χ,e,η,l',j,u,_,m',_⟩ := q
  have same (z : Vec n) : readSel ψ.dual τ ξ (l z) = readSel χ.dual τ η (l' z) := by
    obtain ⟨w,pw,hw⟩ := reads z
    obtain ⟨w',pw',hw'⟩ := u z
    rw [hw,hw',show w = w' from Units.ext (pw.trans pw'.symm)]
  rw [← m,← m']
  obtain ⟨g,hg,u0⟩ := out h k
  exact variation h k c v a t (units a t x) (units a t y)
    τ ψ χ d e ξ η i j hg u0 (l x) (l y) (l' x) (l' y) (reads x) (reads y) (same x) (same y)


theorem from_transport (c : Certified r o.d) (v : covered o r) (τ : Places)
    (out : ∀ {n L q D}, Aligned (n := n) o L q D →
      ∀ S, Batch (o.M*D) 0 S → FixedPlaces (o.M*D) (∏ l ∈ S, l) →
        Aligned o L q (D * ∏ l ∈ S, l) → TransportAt r D (D * ∏ l ∈ S, l) S τ) :
    PairingLaws o (Twist.paired o τ (realized r τ)) := by
  apply laws c v
  intro n L q D K a p S t fix b K' u x y
  exact matrix_step c v a (Twist.update_at a t) (out a S t fix b) p u x y

end Signed
end
end CasselsRelations.Arith
