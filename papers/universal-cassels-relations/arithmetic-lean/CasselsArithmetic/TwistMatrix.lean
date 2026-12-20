module

public import CasselsArithmetic.TwistVariation
public import CasselsArithmetic.SharedPairing

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {r : Row} {D B : ℕ} {f : Site n I → ℕ} {S : Finset ℕ} {τ : Places} {A A' : Alt n}

set_option maxHeartbeats 1900000 in
/-- Compare any realizations in the same split coordinates, even when
the two realizations were chosen independently. -/
theorem matrix (c : Certified r o.d) (v : covered o r)
    (a : Aligned o L f D) (b : Aligned o L f B) (t : Update D B S)
    (p : Plane.Realizes r D τ L f A) (q : Plane.Realizes r B τ L f A') (x y : Vec n) :
    A.val x y + change S (scalar f 0 0 (embed L (x,0)))
      (scalar f 0 0 (embed L (y,0))) = A'.val x y := by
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
  exact variation h k c v a b t (scalar_units a t _) (scalar_units a t _)
    τ ψ χ d e ξ η i j (l x) (l y) (l' x) (l' y) (reads x) (reads y) (same x) (same y)

end Twist
end
end CasselsRelations.Arith
