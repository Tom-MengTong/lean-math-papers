module

public import CasselsArithmetic.AlignedRadical

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

set_option maxHeartbeats 800000 in
theorem Good.tate_equality (h : Good r D) (c : Certified r o.d)
    (a : Aligned o L f D) (v : covered o r) (τ : Places) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    let b := Nat.card (Ordinary (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 2 rfl)
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2, Finite (tateSum ψ τ d).range ∧
      b * Nat.card (tateSum ψ τ d).range = 2^(2*n) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  exact (h.tate_bound c a v τ).imp fun φ rφ => rφ.imp fun e k =>
    ⟨k.1,k.2.2.mpr (aligned_exact φ τ e h c a v)⟩

end
end CasselsRelations.Arith
