module

public import CasselsArithmetic.DefectSize

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open QuotientAddGroup
theorem onto_marks {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : B →+ C) (s : Function.Surjective p) (l : A →+ B)
    (t : B) (ht : t+t = 0) (z : p t = 0)
    (e : A ≃+ B ⧸ pairSub t ht) (he : ∀ x, e x = (l x : B ⧸ pairSub t ht)) :
    Function.Surjective (p.comp l) := by
  intro y
  obtain ⟨b,rfl⟩ := s y
  obtain ⟨x,h⟩ := e.surjective ↑b
  have a : mk' (pairSub t ht) (l x-b) = 0 := by
    rw [map_sub,mk'_apply,← he,h,mk'_apply,sub_self]
  rw [mk'_apply,eq_zero_iff] at a
  refine ⟨x,sub_eq_zero.mp ?_⟩
  rw [AddMonoidHom.comp_apply,← map_sub]
  rcases (show l x-b = 0 ∨ l x-b = t from a) with h|h
  · rw [h,map_zero]
  · rw [h,z]

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

def admitsLift (L : Tail n I) (f : Site n I → ℕ) (H : AddSubgroup (ScalarH ℚ)) (x : Vec n) : Prop :=
  ∃ u : ℚˣ, (u:ℚ) = scalar f 0 0 (embed L (x,0)) ∧ value u ∈ H

set_option maxHeartbeats 650000 in
/-- An arithmetic presentation of the Sha obstruction in the paper's
normalized coordinates. Liftability can be read on any compatible row. -/
theorem Good.defect_presentation (h : Good r D) (c : Certified r o.d)
    (a : Aligned o L f D) (v : covered o r) (τ : Places) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2, ∃ p : Vec n →+ ShaDefect ψ τ d,
      Nat.card (Ordinary (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 2 rfl) *
        Nat.card (ShaDefect ψ τ d) = 2^(2*n) ∧
      Function.Surjective p ∧ ∀ x, p x = 0 ↔ admitsLift L f (liftSpace r D τ) x := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,_,ξ,_,j,_,⟨_,_,u,_⟩,l,t,e,g⟩ := h.scalar_iso c a v τ
  refine ⟨ψ,d,(obstruction ψ τ d).comp l,?_,?_,?_⟩
  · have sz := sha_size ψ τ d h.only_two.2 h.only_two.1
    rw [← card_ordinary_two (W := Xcurve r D) (T := rationalT r D) τ h.only_two.2 d,two_mul,pow_add]
    exact sz.trans (congrArg₂ (· * ·) ((Nat.card_congr u.toEquiv).symm.trans (card_vec n))
      ((Nat.card_congr e.toEquiv).symm.trans (card_vec n)))
  · have z : obstruction ψ τ d (connecting ψ.dual (L := Loc) τ (rationalT r D)) = 0 :=
      (obstruction_exact ψ τ d _).mpr ⟨middle ψ (L := Loc) τ d (rationalT r D),
        middle_image ψ (L := Loc) τ d (rationalT r D)⟩
    exact onto_marks (A := Vec n) (B := ψ.dual.selmerGroup (L := Loc) τ) (C := ShaDefect ψ τ d)
      (obstruction ψ τ d) (obstruction_onto ψ τ d) l _
      (connecting_twice ψ.dual (L := Loc) τ h.only_two.2) z e g
  · intro x
    obtain ⟨u,hu,fv⟩ := t x
    rw [AddMonoidHom.comp_apply,obstruction_test h ψ τ d ξ j,fv]
    constructor
    · exact fun a => ⟨u,hu,a⟩
    · rintro ⟨z,hz,hv⟩
      rwa [show u = z from Units.ext (hu.trans hz.symm)]

end
end CasselsRelations.Arith
