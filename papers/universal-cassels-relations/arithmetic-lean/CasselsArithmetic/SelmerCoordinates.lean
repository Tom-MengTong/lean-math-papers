module

public import CasselsArithmetic.Five

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

/-- Both isogeny Selmer tests for the normalized representatives, with the
same pair of dual isogenies as in the reduced sequence. No claim about
exhausting that sequence by the displayed representatives is used. -/
theorem Good.selmer_coordinates (h : Good r D) (c : Certified r o.d)
    (s : Aligned o L f D) (e : covered o r) (τ : Places) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2,
    ∃ η : (ofIsogeny ψ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
    ∃ ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
      Function.Bijective η ∧ Function.Bijective ξ ∧
      marksFive (V := Xcurve r D) ψ η ∧
      marksFive (V := model (coeffA r D) (coeffB r D))
        (a := -2*coeffA r D) (b := coeffT r D) ψ.dual ξ ∧
      PureSequence (W := Xcurve r D) (V := model (coeffA r D) (coeffB r D))
        (L := Loc) ψ τ d (T := rationalT r D) (U := torsionT (coeffA r D) (coeffB r D))
        h.only_two.2 h.only_two.1 ∧
      ∀ (w : Column n I) (a : F),
      (inSelmer (V := model (coeffA r D) (coeffB r D))
          (a := -2*coeffA r D) (b := coeffT r D) ψ.dual τ ξ (scalar f a 0 w) ↔
        a = 0 ∧ ∃! v : Vec n, w = embed L (v,0)) ∧
      (inSelmer (V := Xcurve r D) ψ τ η (scalar f a 0 w) ↔
        a = dot (eps ∘ f) w ∧ ∃! k : Vec n, w = embed L (0,k)) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,p⟩ := h.pure (L := Loc) τ
  change Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine at ψ
  obtain ⟨η,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.natCard_kerCoeff_eq_degree.trans d) (natCard_kummerCoeff (two_unit ℚ))
  have d' := ψ.degree_dual.trans d
  obtain ⟨ξ,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans d') (natCard_kummerCoeff (two_unit ℚ))
  refine ⟨ψ,d,η,ξ,i,j,?_,?_,p,fun w a => ?_⟩
  · exact isogeny_five (V := Xcurve r D) ψ d h.only_two.1 i (k := (r.W:ℚ)^2*D)
      (by unfold coeffB;ring)
  · exact isogeny_five (V := model (coeffA r D) (coeffB r D))
      (a := -2*coeffA r D) (b := coeffT r D) ψ.dual d' h.only_two.2 j
      (k := 4*(r.N.natAbs:ℚ)*D) (by unfold coeffT;ring)
  obtain ⟨x,y⟩ := everywhere_coordinates h c s e w a
  exact ⟨(inSelmer_iff (V := model (coeffA r D) (coeffB r D))
    (a := -2*coeffA r D) (b := coeffT r D) ψ.dual d' h.only_two.2 j τ _).trans x,
    (inSelmer_iff (V := Xcurve r D) ψ d h.only_two.1 i τ _).trans y⟩

end
end CasselsRelations.Arith
