module

public import CasselsArithmetic.Onto

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

/-- The normalized lists exhaust both reduced isogeny Selmer groups.
The middle sequence here ends at the actual image. -/
theorem Good.scalar_iso (h : Good r D) (c : Certified r o.d)
    (s : Aligned o L f D) (e : covered o r) (τ : Places) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2,
    ∃ η : (ofIsogeny ψ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
    ∃ ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
      Function.Bijective η ∧ Function.Bijective ξ ∧
      PureSequence (W := Xcurve r D) (V := model (coeffA r D) (coeffB r D))
        (L := Loc) ψ τ d (T := rationalT r D) (U := torsionT (coeffA r D) (coeffB r D))
        h.only_two.2 h.only_two.1 ∧
      FullFamily (V := Xcurve r D) ψ τ h.only_two.1 η
        (fun k : Vec n => embed L (0,k)) (fun k => dot (eps ∘ f) (embed L (0,k))) f ∧
      FullFamily (V := model (coeffA r D) (coeffB r D))
        (a := -2*coeffA r D) (b := coeffT r D) ψ.dual τ h.only_two.2 ξ
        (fun v : Vec n => embed L (v,0)) (fun _ => 0) f := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,η,ξ,i,j,p,u,v⟩ := h.reduced_coordinates c s e τ
  obtain ⟨m₁,m₂⟩ := all_supports h c s e
  refine ⟨ψ,d,η,ξ,i,j,p,?_,?_⟩
  · refine full_family _ _ _ _ _ _ d i ?_ m₁ u ?_
    · exact isogeny_five (V := Xcurve r D) ψ d h.only_two.1 i (k := (r.W:ℚ)^2*D)
        (by unfold coeffB;ring)
    intro A w test
    obtain ⟨sg,⟨k,wk,_⟩⟩ := (everywhere_coordinates h c s e w A).2.mp test
    exact ⟨k,wk.symm,by rw [← wk,sg]⟩
  · have d' := ψ.degree_dual.trans d
    refine full_family _ _ _ _ _ _ d' j ?_ m₂ v ?_
    · exact isogeny_five (V := model (coeffA r D) (coeffB r D))
        (a := -2*coeffA r D) (b := coeffT r D) ψ.dual d' h.only_two.2 j
        (k := 4*(r.N.natAbs:ℚ)*D) (by unfold coeffT;ring)
    intro A w test
    obtain ⟨sg,⟨x,wx,_⟩⟩ := (everywhere_coordinates h c s e w A).1.mp test
    exact ⟨x,wx.symm,sg.symm⟩

end
end CasselsRelations.Arith
