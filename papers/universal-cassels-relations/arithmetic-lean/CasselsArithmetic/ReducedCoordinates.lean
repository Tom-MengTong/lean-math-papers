module

public import CasselsArithmetic.PureEmbed

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

/-- Each coordinate space embeds additively in the corresponding
isogeny Selmer group modulo the marked class. The sequence in the middle
is the actual reduced sequence and its right hand term is the image. -/
theorem Good.reduced_coordinates (h : Good r D) (c : Certified r o.d)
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
      PureFamily (V := Xcurve r D) ψ τ h.only_two.1 η
        (fun k : Vec n => embed L (0,k)) (fun k => dot (eps ∘ f) (embed L (0,k))) f ∧
      PureFamily (V := model (coeffA r D) (coeffB r D))
        (a := -2*coeffA r D) (b := coeffT r D) ψ.dual τ h.only_two.2 ξ
        (fun v : Vec n => embed L (v,0)) (fun _ => 0) f := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,η,ξ,i,j,k,m,p,b⟩ := h.selmer_coordinates c s e τ
  obtain ⟨g,t⟩ := from_aligned s
  have la (x y : Vec n) : embed L (0,x+y) = embed L (0,x) + embed L (0,y) := by
    rw [← map_add];congr 1
  have ra (x y : Vec n) : embed L (x+y,0) = embed L (x,0) + embed L (y,0) := by
    rw [← map_add];congr 1
  refine ⟨ψ,d,η,ξ,i,j,p,?_,?_⟩
  · apply pure_family _ _ _ _ _ _ t i k la
    · intro x y
      simp [la,dot,mul_add,Finset.sum_add_distrib]
    · intro x u
      exact congrArg Prod.snd (embed_inj L (u.trans (map_zero (embed L)).symm))
    · intro x
      exact (b _ _).2.mpr ⟨rfl,x,rfl,fun y eq => congrArg Prod.snd (embed_inj L eq.symm)⟩
  · apply pure_family _ _ _ _ _ _ t j m ra
    · intros;simp
    · intro x u
      exact congrArg Prod.fst (embed_inj L (u.trans (map_zero (embed L)).symm))
    · intro x
      exact (b _ _).1.mpr ⟨rfl,x,rfl,fun y eq => congrArg Prod.fst (embed_inj L eq.symm)⟩

end
end CasselsRelations.Arith
