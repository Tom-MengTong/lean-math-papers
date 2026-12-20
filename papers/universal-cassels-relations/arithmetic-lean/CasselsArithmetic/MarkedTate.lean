module

public import CasselsArithmetic.TateMatrix
public import CasselsArithmetic.FamilyGrid

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

theorem onto_of_generates {A Q : Type} [AddCommGroup A] [AddCommGroup Q] {n : ℕ}
    (q : A →+ Q) (sq : Function.Surjective q) (l : Vec n →+ A)
    (t : A) (ht : q t = 0) (g : Generates l t) : Function.Surjective (q.comp l) := by
  let H := (q.comp l).range.comap q
  have k : H = ⊤ := g H (show q t ∈ (q.comp l).range by rw [ht];exact zero_mem _)
    (fun i => ⟨unitVec i,rfl⟩)
  intro y
  obtain ⟨x,rfl⟩ := sq y
  exact show x ∈ H by rw [k];trivial

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

set_option maxHeartbeats 1450000 in
/-- The actual marked coordinates, without an unspecified change of basis.
The two equivalences isolate the remaining diagonal and separation tests. -/
theorem Good.marked_tate (h : Good r D) (c : Certified r o.d)
    (al : Aligned o L f D) (v : covered o r) (τ : Places) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2,
    ∃ ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
    ∃ l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ,
      let p := (obstruction ψ τ d).comp l
      let C := tateMatrix ψ τ d (real_full h ψ d) l
      Function.Bijective ξ ∧
      (∀ x, ∃ u : ℚˣ, (u:ℚ) = scalar f 0 0 (embed L (x,0)) ∧ readSel ψ.dual τ ξ (l x) = value u) ∧
      Function.Surjective p ∧ (∀ x, p x = 0 ↔ admitsLift L f (liftSpace r D τ) x) ∧
      (∀ x y, C x y = C y x) ∧
      (∀ x, admitsLift L f (liftSpace r D τ) x → C x = 0) ∧
      (LeftExact ψ τ d ↔ ∀ x, C x = 0 ↔ admitsLift L f (liftSpace r D τ) x) ∧
      (∃ a, TestRows ψ τ d l a) ∧
      ∀ a, TestRows ψ τ d l a →
        (C ∈ alternating n ↔ ∀ i, ∑ᶠ p, tateTerms ψ τ d (a i) p (l (unitVec i)) = 0) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,ξ,l,j,b,g,_,rows,_⟩ := h.support_reduction c al v τ
  let t := connecting ψ.dual (L := Loc) τ (rationalT r D)
  have ht : obstruction ψ τ d t = 0 :=
    (obstruction_exact ψ τ d _).mpr ⟨middle ψ (L := Loc) τ d (rationalT r D),
      middle_image ψ (L := Loc) τ d (rationalT r D)⟩
  have onto := onto_of_generates (Q := ShaDefect ψ τ d)
    (obstruction ψ τ d) (obstruction_onto ψ τ d) l t ht g
  have k (x : Vec n) : obstruction ψ τ d (l x) = 0 ↔ admitsLift L f (liftSpace r D τ) x := by
    obtain ⟨u,hu,fv⟩ := b x
    rw [obstruction_test h ψ τ d ξ j,fv]
    constructor
    · exact fun a => ⟨u,hu,a⟩
    · rintro ⟨z,hz,hv⟩
      rwa [show u = z from Units.ext (hu.trans hz.symm)]
  let s := real_full h ψ d
  refine ⟨ψ,d,ξ,l,j,b,onto,k,tateMatrix_sym ψ τ d s l,?_,?_,rows,
    fun a e => (tateMatrix_tests ψ τ d s l a e).2.2⟩
  · intro x hx
    apply LinearMap.ext
    intro y
    exact DFunLike.congr_fun (fullTate_projected ψ τ d (right_of_real ψ τ d s) (l x)
      ((obstruction_exact ψ τ d _).mp ((k x).mpr hx))) (l y)
  · exact (tateMatrix_kernel ψ τ d s l onto).trans
      (forall_congr' fun x => iff_congr Iff.rfl (k x))

end
end CasselsRelations.Arith
