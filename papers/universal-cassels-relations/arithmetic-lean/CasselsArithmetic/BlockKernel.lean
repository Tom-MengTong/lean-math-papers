module

public import CasselsArithmetic.ScaleTranslate

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open WeierstrassCurve WeierstrassCurve.Affine TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {n : ℕ}

/-- Exactness with the given representatives rather than an abstract
identification of groups of equal size. -/
theorem reindex (i : A →+ B) (j : B →+ C) (b : B) (hb : b+b = 0)
    (u : A) (hu : u+u = 0) (ker : i.ker = pairSub u hu)
    (inj : Function.Injective (pureInclusion i b hb))
    (ex : Function.Exact (pureInclusion i b hb) (pureProjection j b hb).rangeRestrict)
    (l : Vec n →+ A) (e : Vec n ≃+ A ⧸ pairSub u hu)
    (he : ∀ x, e x = (l x : A ⧸ pairSub u hu)) :
    let k := ((mk' (pairSub b hb)).comp i).comp l
    Function.Injective k ∧ Function.Exact k (pureProjection j b hb).rangeRestrict := by
  have em : Function.Bijective ((mk' (pairSub u hu)).comp l) := by
    change Function.Bijective (fun x => (l x : A ⧸ pairSub u hu))
    rw [← show (⇑e) = _ from funext he]
    exact e.bijective
  have tr (N : AddSubgroup A) (eq : i.ker = N) (p : Function.Bijective ((mk' N).comp l)) :
      Function.Bijective ((mk' i.ker).comp l) := by subst N; exact p
  have t := tr _ ker em
  refine ⟨inj.comp t.1,fun z => ?_⟩
  rw [ex z]
  exact ⟨fun ⟨w,h⟩ => by obtain ⟨x,rfl⟩ := t.2 w; exact ⟨x,h⟩,
    fun ⟨x,h⟩ => ⟨↑(l x),h⟩⟩

variable {I : Type} [Fintype I] {L : Tail n I} {q : Site n I → ℕ}
    {r : Row} {D : ℕ} {τ : Places}

/-- Data of a signed coordinate system. No pairing value occurs here. -/
structure Chart (r : Row) (D : ℕ) (τ : Places) (L : Tail n I) (q : Site n I → ℕ)
    (h : Good r D) [inst : (Xcurve r D).IsElliptic]
    [inst' : (model (coeffA r D) (coeffB r D)).IsElliptic] where
  ψ : Isogeny (model (coeffA r D) (coeffB r D)).toAffine (Xcurve r D).toAffine
  d : ψ.degree = 2
  η : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2
  l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ
  bij : Function.Bijective η
  read : ∀ x, ∃ u : ℚˣ, (u:ℚ) = sourceRep q L x ∧ readSel ψ.dual τ η (l x) = value u
  e : Vec n ≃+ Reduced ψ.dual τ h.only_two.1
  lifts : ∀ x, e x = (l x : Reduced ψ.dual τ h.only_two.1)

variable {h : Good r D} [(Xcurve r D).IsElliptic]
    [(model (coeffA r D) (coeffB r D)).IsElliptic] (z : Chart r D τ L q h)

def Chart.into := (z.ψ.dual.selmerGroupToTorsion (L := Loc) τ).comp z.l
theorem Chart.degree : z.ψ.dual.degree = 2 := z.ψ.degree_dual.trans z.d
def Chart.left := ((QuotientAddGroup.mk' (pairSub
    (middle z.ψ.dual (L := Loc) τ z.degree (rationalT r D))
    (middle_twice z.ψ.dual (L := Loc) τ z.degree h.only_two.2))).comp (z.ψ.dual.selmerGroupToTorsion (L := Loc) τ)).comp z.l

def Chart.right := (pureProjection (z.ψ.dual.selmerGroupTorsionToDual (L := Loc) τ)
    (middle z.ψ.dual (L := Loc) τ z.degree (rationalT r D))
    (middle_twice z.ψ.dual (L := Loc) τ z.degree h.only_two.2)).rangeRestrict

theorem Chart.exact : Function.Injective z.left ∧ Function.Exact z.left z.right ∧
    Function.Surjective z.right := by
  have seq := marked_sequence z.ψ.dual (L := Loc) τ z.degree
    h.only_two.2 h.only_two.1
  have t := reindex (z.ψ.dual.selmerGroupToTorsion (L := Loc) τ)
    (z.ψ.dual.selmerGroupTorsionToDual (L := Loc) τ)
    (middle z.ψ.dual (L := Loc) τ z.degree (rationalT r D))
    (middle_twice z.ψ.dual (L := Loc) τ z.degree h.only_two.2)
    (connecting z.ψ.dual (L := Loc) τ (torsionT (coeffA r D) (coeffB r D)))
    (connecting_twice z.ψ.dual (L := Loc) τ h.only_two.1) seq.2.1 seq.2.2.2.2.1 seq.2.2.2.2.2.1 z.l z.e z.lifts
  exact ⟨t.1,t.2,seq.2.2.2.2.2.2⟩

end Blocks42
end
end CasselsRelations.Arith
