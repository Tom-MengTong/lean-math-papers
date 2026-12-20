module

public import CasselsArithmetic.SignedEquality
public import CasselsArithmetic.SignedAlternating
public import CasselsArithmetic.TwistTransfer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {I : Type} [Fintype I] {o : Old I} {n : ℕ} {L : Tail n I}
  {f : Site n I → ℕ} {r : Row} {D : ℕ}

/-- The actual opposite pairing on the full signed coordinate space.
The reduced coordinates give an isomorphism, and each entry also
evaluates the ordinary four-torsion formula on X. -/
def realized (r : Row) (τ : Places) : Twist.Opposite I :=
  fun n L f D A =>
  ∃ h : Good r D,
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (model (coeffA r D) (coeffB r D)).toAffine (Xcurve r D).toAffine,
    ∃ d : ψ.degree = 2,
    ∃ η : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
    ∃ l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ,
      let i := ψ.dual.selmerGroupToTorsion (L := Loc) τ
      Function.Bijective η ∧
      (∀ x, ∃ u : ℚˣ, (u:ℚ) = sourceRep f L x ∧ readSel ψ.dual τ η (l x) = value u) ∧
      (∃ e : Vec n ≃+ Reduced ψ.dual τ h.only_two.1, ∀ x, e x = (l x : Reduced ψ.dual τ h.only_two.1)) ∧
      matrix ψ τ d rfl rfl l = A ∧
      (∀ x y t, MS.IsoValue ψ τ d (l x).val (l y).val t ↔
        ZMod.toRatAddCircle 2 (A.val x y) = t) ∧
      (∀ x y t, MS.FourValue (Xcurve r D) τ (i (l x)) (i (l y)) t ↔
        ZMod.toRatAddCircle 2 (A.val x y) = t)

set_option maxHeartbeats 1300000 in
theorem initial (c : Certified r o.d) (v : covered o r)
    (a : Aligned o L f D) (τ : Places) :
    ∃ A, realized r τ n L f D A := by
  have h := good_certified c a.admissible.1
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨φ,d,η,_,j,_,_,m,_⟩ := h.scalar_iso c a v τ
  have q : ∃ ξ : (ofIsogeny φ.dual.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
      Function.Bijective ξ ∧ FullFamily (V := Xcurve r D) φ.dual.dual τ h.only_two.1 ξ
        (fun k : Vec n => embed L (0,k)) (fun k => dot (eps ∘ f) (embed L (0,k))) f := by
    rw [Isogeny.dual_dual]
    exact ⟨η,j,m⟩
  obtain ⟨ξ,t,l,b,e⟩ := q
  have u := φ.degree_dual.trans d
  exact ⟨matrix φ.dual τ u rfl rfl l,h,φ.dual,u,ξ,l,t,b,e,rfl,
    fun x y => iso φ.dual τ u (l x) (l y),fun x y => ordinary φ.dual τ u (l x) (l y)⟩

theorem units {B : ℕ} {T : Finset ℕ} (a : Aligned o L f D)
    (t : Twist.Update D B T) (x : Vec n) : Twist.UnitsAt T (sourceRep f L x) := by
  intro p hp j
  obtain ⟨_,s⟩ := from_aligned a
  unfold sourceRep
  apply s.off_support
  intro i e
  have q := (a.split p hp.out).mpr ⟨i,e.symm⟩
  exact (t.fresh p j).2.2 (by simpa using nb_zero.mp q.2)

end Signed
end
end CasselsRelations.Arith
