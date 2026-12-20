module

public import CasselsArithmetic.BlockKernel

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open WeierstrassCurve WeierstrassCurve.Affine TauCeti ContCohomology

variable {I : Type} [Fintype I] {o : Old I} {n D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ} {r : Row} {τ : Places} {K : Alt n}
    {h : Good r D} [(Xcurve r D).IsElliptic]
    [(model (coeffA r D) (coeffB r D)).IsElliptic]

theorem chart_exists (h : Good r D) (p : Signed.realized r τ n L q D K) :
    Nonempty (Chart r D τ L q h) := by
  obtain ⟨_,ψ,d,η,l,b,w,⟨e,lifts⟩,_⟩ := p
  exact ⟨⟨ψ,d,η,l,b,w,e,lifts⟩⟩

variable (z : Chart r D τ L q h)

theorem Chart.realizes :
    Signed.realized r τ n L q D (Signed.matrix z.ψ τ z.d rfl rfl z.l) :=
  ⟨h,z.ψ,z.d,z.η,z.l,z.bij,z.read,⟨z.e,z.lifts⟩,rfl,
    fun x y => Signed.iso z.ψ τ z.d (z.l x) (z.l y),
    fun x y => Signed.ordinary z.ψ τ z.d (z.l x) (z.l y)⟩

/-- The ordinary four-torsion evaluation on the left of the pure
sequence in any signed chart. K need not come from this chart. -/
theorem Chart.restriction (c : Certified r o.d) (w : covered o r)
    (a : Aligned o L q D) (k : Signed.realized r τ n L q D K)
    (x y : Vec n) (t : AddCircle (1:ℚ)) :
    MS.FourValue (Xcurve r D) τ (z.into x) (z.into y) t ↔
    ZMod.toRatAddCircle 2 (K.val x y) = t := by
  rw [← Signed.unique_matrix c w a z.realizes k]
  exact Signed.ordinary z.ψ τ z.d (z.l x) (z.l y) t

/-- The reference entries are defined by evaluations, with no reference
to the auxiliary matrix in the paired laws. -/
def Reads (r : Row) (D : ℕ) (τ : Places) (L : Tail n I) (q : Site n I → ℕ)
    (R : Upper n) : Prop :=
  ∃ h : Good r D,
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    ∃ z : Chart r D τ L q h, ∀ (j : Fin n) (i : Fin j.val),
      MS.FourValue (Xcurve r D) τ (z.into (unitVec (i.castLT (i.isLt.trans j.isLt))))
        (z.into (unitVec j)) (ZMod.toRatAddCircle 2 (R ⟨j,i⟩))

omit [(Xcurve r D).IsElliptic] [(model (coeffA r D) (coeffB r D)).IsElliptic] in
theorem reference (c : Certified r o.d) (w : covered o r)
    (a : Aligned o L q D) (k : Signed.realized r τ n L q D K)
    (R : Upper n) : Reads r D τ L q R ↔ R = entry n K := by
  constructor
  · rintro ⟨g,z,e⟩
    let _ : (Xcurve r D).IsElliptic := g.elliptic.2
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    funext ⟨j,i⟩
    exact ZMod.toRatAddCircle_injective 2
      ((z.restriction c w a k _ _ _).mp (e j i)).symm
  · rintro rfl
    have g := good_certified c a.admissible.1
    let _ : (Xcurve r D).IsElliptic := g.elliptic.2
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    obtain ⟨z⟩ := chart_exists g k
    exact ⟨g,z,fun j i => (z.restriction c w a k _ _ _).mpr rfl⟩

end Blocks42
end
end CasselsRelations.Arith
