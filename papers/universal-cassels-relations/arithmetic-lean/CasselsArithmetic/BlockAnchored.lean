module

public import CasselsArithmetic.BlockBasis
public import CasselsArithmetic.BlockTransfer

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open TauCeti ContCohomology WeierstrassCurve LinearMap
variable {I : Type} [Fintype I] {o : Old I} {n r D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ} {s : Row} {τ : Places} {G : Alt n} {h : Good s D}
    [(Xcurve s D).IsElliptic] [(model (coeffA s D) (coeffB s D)).IsElliptic]
    (z : Chart s D τ L q h) {a : Vec r →ₗ[F] Vec n}

/-- If a reported block table represents actual ordinary values, the
only rule used on its reference row is evaluation by the ordinary
four-torsion formula. This has no scalar pairing or matrix K as input. -/
def Chart.agrees (R : Upper n) : Prop :=
  ∀ (j : Fin n) (i : Fin j.val) (t : AddCircle (1:ℚ)),
    MS.FourValue (Xcurve s D) τ (z.into (unitVec (i.castLT (i.isLt.trans j.isLt))))
      (z.into (unitVec j)) t → ZMod.toRatAddCircle 2 (R ⟨j,i⟩) = t

theorem Chart.reads {R : Upper n} (e : z.agrees R) : Reads s D τ L q R := by
  refine ⟨h,z,fun j i => ?_⟩
  obtain ⟨t,p,_⟩ := Signed.unique z.ψ τ z.d (z.l (unitVec (i.castLT (i.isLt.trans j.isLt))))
    (z.l (unitVec j))
  rw [e j i t p]
  exact p

variable {U : Type} [AddCommGroup U] [Module F U] {A : Flag U}
    {B : Rows A I} {T : Family U}

/-- Local evaluation on a supplied actual basis. T is the intended
arithmetic family and must be justified for that same table.
The right section, its primaries and bijectivity are provided to the
caller. The hypothesis never mentions a chosen reference matrix. -/
def Evaluation (o : Old I) (s : Row) (τ : Places) (B : Rows A I) (T : Family U) : Prop :=
  ∀ {n r L q D G} (_al : Aligned (n := n) o L q D),
    Plane.Common o L q D τ G →
    ∀ a : Vec r →ₗ[F] Vec n, Function.Injective a → ker G.val = range a →
    ∀ h : Good s D,
    let _ : (Xcurve s D).IsElliptic := h.elliptic.2
    let _ : (model (coeffA s D) (coeffB s D)).IsElliptic := h.elliptic.1
    ∀ (z : Chart s D τ L q h) (l), z.Above a l →
      Function.Bijective (z.left.coprod (z.quot.comp l)) →
      ∃ S, T n r D S ∧ z.agrees (S B.ref).1 ∧ LocalRead o L q a B S

omit [(Xcurve s D).IsElliptic] [(model (coeffA s D) (coeffB s D)).IsElliptic]
theorem at_twist (c : Certified s o.d) (w : covered o s)
    (ev : Evaluation o s τ B T) : AtTwist o s τ B T := by
  intro n L q D G al p r a inj rad
  have k := good_certified c al.admissible.1
  let _ : (Xcurve s D).IsElliptic := k.elliptic.2
  let _ : (model (coeffA s D) (coeffB s D)).IsElliptic := k.elliptic.1
  obtain ⟨_,real⟩ := Signed.initial c w al τ
  obtain ⟨u⟩ := chart_exists k real
  obtain ⟨l,above⟩ := u.section_exists c w al p rad
  obtain ⟨S,t,eq,loc⟩ := ev al p a inj rad k u l above (u.basis c w al p inj rad above)
  exact ⟨S,t,u.reads eq,loc⟩

theorem from_evaluation (c : Certified s o.d) (w : covered o s)
    (ev : Evaluation o s τ B T) : Realization A (inClass o T) :=
  from_local c w (at_twist c w ev)

end Blocks42
end
end CasselsRelations.Arith
