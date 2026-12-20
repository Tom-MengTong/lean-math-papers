module

public import CasselsArithmetic.ErrorSupport
public import CasselsArithmetic.TateReciprocity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open QuotientAddGroup Filter
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)


def intoLeft (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) :
    ψ.dual.selmerGroup (L := Loc) τ →+ tateLeft ψ τ d :=
  (intoLift ψ τ (liftDomain_eq_top ψ τ d)).codRestrict (tateLeft ψ τ d)
    (fun _ => by rw [tateLeft_eq_top]; trivial)

def intoRight (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    (h : tateRight ψ τ d = ⊤) :
    ψ.dual.selmerGroup (L := Loc) τ →+ tateRight ψ τ d :=
  (AddMonoidHom.id _).codRestrict (tateRight ψ τ d) (fun _ => by rw [h]; trivial)

variable (h : tateRight ψ τ d = ⊤)

/-- Biadditive sum on the full dual-isogeny Selmer group. The right
hypothesis follows from real surjectivity for the rows in the paper.
There is no summability or global lifting hypothesis. -/
def fullTate (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    (h : tateRight ψ τ d = ⊤) :
    ψ.dual.selmerGroup (L := Loc) τ →+ ψ.dual.selmerGroup (L := Loc) τ →+ ZMod 2 :=
  ((tateSum ψ τ d).comp (intoLeft ψ τ d)).compl₂ (intoRight ψ τ d h)

variable (x y : ψ.dual.selmerGroup (L := Loc) τ)

/-- A single finite support suffices for every right argument. -/
theorem fullTate_eq (b : ∀ v, LocalError ψ v)
    (e : reduceErrors (diagonal ψ τ) b = selmerTuple ψ τ d x) :
    Function.HasFiniteSupport (tateTerms ψ τ d b) ∧
      ∀ y, fullTate ψ τ d h x y = ∑ᶠ p, tateTerms ψ τ d b p y := by
  have s := finite_tests ψ τ d (representative_cofinite ψ τ (intoLeft ψ τ d x).val b e)
  exact ⟨s,fun y => (tateSum_eq ψ τ d (intoLeft ψ τ d x)
    (intoRight ψ τ d h y) e s).trans (eval_finsum y _ s)⟩

theorem fullTate_lift {z : rawMiddle ψ} (e : rawOut ψ z = x.val) {a}
    (r : Represents ψ τ z a) :
    fullTate ψ τ d h x y = ∑ᶠ p, tateTerms ψ τ d (tupleClass ψ a) p y :=
  (fullTate_eq ψ τ d h x (tupleClass ψ a) (selmerTuple_eq ψ τ d x e r).symm).2 y

theorem fullTate_zero_iff :
    fullTate ψ τ d h x = 0 ↔ tateSum ψ τ d (intoLeft ψ τ d x) = 0 := by
  constructor
  · intro e
    apply AddMonoidHom.ext
    exact fun w => DFunLike.congr_fun e w.val
  · intro e
    apply AddMonoidHom.ext
    exact fun w => DFunLike.congr_fun e (intoRight ψ τ d h w)

theorem fullTate_projected (p : x ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range) :
    fullTate ψ τ d h x = 0 :=
  (fullTate_zero_iff ψ τ d h x).mpr (projected_zero ψ τ d (intoLeft ψ τ d x) p)

include h in
theorem leftExact_iff_kernel :
    LeftExact ψ τ d ↔
      (fullTate ψ τ d h).ker = (ψ.selmerGroupTorsionToDual (L := Loc) τ).range := by
  constructor
  · intro he
    exact SetLike.ext fun z => (fullTate_zero_iff ψ τ d h z).trans (he.2 (intoLeft ψ τ d z))
  · intro e
    refine ⟨forgetLeft_onto ψ τ d,fun z => ?_⟩
    exact (fullTate_zero_iff ψ τ d h z.val.val).symm.trans (SetLike.ext_iff.mp e z.val.val)

end
end CasselsRelations.Arith
