module

public import CasselsArithmetic.FullTuple
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

include d in
/-- The restrictions to ℝ and all ℚ_p jointly detect H² of a kernel
of order two. This uses the global Brauer localization theorem. -/
theorem kernel_hasse : Function.Injective (kernelLocalization ψ τ) :=
  kernel_injective_of_brauer ψ τ d (brLocalization_injective ℚ)

include d in
theorem liftDomain_eq_top : liftDomain ψ τ = ⊤ :=
  domain_of_injective ψ τ (kernel_hasse ψ τ d)

include d in
theorem boundary_vanish (x : ψ.dual.selmerGroup (L := Loc) τ) :
    ψ.torsionShortExact.explicitDelta1 x.val = 0 :=
  (liftDomain_iff ψ τ x).mp (by rw [liftDomain_eq_top ψ τ d]; trivial)

include d in
/-- The entire dual Selmer group lifts additively to global H¹.
The chosen section is not required to satisfy the ordinary Selmer conditions. -/
theorem global_section :
    ∃ s : ψ.dual.selmerGroup (L := Loc) τ →+ rawMiddle ψ, ∀ x, rawOut ψ (s x) = x.val :=
  section_of_top ψ τ d (liftDomain_eq_top ψ τ d)

include d in
theorem global_lift (x : ψ.dual.selmerGroup (L := Loc) τ) :
    ∃ z : rawMiddle ψ, rawOut ψ z = x.val :=
  show x ∈ liftDomain ψ τ by rw [liftDomain_eq_top ψ τ d]; trivial

/-- The canonical class of local errors on the entire dual Selmer group. -/
def selmerTuple (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) :
    ψ.dual.selmerGroup (L := Loc) τ →+ ErrorQuotient ψ τ :=
  fullTuple ψ τ (liftDomain_eq_top ψ τ d)

theorem selmerTuple_eq (x : ψ.dual.selmerGroup (L := Loc) τ) {z : rawMiddle ψ}
    (e : rawOut ψ z = x.val) {a} (r : Represents ψ τ z a) :
    selmerTuple ψ τ d x = tupleResidue ψ τ a :=
  fullTuple_eq ψ τ (liftDomain_eq_top ψ τ d) x e r

theorem selmerTuple_exact :
    Function.Exact (ψ.selmerGroupTorsionToDual (L := Loc) τ) (selmerTuple ψ τ d) :=
  fullTuple_exact ψ τ d (liftDomain_eq_top ψ τ d)

/-- No hypothesis on rank, finiteness of Sha, or a pairing on Sha. -/
theorem sha_tuple :
    ∃ e : ShaDefect ψ τ d ≃+ (selmerTuple ψ τ d).range, ∀ x,
      e (obstruction ψ τ d x) = (selmerTuple ψ τ d).rangeRestrict x :=
  fullTuple_equiv ψ τ d (liftDomain_eq_top ψ τ d)

end
end CasselsRelations.Arith
