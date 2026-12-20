module

public import CasselsArithmetic.SupportGenerators
public import CasselsArithmetic.TateReciprocity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open Function
section
variable {B C S : Type} [AddCommGroup B] [AddCommGroup C] [AddCommGroup S]

theorem change_support (D : C →+ B) (T : B →+ Nat.Primes → (S →+ ZMod 2))
    (k : ∀ c, HasFiniteSupport (T (D c))) (a b : B)
    (e : reduceErrors D a = reduceErrors D b) (h : HasFiniteSupport (T b)) :
    HasFiniteSupport (T a) := by
  obtain ⟨c,hc⟩ := (reduce_zero D (a-b)).mp (by rw [map_sub,e,sub_self])
  have u := HasFiniteSupport.add (k c) h
  rwa [hc,map_sub,sub_add_cancel] at u

end
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

variable {n : ℕ} {l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ}
  {t : ψ.dual.selmerGroup (L := Loc) τ} (g : Generates l t)

include g in
theorem diagonal_uniform (a : rawKernel ψ) :
    HasFiniteSupport (tateTerms ψ τ d (diagonal ψ τ a)) :=
  (support_probes g _).mpr fun _ => diagonal_support ψ τ d a _

include g in
/-- Equality in the full tuple quotient suffices for invariance of finite
support. In particular it is immaterial which H¹ lift one uses. -/
theorem same_support (a b : ∀ v, LocalError ψ v)
    (e : reduceErrors (diagonal ψ τ) a = reduceErrors (diagonal ψ τ) b) :
    HasFiniteSupport (tateTerms ψ τ d a) ↔ HasFiniteSupport (tateTerms ψ τ d b) :=
  ⟨change_support _ _ (diagonal_uniform ψ τ d g) b a e.symm,
    change_support _ _ (diagonal_uniform ψ τ d g) a b e⟩

include g in
/-- A single representative suffices to test membership in the left domain. -/
theorem left_mem_support (x : ψ.dual.selmerGroup (L := Loc) τ) (a : ∀ v, LocalError ψ v)
    (e : reduceErrors (diagonal ψ τ) a = selmerTuple ψ τ d x) :
    x ∈ (forgetLeft ψ τ d).range ↔ HasFiniteSupport (tateTerms ψ τ d a) := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨b,f,s⟩ := z.property
    exact (same_support ψ τ d g a b (e.trans f.symm)).mpr s
  · intro s
    let u := intoLift ψ τ (liftDomain_eq_top ψ τ d) x
    have m : u ∈ tateLeft ψ τ d := ⟨a,e,s⟩
    exact ⟨⟨u,m⟩,rfl⟩

end
end CasselsRelations.Arith
