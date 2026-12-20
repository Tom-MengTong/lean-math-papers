module

public import CasselsArithmetic.ScaleAll

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {r : Row}

/-- The split positions can be fixed before choosing even the reference
row. Both prescribed matrices are realized at the same twists. -/
theorem prescribe_both (o : Old I) (L : Tail n I) :
    ∃ f : Site n I → ℕ, ∀ r : Row, Certified r o.d → covered o r →
      ∀ (τ : Places) (A K : Alt n),
      Set.Infinite {D | Admissible o D ∧ Aligned o L f D ∧ Plane.Common o L f D τ A ∧
        realized r τ n L f D K} := by
  obtain ⟨s,_⟩ := seed o (request o L) 0
  refine ⟨s.q,fun r c v τ A K => ?_⟩
  apply (prescribe_pair (paired_laws c v τ) s A K).mono
  rintro D ⟨a,p,u⟩
  exact ⟨a.admissible,a,p,u⟩

/-- Only the pointwise block comparison remains as input to the
realization theorem for a family T. -/
theorem from_comparison {U : Type} [AddCommGroup U] [Module F U]
    {A : Flag U} {T : Family U} (B : Rows A I)
    (c : Certified r o.d) (v : covered o r) (τ : Places)
    (compare : Comparison o (Twist.paired o τ (realized r τ)) B T) :
    Realization A (inClass o T) :=
  proposition42 B (paired_laws c v τ) compare

end Signed
end
end CasselsRelations.Arith
