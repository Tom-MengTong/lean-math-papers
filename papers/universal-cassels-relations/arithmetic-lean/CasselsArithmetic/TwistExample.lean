module

public import CasselsArithmetic.TwistPrescribe

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

/-- A nonvacuous two-row application, with one frame fixed before
the target is chosen. The kernel controls both ordinary sizes. -/
theorem example_prescribed {n : ℕ} (L : Tail n Bool) :
    ∃ f : Site n Bool → ℕ, ∀ (τ : Places) (A : Alt n),
      Set.Infinite {D : ℕ | 0 < D ∧ Squarefree D ∧ D ≡ 53 [MOD 76760] ∧
        Aligned exampleClass L f D ∧
        (Shared firstRow D τ (LinearMap.ker A.val).toAddSubgroup ∧
          Plane.Realizes firstRow D τ L f A) ∧
        (Shared secondRow D τ (LinearMap.ker A.val).toAddSubgroup ∧
          Plane.Realizes secondRow D τ L f A)} := by
  have m : exampleClass.M = 76760 := by decide
  have c : Certified firstRow exampleClass.d := Row.certified (by decide)
  have b : Certified secondRow exampleClass.d := Row.certified (by decide)
  have v : covered exampleClass firstRow := by
    intro p _ dv
    rw [m]
    exact dvd_trans (show p ∣ 1 from dv.elim id id) (one_dvd _)
  have w : covered exampleClass secondRow := by
    intro p _ dv
    rw [m]
    rcases dv with e|e
    · exact dvd_trans (show p ∣ 19 from e) (by decide)
    · exact dvd_trans (show p ∣ 101 from e) (by decide)
  obtain ⟨f,p⟩ := universal exampleClass L
  refine ⟨f,fun τ A => (p τ A).mono ?_⟩
  rintro D ⟨⟨pos,sf,eq⟩,a,t⟩
  rw [m] at eq
  exact ⟨pos,sf,eq,a,t _ c v,t _ b w⟩

end Twist
end
end CasselsRelations.Arith
