module

public import CasselsArithmetic.SharedPairing

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
/-- Nonempty simultaneous instance in every frame size. This asserts
uniqueness at fixed D, f and τ, without prescribing any entry. -/
theorem example_pairing {n : ℕ} (L : Tail n Bool) :
    Set.Infinite {D : ℕ | 0 < D ∧ Squarefree D ∧ D ≡ 53 [MOD 76760] ∧
      ∃ f : Site n Bool → ℕ, Aligned exampleClass L f D ∧
      ∀ τ : Places, ∃! A : Alt n, Realizes firstRow D τ L f A ∧
        Realizes secondRow D τ L f A} := by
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
  apply (many_pairings exampleClass L).mono
  rintro D ⟨⟨pos,sf,eq⟩,f,a,t⟩
  rw [m] at eq
  refine ⟨pos,sf,eq,f,a,fun τ => ?_⟩
  obtain ⟨A,h⟩ := t τ
  exact ⟨A,⟨(h _ c v).2,(h _ b w).2⟩,fun _ k => unique a c b v w k.1 (h _ b w).2⟩

end Plane
end
end CasselsRelations.Arith
