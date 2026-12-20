module

public import CasselsArithmetic.TwistMatrix

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}

/-- At a fixed seed, every alternating matrix occurs infinitely often
as the common E-side pairing, with the split coordinates unchanged. -/
theorem prescribe (s : Seed o (request o L)) (τ : Places) (A : Alt n) :
    Set.Infinite {D | Admissible o D ∧ Aligned o L s.q D ∧ Plane.Common o L s.q D τ A} := by
  obtain ⟨A₀,p⟩ := Plane.shared_pairing (aligned s) τ
  apply (infinite_adjustments s A₀ 0 A 0).mono
  rintro D ⟨adm,S,rfl,h,mv⟩
  have u := stable s h
  refine ⟨adm,u,?_⟩
  obtain ⟨A',q⟩ := Plane.shared_pairing u τ
  intro r c v
  have eq : A = A' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact (mv x y 0 0 0 0).1.symm.trans
      (matrix c v (aligned s) u (of_batch s h) (p r c v).2 (q r c v).2 x y)
  rw [eq]
  exact q r c v

theorem universal (o : Old I) (L : Tail n I) :
    ∃ f : Site n I → ℕ, ∀ (τ : Places) (A : Alt n),
      Set.Infinite {D | Admissible o D ∧ Aligned o L f D ∧ Plane.Common o L f D τ A} := by
  obtain ⟨s,_⟩ := seed o (request o L) 0
  exact ⟨s.q,prescribe s⟩

end Twist
end
end CasselsRelations.Arith
