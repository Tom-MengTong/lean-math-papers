module

public import CasselsArithmetic.PlaneRealization

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
variable {n : ℕ} {D : ℕ} {I : Type} [Fintype I] {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ} {r s : Row} {τ : Places} {A B : Alt n}

/-- A single form, in the split coordinates, for all eligible rows.
Its kernel simultaneously presents the ordinary size and Sha quotient. -/
def Common (o : Old I) (L : Tail n I) (f : Site n I → ℕ)
    (D : ℕ) (τ : Places) (A : Alt n) : Prop :=
  ∀ r : Row, Certified r o.d → covered o r →
    Shared r D τ (LinearMap.ker A.val).toAddSubgroup ∧ Realizes r D τ L f A

theorem shared_pairing (a : Aligned o L f D) (τ : Places) :
    ∃ A : Alt n, Common o L f D τ A := by
  by_cases e : ∃ r, Certified r o.d ∧ covered o r
  case neg => exact ⟨0,fun r c v => (e ⟨r,c,v⟩).elim⟩
  obtain ⟨s,b,w⟩ := e
  obtain ⟨H,p⟩ := shared_alternating a τ
  obtain ⟨A,t,k⟩ := realize (p s b w).2
  have eq : (LinearMap.ker A.val).toAddSubgroup = H := by
    ext x
    exact k x
  refine ⟨A,fun r c v => ?_⟩
  obtain ⟨u,z⟩ := p r c v
  obtain ⟨B,q,_⟩ := realize z
  have h := unique a c b v w q t
  subst B
  exact ⟨eq.symm ▸ u,q⟩

theorem unique_pairing (a : Aligned o L f D) (τ : Places)
    (e : ∃ r, Certified r o.d ∧ covered o r) :
    ∃! A : Alt n, Common o L f D τ A := by
  obtain ⟨r,c,v⟩ := e
  obtain ⟨A,h⟩ := shared_pairing a τ
  exact ⟨A,h,fun _ p => unique a c c v v (p r c v).2 (h r c v).2⟩

theorem many_pairings (o : Old I) (L : Tail n I) :
    Set.Infinite {D | Admissible o D ∧ ∃ f : Site n I → ℕ, Aligned o L f D ∧
      ∀ τ : Places, ∃ A : Alt n, Common o L f D τ A} := by
  apply (many_alternating o L).mono
  rintro D ⟨hD,f,a,_⟩
  exact ⟨hD,f,a,shared_pairing a⟩

end Plane
end
end CasselsRelations.Arith
