module

public import CasselsArithmetic.SignedSource
public import CasselsArithmetic.TwistPrescribe

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {I : Type} [Fintype I] {o : Old I} {n : ℕ} {r : Row}

/-- The only additional input in this reduction is the signed variation. -/
def Varies (o : Old I) (R : Twist.Opposite I) : Prop :=
  ∀ {n L q D K}, Aligned (n := n) o L q D → R n L q D K →
    ∀ S, Batch (o.M*D) 0 S → FixedPlaces (o.M*D) (∏ l ∈ S, l) →
      Aligned o L q (D * ∏ l ∈ S, l) → ∀ K', R n L q (D * ∏ l ∈ S, l) K' →
      ∀ x y, K.val x y + change S (sourceRep q L x) (sourceRep q L y) = K'.val x y

theorem laws (c : Certified r o.d) (v : covered o r) (τ : Places)
    (j : Varies o (realized r τ)) : PairingLaws o (Twist.paired o τ (realized r τ)) :=
  Twist.pairing_laws τ ⟨r,c,v⟩ ⟨fun a => initial c v a τ,j⟩

/-- Prescribe the first matrix and simultaneously realize the opposite
matrices. No values of the latter are prescribed here. -/
theorem together (o : Old I) (L : Tail n I) :
    ∃ f : Site n I → ℕ, ∀ (τ : Places) (A : Alt n),
      Set.Infinite {D | Admissible o D ∧ Aligned o L f D ∧ Plane.Common o L f D τ A ∧
        ∀ r : Row, Certified r o.d → covered o r → ∃ K, realized r τ n L f D K} := by
  obtain ⟨f,p⟩ := Twist.universal o L
  refine ⟨f,fun τ A => (p τ A).mono ?_⟩
  rintro D ⟨adm,a,u⟩
  exact ⟨adm,a,u,fun r c v => initial c v a τ⟩

end Signed
end
end CasselsRelations.Arith
