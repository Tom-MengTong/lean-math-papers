module

public import CasselsArithmetic.TwistMatrix
public import CasselsArithmetic.FrameTest

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

variable {I : Type} [Fintype I] {o : Old I} {n : ℕ} {L : Tail n I}
    {q : Site n I → ℕ} {D : ℕ} {S : Finset ℕ}

theorem update_at (a : Aligned o L q D) (h : Batch (o.M*D) 0 S) :
    Update D (D * ∏ p ∈ S, p) S := by
  have pos := Nat.mul_pos o.pos a.admissible.1
  have hi := o.gt.trans_le (Nat.le_of_dvd pos (dvd_mul_right o.M D))
  refine ⟨rfl,h.squarefree,h.pos,h.fixed.of_dvd (dvd_mul_left _ _),
    h.fixed.of_dvd (dvd_trans o.dvd (dvd_mul_right _ _)),?_⟩
  intro p hp
  have m := h.fresh p hp
  refine ⟨m.1,lt_trans (by decide : 2 < 5) (hi.trans m.2.1),?_⟩
  intro sq
  exact one_ne_zero ((m.inert hi).symm.trans (nb_zero.mpr (by simpa using sq)))

abbrev Opposite (I : Type) := (d : ℕ) → Tail d I → (Site d I → ℕ) → ℕ → Alt d → Prop

/-- Remaining one-sided input for the pairing laws. Its arguments do
not include the E-side matrix. -/
structure OppositeLaws (o : Old I) (R : Opposite I) : Prop where
  initial : ∀ {n L q D}, Aligned (n := n) o L q D → ∃ K, R n L q D K
  variation : ∀ {n L q D K}, Aligned (n := n) o L q D → R n L q D K →
    ∀ S, Batch (o.M*D) 0 S → FixedPlaces (o.M*D) (∏ l ∈ S, l) →
      Aligned o L q (D * ∏ l ∈ S, l) → ∀ K', R n L q (D * ∏ l ∈ S, l) K' →
      ∀ x y, K.val x y + change S (sourceRep q L x) (sourceRep q L y) = K'.val x y

def paired (o : Old I) (τ : Places) (R : Opposite I) : ScalarData I :=
  fun d T f B A K => Plane.Common o T f B τ A ∧ R d T f B K

/-- One eligible row suffices to compare the common matrices. Without
such a row the predicate Common would be vacuous for every matrix. -/
theorem pairing_laws (τ : Places) (e : ∃ r, Certified r o.d ∧ covered o r)
    {R : Opposite I} (j : OppositeLaws o R) : PairingLaws o (paired o τ R) where
  initial a := by
    obtain ⟨A,p⟩ := Plane.shared_pairing a τ
    obtain ⟨K,u⟩ := j.initial a
    exact ⟨A,K,p,u⟩
  variation a p S h t b A' K' u x y := by
    obtain ⟨r,c,v⟩ := e
    exact ⟨matrix c v a b (update_at a h) (p.1 r c v).2 (u.1 r c v).2 x y,
      j.variation a p.2 S h t b K' u.2 x y⟩

end Twist
end
end CasselsRelations.Arith
