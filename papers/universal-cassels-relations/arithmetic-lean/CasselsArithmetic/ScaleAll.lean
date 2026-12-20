module

public import CasselsArithmetic.ScaleOld
public import CasselsArithmetic.ScaleRemaining
public import CasselsArithmetic.SignedLaws

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {I : Type} [Fintype I] {o : Old I} {S : Finset ℕ}

theorem outside_all (v : covered o r) (t : Twist.Update D B S)
    (fixed : FixedPlaces (o.M*D) (∏ p ∈ S, p)) (τ : Places) :
    Outside h k hg S τ := by
  refine ⟨at_real h k hg t fixed (τ .real),?_⟩
  intro p hp q
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases old : p ∣ o.M*D
  · exact at_old h k hg t fixed old (τ (.finite p hp))
  exact at_remaining h k hg v t old q (τ (.finite p hp))

omit [(E r D).IsElliptic] [(E r B).IsElliptic]
theorem transport (v : covered o r) (t : Twist.Update D B S)
    (fixed : FixedPlaces (o.M*D) (∏ p ∈ S, p)) (τ : Places) :
    TransportAt r D B S τ := by
  intro h k
  let _ : (E r D).IsElliptic := h.elliptic.1
  let _ : (E r B).IsElliptic := k.elliptic.1
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq (5:Closure) (show 0 < 2 by decide)
  exact ⟨g,hg,outside_all h k hg v t fixed τ⟩

theorem signed_change (c : Certified r o.d) (v : covered o r) (τ : Places) :
    Varies o (realized r τ) := by
  intro n L q D K a p S t fix b K' u x y
  have e := Twist.update_at a t
  exact matrix_step c v a e (transport v e fix τ) p u x y

theorem paired_laws (c : Certified r o.d) (v : covered o r) (τ : Places) :
    PairingLaws o (Twist.paired o τ (realized r τ)) :=
  laws c v τ (signed_change c v τ)

end Signed
end
end CasselsRelations.Arith
