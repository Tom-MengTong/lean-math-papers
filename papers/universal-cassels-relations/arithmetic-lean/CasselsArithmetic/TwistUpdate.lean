module

public import CasselsArithmetic.TwistAway

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

/-- All prime factors of the multiplier are new and inert. We only
require the product congruences, not a specified class at each factor. -/
structure Update (D B : ℕ) (S : Finset ℕ) : Prop where
  mul : B = D * ∏ p ∈ S, p
  sf : Squarefree (∏ p ∈ S, p)
  pos : 0 < ∏ p ∈ S, p
  fixed : (∏ p ∈ S, p) ≡ 1 [MOD D]
  forty : (∏ p ∈ S, p) ≡ 1 [MOD 40]
  fresh : ∀ p, p ∈ S → p.Prime ∧ 2 < p ∧ ¬IsSquare (5:ZMod p)

def UnitsAt (S : Finset ℕ) (x : ℤ) : Prop :=
  ∀ p, ∀ [Fact (Nat.Prime p)], p ∈ S → IsUnit (x:ℤ_[p])

theorem Update.away {D B p : ℕ} {S : Finset ℕ} (t : Update D B S)
    (pr : p.Prime) (out : p ∉ S) : ¬p ∣ ∏ i ∈ S, i :=
  pr.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i hi =>
    (Nat.coprime_primes pr (t.fresh i hi).1).mpr (fun e => out (e.symm ▸ hi)))

theorem of_batch {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    (s : Seed o (request o L)) {S : Finset ℕ} {b : ℕ} (j : Batch s.N b S) :
    Update s.D (s.extend S) S := by
  refine ⟨rfl,j.squarefree,j.pos,j.fixed.of_dvd s.D_dvd,j.fixed.of_dvd s.forty,?_⟩
  intro p hp
  have m := j.fresh p hp
  refine ⟨m.1,lt_trans (by decide : 2 < 5) (s.high.trans m.2.1),?_⟩
  intro q
  exact one_ne_zero ((m.inert s.high).symm.trans (nb_zero.mpr (by simpa using q)))

theorem scalar_units {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {f : Site n I → ℕ} {D B : ℕ} {S : Finset ℕ}
    (a : Aligned o L f D) (t : Update D B S) (w : Column n I) :
    UnitsAt S (scalar f 0 0 w) := by
  intro p hp j
  obtain ⟨_,s⟩ := from_aligned a
  apply s.off_support
  intro i e
  have q := (a.split p hp.out).mpr ⟨i,e.symm⟩
  exact (t.fresh p j).2.2 (by simpa using nb_zero.mp q.2)

end Twist
end
end CasselsRelations.Arith
