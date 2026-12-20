module

public import CasselsArithmetic.SurveyPrimes

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Survey
open Primes CasselsRelations.Frame Delta
variable {I J P : Type} [Fintype I] [Fintype P]
  {r : Row} {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
  (u : Setup r b D o q l) {p : ℕ} [hp : Fact p.Prime]
include u

include hp
theorem Setup.absent (odd : 2 < p) (np : p ≠ 5) (miss : ∀ i, o.p i ≠ p) :
    (∑ i, Trace.M p (b i)) = 0 ∧ (∑ i, Trace.orient p (b i)) = 0 ∧
    (∑ i, Trace.W p (b i)) = 0 := by
  have k (i : I) : ¬ (p ∣ (b i).W.natAbs ∨ p ∣ (b i).N.natAbs) := by
    intro m
    have gt : 5 < p := m.elim (fun d => ((u.cert i).atW p hp.out d).1)
      (fun d => ((u.cert i).atN p hp.out d).1)
    obtain ⟨z,hz⟩ := Trace.exists_old o hp.out gt (u.cov i p hp.out m)
    exact miss z hz
  refine ⟨Finset.sum_eq_zero (fun i _ => Trace.zero_of_coprime hp.out
    (hp.out.coprime_iff_not_dvd.mpr (fun a => k i (.inr a)))),?_,
    Finset.sum_eq_zero (fun i _ => Trace.zero_of_coprime hp.out
    (hp.out.coprime_iff_not_dvd.mpr (fun a => k i (.inl a))))⟩
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases e : ∃ z : ℤ_[p], z^2 = 5
  · rw [Trace.orient_eq e]
    exact (OldRows.neither (r := b i) (Trace.coe_sq e.choose_spec) odd np
      (fun d => k i (.inr d))).1
  unfold Trace.orient
  rw [dite_eq_left hp.out]
  exact dite_eq_right e

theorem Setup.orient_zero (odd : 2 < p) (np : p ≠ 5) (z : Trace.H o b = 0) :
    (∑ i, Trace.orient p (b i)) = 0 := by
  by_cases m : ∃ j, o.p j = p
  · obtain ⟨i,rfl⟩ := m
    exact congrFun z i
  exact (u.absent odd np (not_exists.mp m)).2.1

omit hp in
theorem Setup.middle {m : ℤ} (j : (∏ i, (b i).N) = m^2) (z : Trace.H o b = 0) :
    Trace.InField b 1 :=
  (Trace.middle u.cert u.cov ⟨m,j⟩).mpr fun i => congrFun z i

end Survey
end
end CasselsRelations.Arith
